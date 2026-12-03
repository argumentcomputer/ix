import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.MultiStark.Audit
import Ix.Cert.MultiStarkRefinement.Audit
import Ix.Cert.Aggr.Audit
import Ix.Cert.Compression.Audit
import Ix.Cert.Compression.Bls12381.Audit
import Ix.Cert.Compression.StarkShrinkerAudit
import Aiur.Audit

/-! # Definitional Closure Manifest of the Pinned Statements, Pinned

The audit modules imported here freeze the printed statements of their theorems
(`#guard_msgs` on `#check`), which name definitions, predicates and hypothesis
records by name only: a change to the body of a definition or to the fields of
a structure a statement names leaves every such pin passing. This manifest pins
their meaning. Its roots are exactly the constants those audits' `#check`
commands name (`Ix.Cert.{MultiStark,MultiStarkRefinement,Aggr,Compression,
Compression.Bls12381}.Audit`, `Ix.Cert.Compression.StarkShrinkerAudit`
and `Aiur.Audit`); every definition, inductive, constructor, recursor and
statement type reachable from them is canonically serialized and hashed with
SHA-256 (`IxCK.Kernel.Audit.ClosureManifest`); theorem proofs are not entered.
Any change to the definitional closure changes the digest and fails the build
of this module. (`Ix.Cert.AiurCompression.Audit`'s statements have their own
manifest, `Ix.Cert.AiurCompressionClosureManifest`.)

Updating it (only with a reviewed change to the statements or the definitions
they name): build this module with
`IX_STATEMENT_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/statement-closure-manifest.txt`,
then update `pinnedDigest` below with the reported SHA-256 digest and commit both.
-/

namespace Ix.Cert.StatementClosureManifest

/-- The constants the imported audits pin by `#check`, in audit order. -/
def roots : Array Lean.Name := #[
  ``Ix.Cert.MultiStark.goldilocksFieldModel,
  ``Ix.Cert.MultiStark.goldilocksWellFormed,
  ``Ix.Cert.MultiStark.blake3_eq_pure,
  ``Ix.Cert.MultiStark.hashPair_eq_pure,
  ``Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure,
  ``Ix.Cert.MultiStark.extHasher_hashRows_eq_pure,
  ``Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure,
  ``Ix.Cert.MultiStark.fractionLE_projectQueryIndex,
  ``Ix.Cert.MultiStark.settles_of_depends_on_digests,
  ``Ix.Cert.MultiStark.soundness_dynamic_rom,
  ``Ix.Cert.MultiStark.fractionLE_zeta_in_domain_or_shift,
  ``Ix.Cert.MultiStark.fractionLE_zeta_ood,
  ``Ix.Cert.MultiStark.fractionLE_logup_beta,
  ``Ix.Cert.MultiStark.fractionLE_logup_pair,
  ``Ix.Cert.MultiStark.soundness_pruned_uniqueDecoding,
  ``Ix.Cert.MultiStark.goldilocks_pruned_fri_soundness,
  ``Ix.Cert.MultiStark.basePoly_of_eval_c1_c2_zero,
  ``Ix.Cert.MultiStark.decodeMarginOff_blowup2_all_heights,
  ``Ix.Cert.MultiStark.eval_decodeOff_of_claimsHoldOff,
  ``Ix.Cert.MultiStark.prob_zeta_in_domain_or_shift_le,
  ``Ix.Cert.MultiStark.not_mem_coset_mul_of_mem_subgroup,
  ``Ix.Cert.MultiStark.eval_isFirstPoly_on_domain,
  ``Ix.Cert.MultiStark.eval_isLastPoly_on_domain,
  ``Ix.Cert.MultiStark.card_horner_bad_le,
  ``Ix.Cert.MultiStark.card_logup_beta_bad_le,
  ``Ix.Cert.MultiStark.card_logup_pair_bad_le,
  ``Ix.Cert.MultiStark.memseg_balance_implies_unique,
  ``Ix.Cert.MultiStark.plan_checkMemo_of_field_balance,
  ``Ix.Cert.MultiStark.prepared_eval_of_extracted_trace,
  ``Ix.Cert.MultiStark.ixvm_circuit_sound_of_extracted_trace,
  ``Ix.Cert.MultiStark.card_logup_pair_bad_or_zero_denom_le,
  ``Ix.Cert.MultiStark.fractionLE_logup_pair_or_zero_denom,
  ``Ix.Cert.MultiStark.vectorized_rom_widthROM_valid,
  ``Ix.Cert.MultiStark.checkParams,
  ``Ix.Cert.MultiStark.validatePreamble,
  ``Ix.Cert.MultiStark.verifyBatch,
  ``Ix.Cert.MultiStark.verifyBatchBytes,
  ``Ix.Cert.MultiStark.verifyBatchBytes_of_pinned,
  ``Ix.Cert.MultiStark.verifyBatchBytes_of_fromBytes_ok,
  ``Ix.Cert.MultiStark.verifyBatchBytes_eq_true,
  ``Ix.Cert.MultiStark.verifyBatchBytesUnpinned_eq_true,
  ``Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_true,
  ``Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_rowBudget,
  ``Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget,
  ``Ix.Cert.MultiStark.Pinned.le_aiurBoundsOf,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_v6_569,
  ``Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_messages,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight,
  ``Ix.Cert.MultiStark.Pinned.ixVerifyAccepts_spec,
  ``Ix.Cert.MultiStark.FixedTables.programKeyCheck_spec,
  ``Ix.Cert.MultiStark.Pinned.ixVerify_hypotheses,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_hypotheses,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_compact_hypotheses,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_checker,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_hypotheses,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_sound,
  ``Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound,
  ``Ix.Cert.MultiStark.Pinned.tableBalanceFp_of_field,
  ``Ix.Cert.MultiStark.Pinned.intBalancedTrim_of_field,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed,
  ``Ix.Cert.MultiStark.Pinned.keyOk_cases,
  ``Ix.Cert.MultiStark.Pinned.verifyBatchBytes_statementOf,
  ``Ix.Cert.MultiStark.checkLookupsPlain,
  ``Ix.Cert.MultiStark.computeVkDigest,
  ``Ix.Cert.MultiStark.checkSystem,
  ``Ix.Cert.MultiStark.checkLookupsPlain_sound,
  ``Ix.Cert.MultiStarkRefinement.recursionSource_core_functions_present,
  ``Ix.Cert.MultiStarkRefinement.recursionSource_ast_pinned,
  ``Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
  ``Ix.Cert.MultiStarkRefinement.recursionSource_ood_loop_binds_fixed_heights,
  ``Ix.Cert.MultiStarkRefinement.packDigest8_inj,
  ``Ix.Cert.MultiStarkRefinement.glLtPModel_eq_one_iff,
  ``Ix.Cert.MultiStarkRefinement.gl_to_bytes_unique,
  ``Ix.Cert.MultiStarkRefinement.gl_inverse_spec,
  ``Ix.Cert.MultiStarkRefinement.eg_inverse_spec,
  ``Ix.Cert.MultiStarkRefinement.ext_is_zero_iff,
  ``Ix.Cert.MultiStarkRefinement.triple_mul_refines,
  ``Ix.Cert.MultiStarkRefinement.two_adic_gen_refines,
  ``Ix.Cert.MultiStarkRefinement.quotient_degree_of_refines,
  ``Ix.Cert.MultiStarkRefinement.rows_pop_canonical_eq,
  ``Ix.Cert.MultiStarkRefinement.goldilocks_inv_two_eq,
  ``Ix.Cert.MultiStarkRefinement.eg_div_base_eq,
  ``Ix.Cert.MultiStarkRefinement.roFoldHorner_refines_tail,
  ``Ix.Cert.MultiStarkRefinement.bucket_finalize_distributes,
  ``Ix.Cert.MultiStarkRefinement.lookup_groups_count_refines,
  ``Ix.Cert.MultiStarkRefinement.wire_decoding_authentic_or_collision,
  ``Ix.Cert.MultiStarkRefinement.ch_sample_field_accept_iff,
  ``Ix.Cert.MultiStarkRefinement.assert_shard_count_ok_sound,
  ``Ix.Cert.MultiStarkRefinement.at_most_row_bound_sound,
  ``Ix.Cert.MultiStarkRefinement.bytes8LeModel_eq_one_iff,
  ``Ix.Cert.MultiStarkRefinement.closurePairsAccepted_disjoint,
  ``Ix.Cert.MultiStarkRefinement.verifyShard_of_witness,
  ``Ix.Cert.MultiStarkRefinement.verifyBatch_of_witness,
  ``Ix.Cert.MultiStarkRefinement.prepared_obs_of_extracted_trace,
  ``Ix.Cert.MultiStarkRefinement.recursion_obs_refines_verifyBatch,
  ``Ix.Cert.MultiStarkRefinement.recursionProgram_refines_multiStark_verify,
  ``Ix.Cert.MultiStarkRefinement.recursive_step_to_ixvm_circuit_sound,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_ext_is_zero_fails_pin,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_fixed_height_fails_pins,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_security_floor_fails_pin,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_prep_commit_guard_fails_pin,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_ext_is_zero_unsound,
  ``Ix.Cert.MultiStarkRefinement.mutated_drop_closure_pairs_unsound,
  ``Ix.Cert.MultiStarkRefinement.goldilocksLibrary_nonzero_inverses_pinned,
  ``Ix.Cert.MultiStarkRefinement.gl_inv_nonzero_spec,
  ``Ix.Cert.MultiStarkRefinement.eg_inv_nonzero_spec,
  ``Ix.Cert.MultiStarkRefinement.eg_div_nonzero_spec,
  ``Ix.Cert.MultiStarkRefinement.bytes8LeModel_eq_zero_iff,
  ``Ix.Cert.MultiStarkRefinement.rom_lanes_of_refines,
  ``Ix.Cert.Aggr.aggregateSource_exact_19_shape_arms,
  ``Ix.Cert.Aggr.aggregateSource_discharge_eval_exact_arms,
  ``Ix.Cert.Aggr.aggregateSource_bridge_cert_exact_arms,
  ``Ix.Cert.Aggr.aggregateSource_eval_assumed_exact_arms,
  ``Ix.Cert.Aggr.aggregateSource_parse_eval_absent,
  ``Ix.Cert.Aggr.aggregateSource_security_envelope_literals_pinned,
  ``Ix.Cert.Aggr.aggregateSource_core_helpers_present,
  ``Ix.Cert.Aggr.aggregateDigest_eq,
  ``Ix.Cert.Aggr.aggregateSource_ast_pinned,
  ``Ix.Cert.Aggr.aggregateProgram_ast_pinned,
  ``Ix.Cert.Aggr.aggr_range_telescoping,
  ``Ix.Cert.Aggr.securityEnvelopeOk_iff,
  ``Ix.Cert.Aggr.tree_rom_error_bound,
  ``Ix.Cert.Aggr.tree_rom_error_merge,
  ``Ix.Cert.Aggr.evalLeafSound_of_eqProof,
  ``Ix.Cert.Aggr.evalLeafSound_of_closedDefEq,
  ``Ix.Cert.Aggr.evalLeafSound_of_dynamicLink,
  ``Ix.Cert.Aggr.conditionalChecked_mono_ax,
  ``Ix.Cert.Aggr.conditionalChecked_discharge_eval,
  ``Ix.Cert.Aggr.conditionalChecked_unconditional,
  ``Ix.Cert.Aggr.conditionalCheckedWithLinks_discharge_via_link,
  ``Ix.Cert.Aggr.conditionalCheckedWithLinks_unconditional,
  ``Ix.Cert.Aggr.composedModelConclusion_of_composedSpec,
  ``Ix.Cert.Aggr.composedModelConclusion_no_false,
  ``Ix.Cert.Aggr.acceptedAggrTree_refines_derivation19,
  ``Ix.Cert.Aggr.acceptedAggrTree_unlinked_zero_dynamicLinkDischarges,
  ``Ix.Cert.Aggr.aggregated_root_sound,
  ``Ix.Cert.Aggr.aggregated_root_checkEnv_sound,
  ``Ix.Cert.Aggr.aggregated_root_checkEnv_no_axioms_model,
  ``Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound,
  ``Ix.Cert.Aggr.aggregated_root_catalog_sound,
  ``Ix.Cert.Aggr.aggregated_root_dynamicLink_sound,
  ``Ix.Cert.Aggr.negative_control_weak_security_envelope,
  ``Ix.Cert.Aggr.negative_control_deceptive_high_blowup_envelope,
  ``Ix.Cert.Aggr.negative_control_a7_dropped_axiom,
  ``Ix.Cert.Aggr.negative_control_shape18_undischarged_eval,
  ``Ix.Cert.Aggr.negative_control_mode3a_cannot_erase_linked,
  ``Ix.Cert.Aggr.AcceptedAggrTree.rangeLeaf,
  ``Ix.Cert.Aggr.rangeLeaf_childProofs,
  ``Ix.Cert.Aggr.rangeLeaf_verificationCount,
  ``Ix.Cert.Aggr.shardedModelConclusion_of_shardedComposedSpec,
  ``Ix.Cert.Aggr.shardedModelConclusion_has_model,
  ``Ix.Cert.Aggr.shardedModelConclusion_no_false,
  ``Ix.Cert.Aggr.shardedModelConclusion_seeds_inhabited,
  ``Ix.Cert.Aggr.shardedModelConclusion_selfHashed,
  ``Ix.Cert.Aggr.aggregated_root_sharded_checkEnv_no_axioms_model,
  ``Ix.Cert.Aggr.aggregated_root_sharded_checkEnv_seeds_inhabited,
  ``Ix.Cert.Compression.Plonkish.lowerToMultiStarkSharded_sound,
  ``Ix.Cert.Compression.Foreign.bn254FrModulus_prime,
  ``Ix.Cert.Compression.Foreign.foreign_compile_sound,
  ``Ix.Cert.Compression.Foreign.foreign_compile_sound_lifted,
  ``Ix.Cert.Compression.FriVerifier.friVerifierCircuit_sound,
  ``Ix.Cert.Compression.FriVerifier.foreign_friVerifier_sound,
  ``Ix.Cert.Compression.NativeCurveMsm.bn254G1,
  ``Ix.Cert.Compression.NativeCurveMsm.bn254_affineAddSpec_eq,
  ``Ix.Cert.Compression.NativeCurveMsm.bn254_affineDoubleSpec_eq,
  ``Ix.Cert.Compression.NativeCurveMsm.bn254_sameX_neY_imp_neg,
  ``Ix.Cert.Compression.NativeCurveMsm.msm_sound,
  ``Ix.Cert.Compression.RecursiveKzg.kzg_batched_horner_bad_card,
  ``Ix.Cert.Compression.NativeField.fq_canonical_lt_q_sound,
  ``Ix.Cert.Compression.RecursiveKzg.kzg_pairing_sound_at_bn254G1,
  ``Ix.Cert.Compression.RecursiveKzg.recursiveKzgCircuit_sound,
  ``Ix.Cert.Compression.OuterRelation.empty_program_digest_matches_rust_go,
  ``Ix.Cert.Compression.OuterRelation.allOps_golden_digest_matches_rust_go,
  ``Ix.Cert.Compression.OuterRelation.gnark_outer_relation_sound,
  ``Ix.Cert.Compression.OuterRelation.folded_pairing_bad_card,
  ``Ix.Cert.Compression.OuterRelation.foldedPairingCheck_bad_card,
  ``Ix.Cert.Compression.OuterRelation.gnark_folded_pairing_sound,
  ``Ix.Cert.Compression.compression_pipeline_sound,
  ``Ix.Cert.Compression.compression_pipeline_folded_pairing_sound,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381FrModulus_prime,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381FqModulus_prime,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381_paired_limb_no_overflow,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381_fq_relation_five_pairs_sound,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381_fq_canonical_lt_q_sound,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381_foreign_compile_sound_lifted,
  ``Ix.Cert.Compression.Bls12381.Field.bls12381_foreign_friVerifier_sound,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381G1,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_affineAddSpec_eq,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_affineDoubleSpec_eq,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_sameX_neY_imp_neg,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_msm_sound,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_affineSubgroupSpec_sound,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381Generator_inPrimeSubgroup,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_msm_inPrimeSubgroup,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.three_dvd_bls12381G1Cofactor,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_not_inPrimeSubgroup,
  ``Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_fails_endoCheck,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_kzg_batched_horner_bad_card,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381G1_smul_inj_fr,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_kzg_pairing_sound_at_bls12381G1,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_kzg_pairingCheck_rejects_torsion,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_pairing_msm_sound,
  ``Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_recursiveKzgCircuit_sound,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_empty_program_digest_matches_rust_go,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381OuterProgram.encode_injective,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_gnark_outer_relation_sound,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_folded_pairing_bad_card,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_foldedPairingCheck_bad_card,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_foldedPairingCheck_rejects_nonSubgroup,
  ``Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_gnark_folded_pairing_sound,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_stageBindings_digest_injective,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_compression_pipeline_sound,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_compression_pipeline_folded_pairing_sound,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_rejects_nonSubgroup_torsion_point,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_profile_rejects_bn254,
  ``Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_profile_rejects_missing_cofactor_check,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_doomed_of_supports,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_multiNode_rom_sound,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_multiNode_rom_sound_collision,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_aggrTree_rom_sound,
  ``Ix.Cert.Aggr.MonolithicRom.goldilocksExt3_card_ge_two_pow_191,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_goldilocksExt3_blake2b512_rate_128,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_goldilocksExt3_blake2b512_concrete_prob_128,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_goldilocksExt3_field_128,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_strictly_tighter_than_union_bound,
  ``Ix.Cert.Aggr.MonolithicRom.monolithic_beats_union_bound_2_pow_20,
  ``Ix.Cert.Aggr.MonolithicRom.negControl_fp2_below_128,
  ``Ix.Cert.Aggr.MonolithicRom.negControl_digest32_saturates_at_2_128,
  ``Ix.Cert.Compression.StarkShrinker.Blake3Domain.keyWords_injective,
  ``Ix.Cert.Compression.StarkShrinker.Blake3Domain.context_injective,
  ``Ix.Cert.Compression.StarkShrinker.Blake3Domain.v6_keyWords_ne_nonV6,
  ``Ix.Cert.Compression.StarkShrinker.Blake3Domain.v6Zk_keyWords_ne_nonZk,
  ``Ix.Cert.Compression.StarkShrinker.starkShrinker_query_soundness_128,
  ``Ix.Cert.Compression.StarkShrinker.v6ShrinkerUd128_ok,
  ``Ix.Cert.Compression.StarkShrinker.v6ShrinkerJohnsonLb2_ok,
  ``Ix.Cert.Compression.StarkShrinker.v6ShrinkerJohnsonLb3_ok,
  ``Ix.Cert.Compression.StarkShrinker.v6ShrinkerJohnsonLb4_ok,
  ``Ix.Cert.Compression.StarkShrinker.starkShrinker_publicBinding_injective,
  ``Ix.Cert.Compression.StarkShrinker.negControl_shrinker_v6_rejects_v5,
  ``Ix.Cert.Compression.StarkShrinker.negControl_shrinker_v6_rejects_fp2,
  ``Ix.Cert.Compression.StarkShrinker.negControl_shrinker_v6_rejects_weak_params,
  ``Ix.Cert.Compression.StarkShrinker.negControl_shrinker_v6_rejects_vk_mismatch,
  ``Ix.Cert.Compression.StarkShrinker.negControl_shrinker_v6_rejects_claim_mismatch,
  ``Ix.Cert.Compression.StarkShrinkerZk.salted_merkle_binding_of_no_collision,
  ``Ix.Cert.Compression.StarkShrinkerZk.v6Zk_preprocessed_salt_context_distinct,
  ``Ix.Cert.Compression.StarkShrinkerZk.v6Zk_domains_disjoint_from_v6_and_plain,
  ``Ix.Cert.Compression.StarkShrinkerZk.zk_oddCoset_blinding_agrees_on_trace,
  ``Ix.Cert.Compression.StarkShrinkerZk.zk_oddCoset_blinding_natDegree_lt,
  ``Ix.Cert.Compression.StarkShrinkerZk.zk_quotient_telescoping_sum,
  ``Ix.Cert.Compression.StarkShrinkerZk.zk_blindedSlice_natDegree_lt,
  ``Ix.Cert.Compression.StarkShrinkerZk.zk_quotient_degree_lt,
  ``Ix.Cert.Compression.StarkShrinkerZk.Fp3Model.card_fp3Model,
  ``Ix.Cert.Compression.StarkShrinkerZk.Fp3Model.mul_adjugate,
  ``Ix.Cert.Compression.StarkShrinkerZk.Fp3Model.cubicTrinomial_no_root,
  ``Ix.Cert.Compression.StarkShrinkerZk.fp3_tensor4_spans_of_not_base,
  ``Ix.Cert.Compression.StarkShrinkerZk.fp3_tensor4_span_failure_prob_le,
  ``Ix.Cert.Compression.StarkShrinkerZk.fp3_tensor4_span_failure_lt_two_neg_126,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_fp3_tensor3_span_failure_ge,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerGuardrails_trace_height_ge,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerGuardrails_constraintDegree_le_blowup,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerGuardrails_domains_disjoint_from_nonZk,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerUd128_ok,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerJohnsonLb2_ok,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerJohnsonLb3_ok,
  ``Ix.Cert.Compression.StarkShrinkerZk.zkShrinkerJohnsonLb4_ok,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_zkShrinker_rejects_wr3,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_zkShrinker_rejects_small_trace,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_zkShrinker_rejects_degree5_lb2,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_zkShrinker_rejects_cross_mode_replay,
  ``Ix.Cert.Compression.StarkShrinkerZk.negControl_zkShrinker_rejects_unblinded_accumulators,
  ``Aiur.derivation_sound,
  ``Aiur.compiler_sound,
  ``Aiur.evaluation_complete,
  ``Aiur.compiler_correct,
  ``Aiur.memo_acyclic_sound,
  ``Aiur.compiler_heap_complete,
  ``Aiur.compiler_heap_complete_finite,
  ``Aiur.compiler_run_complete,
  ``Aiur.memo_run_complete,
  ``Aiur.compiler_heap_sound,
  ``Aiur.compiler_entry_sound,
  ``Aiur.memo_acyclic_heap_sound,
  ``Aiur.checker_sound,
  ``Aiur.checker_heap_sound,
  ``Aiur.checker_run_complete,
  ``Aiur.checkerMemo_run_complete,
  ``Aiur.checkerMemo_acyclic_heap_sound,
  ``Aiur.Generic.Specialized.native_entry_iff,
  ``Aiur.Generic.Specialized.native_evalCall_iff,
  ``Aiur.Generic.Specialized.heap_complete,
  ``Aiur.Generic.Specialized.heap_sound,
  ``Aiur.Generic.Specialized.memo_acyclic_heap_sound,
  ``Aiur.Generic.Specialized.checker_heap_sound,
  ``Aiur.Generic.Specialized.checkerMemo_acyclic_heap_sound,
  ``Aiur.Generic.Compiled.native_entry_iff,
  ``Aiur.Generic.Compiled.heap_complete,
  ``Aiur.Generic.Compiled.heap_sound,
  ``Aiur.Generic.Compiled.checker_heap_sound,
  ``Aiur.Generic.Compiled.checkerMemo_acyclic_heap_sound,
  ``Aiur.Generic.Compiled.check_sound,
  ``Aiur.Generic.Compiled.checkMemo_acyclic_sound,
  ``Aiur.Optimized.GenericArtifact.native_entry_iff,
  ``Aiur.Optimized.GenericArtifact.heap_complete,
  ``Aiur.Optimized.GenericArtifact.heap_sound,
  ``Aiur.Optimized.GenericArtifact.checker_heap_sound,
  ``Aiur.Optimized.GenericArtifact.checkerMemo_acyclic_heap_sound,
  ``Aiur.Optimized.GenericArtifact.check_sound,
  ``Aiur.Optimized.ModulesArtifact.check_complete,
  ``Aiur.Optimized.ModulesArtifact.checkMemo_complete,
  ``Aiur.Optimized.ModulesArtifact.check_sound,
  ``Aiur.Optimized.ModulesArtifact.checkMemo_acyclic_sound,
  ``Aiur.Optimized.ModulesArtifact.physical_heap_sound,
  ``Aiur.Optimized.ModulesArtifact.grouped_heap_sound,
  ``Aiur.Optimized.ModulesArtifact.grouped_activated_heap_sound,
  ``Aiur.Optimized.Physical.Prepared.derives_iff,
  ``Aiur.Optimized.Physical.Prepared.entry_sound,
  ``Aiur.Optimized.Physical.Prepared.native_heap_sound,
  ``Aiur.Optimized.Physical.Prepared.grouped_native_heap_sound,
  ``Aiur.Optimized.Physical.Prepared.grouped_activated_native_heap_sound,
  ``Aiur.Optimized.Grouping.Plan.localRule_iff,
  ``Aiur.Optimized.Grouping.Plan.derives_sound,
  ``Aiur.Optimized.Grouping.Plan.derives_complete,
  ``Aiur.Optimized.Grouping.Plan.derives_iff,
  ``Aiur.Optimized.Grouping.Plan.activatedLocalRule_iff,
  ``Aiur.Optimized.Grouping.Plan.activatedDerives_sound,
  ``Aiur.Optimized.Grouping.Plan.activatedDerives_iff,
  ``Aiur.Optimized.Activation.active_rule_iff,
  ``Aiur.Optimized.Activation.activeRule_iff,
  ``Aiur.Modules.Prepared.physical_heap_sound,
  ``Aiur.Modules.Prepared.grouped_heap_sound,
  ``Aiur.Modules.Prepared.grouped_activated_heap_sound,
  ``Aiur.Circuit.CycleLength.no_cycle,
  ``Aiur.Circuit.MemoDerivation.acyclic_of_steps,
  ``Aiur.Circuit.MemoDerivation.exists_of_balance,
  ``Aiur.Optimized.Depth.compileChip_localRule,
  ``Aiur.Optimized.Depth.compileChip_lift,
  ``Aiur.Optimized.Depth.rangeClaim,
  ``Aiur.Optimized.Depth.derives_erase,
  ``Aiur.Optimized.Depth.acyclic,
  ``Aiur.Optimized.Depth.checkMemo_sound,
  ``Aiur.Optimized.Depth.goldilocks_characteristic,
  ``Aiur.Optimized.Grouping.Plan.checkMemo_rules,
  ``Aiur.Optimized.Grouping.Plan.checkMemo_graph,
  ``Aiur.Optimized.Depth.plan_checkMemo_sound,
  ``Aiur.Optimized.Physical.Prepared.depth_native_heap_sound,
  ``Aiur.Optimized.Physical.Prepared.depth_grouped_activated_heap_sound,
  ``Aiur.Modules.Prepared.depth_grouped_activated_heap_sound,
  ``Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks,
  ``Aiur.ROMEvalCall.realizeCells,
  ``Aiur.Generic.SourceSemantics.ObsFn.erase,
  ``Aiur.Generic.SourceSemantics.EvalFn.observe,
  ``Aiur.Generic.SourceSemantics.ObsFn.represented,
  ``Aiur.Generic.SourceSemantics.ObsFn.callsInROM,
  ``Aiur.Generic.Source.world_preparesFromArgs,
  ``Aiur.Optimized.Physical.Prepared.native_heap_sound_observed,
  ``Aiur.Optimized.ModulesArtifact.grouped_activated_heap_sound_observed,
  ``Aiur.Modules.Prepared.grouped_activated_heap_sound_observed,
  ``Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_observed,
  ``Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks_observed,
  ``Aiur.Optimized.Physical.Prepared.grouped_activated_native_heap_sound_observed,
  ``Aiur.Optimized.Physical.Prepared.depth_grouped_activated_native_heap_sound_observed,
  ``Aiur.Optimized.Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed,
  ``Aiur.Library.Carry.recover,
  ``Aiur.Library.Carry.fullRows_iff,
  ``Aiur.Library.Carry.mapEntries_iff,
  ``Aiur.Library.U8.nat_xor_and_sum,
  ``Aiur.Library.U8.nat_xor_or_sum,
  ``Aiur.Library.U8.xor_and_sum,
  ``Aiur.Library.U8.xor_or_sum,
  ``Aiur.Library.U8.and_field,
  ``Aiur.Library.U8.or_field,
  ``Aiur.Library.U8Facts.xor_lt_256,
  ``Aiur.Library.U8Facts.xor_and_identity,
  ``Aiur.Library.U8Facts.xor_or_identity,
  ``Aiur.Library.U8Facts.land_128_div,
  ``Aiur.Library.U32.add_check_iff,
  ``Aiur.Library.U32.add3_check_iff,
  ``Aiur.Library.U32.add_words_check_iff,
  ``Aiur.Library.U32.add3_words_check_iff,
  ``Aiur.Library.U32.sub_sound,
  ``Aiur.Library.U32.compare_fields_sound,
  ``Aiur.Library.U32.Goldilocks.modulus_prime,
  ``Aiur.Library.U32.Goldilocks.compatible,
  ``Aiur.Library.U64.is_zero_sound,
  ``Aiur.Library.U64.eq_sound,
  ``Aiur.Library.U64.add_sound,
  ``Aiur.Library.U64.wrapping_succ_sound,
  ``Aiur.Library.U64.wrapping_succ_bytes_sound,
  ``Aiur.Library.U64.saturating_pred_sound,
  ``Aiur.Library.U64.to_field_sound,
  ``Aiur.Library.U64.sub_with_borrow_sound,
  ``Aiur.Library.U64.mul_column_sound,
  ``Aiur.Library.U64.mul_sound,
  ``Aiur.Library.U64.and_sound,
  ``Aiur.Library.U64.or_sound,
  ``Aiur.Library.U64.xor_sound,
  ``Aiur.Library.U64.from_field_sound,
  ``Aiur.Library.U64.from_field_unique,
  ``Aiur.Library.U64.Goldilocks.compatible,
  ``Aiur.Library.Blake3.iv_spec,
  ``Aiur.Library.Blake3.rotr8_spec,
  ``Aiur.Library.Blake3.rotr16_spec,
  ``Aiur.Library.Blake3.xor_spec,
  ``Aiur.Library.Blake3.xor_rotr12_spec,
  ``Aiur.Library.Blake3.xor_rotr7_spec,
  ``Aiur.Library.Blake3.g_function_spec,
  ``Aiur.Library.Blake3.g_spec,
  ``Aiur.Library.Blake3.round_spec,
  ``Aiur.Library.Blake3.permute_spec,
  ``Aiur.Library.Blake3.compress_inner_i_spec,
  ``Aiur.Library.Blake3.counter_split_spec,
  ``Aiur.Library.Blake3.compress_spec,
  ``Aiur.Library.Blake3.pad_block_spec,
  ``Aiur.Library.Blake3.bytes_to_block_spec,
  ``Aiur.Library.Blake3.chunk_single_root_spec,
  ``Aiur.Library.Blake3.next_layer_pair_spec,
  ``Aiur.Library.Blake3.compress_layer_two_spec,
  ``Aiur.Library.Blake3.compress_layer_step_spec,
  ``Aiur.Library.Blake3.digest_bytes_spec,
  ``Aiur.Library.Blake3.cvBytes_inj,
  ``Aiur.Library.Blake3.pack_digest_inj,
  ``Aiur.Library.Blake3.address_to_fields_inj,
  ``Aiur.Library.Blake3.verify_bytes_against_iff,
  ``Aiur.Library.Blake3.Goldilocks.u64_compatible,
  ``Blake3.Pure.mergeLevels_chunkOutputs,
  ``Blake3.Pure.digest_eq_mergeLevels,
  ``Aiur.Library.Blake3.compress_layer_spec,
  ``Aiur.Library.Blake3.hashBlocks_chunks,
  ``Aiur.Library.Blake3.hash_model_spec,
  ``Aiur.Library.Blake3.verify_bytes_against_model_iff,
  ``Aiur.Heap.Extends.refl,
  ``Aiur.Heap.Extends.trans,
  ``Aiur.Heap.Extends.length_le,
  ``Aiur.Heap.Extends.getElem?_eq,
  ``Aiur.Heap.Extends.loadValue_eq,
  ``Aiur.EvalExpr.heap_extends,
  ``Aiur.EvalArgs.heap_extends,
  ``Aiur.EvalFn.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalExpr.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalArgs.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalExit.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalFn.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalArgsExit.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalList.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalFields.heap_extends,
  ``Aiur.Generic.SourceSemantics.EvalPath.heap_extends,
  ``Aiur.HeapMono.const,
  ``Aiur.HeapMono.and,
  ``Aiur.HeapMono.or,
  ``Aiur.HeapMono.ex,
  ``Aiur.HeapMono.all,
  ``Aiur.HeapMono.derefTyped,
  ``Aiur.HeapMono.deref,
  ``Aiur.Represents.heapMono,
  ``Aiur.RepLinkedList.mono,
  ``Aiur.HeapMono.repLinkedList,
  ``Aiur.RepBinaryTree.mono,
  ``Aiur.HeapMono.repBinaryTree,
  ``Aiur.Library.repU8_heapMono,
  ``Aiur.Library.repU8_inj,
  ``Aiur.Library.repU32_heapMono,
  ``Aiur.Library.repU64_heapMono,
  ``Aiur.Library.RepOption.mono,
  ``Aiur.Library.repOption_heapMono,
  ``Aiur.Library.List.repList_heapMono,
  ``Aiur.Library.List.repList_inj,
  ``Aiur.Library.List.allocNil_extends,
  ``Aiur.Library.List.allocNil_rep,
  ``Aiur.Library.List.allocCons_extends,
  ``Aiur.Library.List.allocCons_rep,
  ``Aiur.Library.List.allocValues_extends,
  ``Aiur.Library.List.allocValues_rep,
  ``Aiur.Library.List.is_empty_spec,
  ``Aiur.Library.List.is_empty_one_iff,
  ``Aiur.Library.List.is_empty_zero_iff,
  ``Aiur.Library.List.reverse_acc_spec,
  ``Aiur.Library.List.reverse_spec,
  ``Aiur.Library.List.snoc_spec,
  ``Aiur.Library.List.Word.checked_depth_succ_sound,
  ``Aiur.Library.List.Word.depth_checked_iff,
  ``Aiur.Library.List.Word.depth_checked_some_iff,
  ``Aiur.Library.List.Word.length_u64_spec,
  ``Aiur.Library.List.Word.length_u64_toNat_of_lt,
  ``Aiur.Library.List.Word.length_u64_of_depth_checked,
  ``Aiur.Library.List.Word.lookup_u64_spec,
  ``Aiur.Library.List.Word.lookup_u64_rep,
  ``Aiur.Library.Bytes.repAddress_heapMono,
  ``Aiur.Library.Bytes.repAddressRef_heapMono,
  ``Aiur.Library.Bytes.repByteStream_heapMono,
  ``Aiur.Library.Bytes.repAddress_inj,
  ``Aiur.Library.Bytes.repAddressRef_inj,
  ``Aiur.Library.Bytes.repByteStream_inj,
  ``Aiur.Library.Bytes.address_eq_spec,
  ``Aiur.Library.Bytes.address_eq_one_iff,
  ``Aiur.Library.Bytes.address_eq_zero_iff,
  ``Aiur.Library.Bytes.read_byte_stream_length,
  ``Aiur.Library.Bytes.read_byte_stream_getElem,
  ``Aiur.Library.Bytes.alloc_byte_stream_extends,
  ``Aiur.Library.Bytes.alloc_byte_stream_rep,
  ``Aiur.Library.Bytes.read_byte_stream_spec,
  ``Aiur.Library.Bytes.read_finite_byte_stream_spec,
  ``Aiur.evalExpr_literal_iff,
  ``Aiur.evalExpr_var_iff,
  ``Aiur.evalExpr_tuple_iff,
  ``Aiur.evalExpr_construct_iff,
  ``Aiur.evalExpr_project_iff,
  ``Aiur.evalExpr_letValue_iff,
  ``Aiur.evalExpr_store_iff,
  ``Aiur.evalExpr_load_iff,
  ``Aiur.evalExpr_hint_iff,
  ``Aiur.evalExpr_neg_iff,
  ``Aiur.evalExpr_assertEq_iff,
  ``Aiur.evalExpr_binary_iff,
  ``Aiur.evalExpr_call_iff,
  ``Aiur.evalFn_iff,
  ``Aiur.evalExpr_call_function_iff,
  ``Aiur.evalExpr_call_table_iff,
  ``Aiur.evalExpr_matchValue_iff,
  ``Aiur.evalArgs_nil_iff,
  ``Aiur.evalArgs_cons_iff,
  ``Aiur.evalExpr_let_hint_invariance,
  ``Aiur.evalFn_hint_invariance,
  ``Aiur.Generic.SourceSemantics.evalExpr_literal_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_var_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_tuple_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_array_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_let_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_store_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_load_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_hint_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_builtin_iff,
  ``Aiur.Generic.SourceSemantics.evalArgs_nil_iff,
  ``Aiur.Generic.SourceSemantics.evalArgs_cons_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_assertEq_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_binary_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_neg_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_block_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_call_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_matchValue_iff,
  ``Aiur.Generic.SourceSemantics.evalFn_step_iff,
  ``Aiur.Generic.SourceSemantics.evalExpr_let_hint_invariance,
  ``Aiur.Modules.Prepared.evalFn_iff,
  ``Aiur.Library.RBTreeMap.LawfulCmp.cmp_refl,
  ``Aiur.Library.RBTreeMap.LawfulCmp.lt_irrefl,
  ``Aiur.Library.RBTreeMap.LawfulCmp.gt_irrefl,
  ``Aiur.Library.RBTreeMap.LawfulCmp.lt_asymm,
  ``Aiur.Library.RBTreeMap.LawfulCmp.lt_ne,
  ``Aiur.Library.RBTreeMap.LawfulCmp.gt_of_lt,
  ``Aiur.Library.RBTreeMap.LawfulCmp.lt_of_gt,
  ``Aiur.Library.RBTreeMap.LawfulCmp.trichotomous,
  ``Aiur.Library.RBTreeMap.lawfulCmp_nat,
  ``Aiur.Library.RBTreeMap.canonOrdThen_assoc,
  ``Aiur.Library.RBTreeMap.lexCmpNat_append,
  ``Aiur.Library.RBTreeMap.lawfulCmp_lexCmpNat,
  ``Aiur.Library.RBTreeMap.compare_chunkVal_eq_lexCmpNat,
  ``Aiur.Library.RBTreeMap.lawfulCmp_canonAddrCmp,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_refl,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_eq_iff,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_irrefl,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_trans,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_asymm,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_trichotomous,
  ``Aiur.Library.RBTreeMap.canon_addr_cmp_gt_iff,
  ``Aiur.Library.RBTreeMap.RBTree.ofBinaryTree_toBinaryTree,
  ``Aiur.Library.RBTreeMap.RBTree.toBinaryTree_ofBinaryTree,
  ``Aiur.Library.RBTreeMap.RepRBTreePtr.mono,
  ``Aiur.Library.RBTreeMap.HeapMono.repRBTreePtr,
  ``Aiur.Library.RBTreeMap.balanceFix_cases,
  ``Aiur.Library.RBTreeMap.AllKeys.imp,
  ``Aiur.Library.RBTreeMap.allKeys_balanceFix,
  ``Aiur.Library.RBTreeMap.allKeys_balance,
  ``Aiur.Library.RBTreeMap.allKeys_ins,
  ``Aiur.Library.RBTreeMap.rbtree_bst_balance,
  ``Aiur.Library.RBTreeMap.rbtree_bst_ins,
  ``Aiur.Library.RBTreeMap.rbtree_bst_insert,
  ``Aiur.Library.RBTreeMap.balance_lookup_eq,
  ``Aiur.Library.RBTreeMap.ins_lookup_eq,
  ``Aiur.Library.RBTreeMap.rbtree_get_insert,
  ``Aiur.Library.RBTreeMap.rbtree_get_insert_self,
  ``Aiur.Library.RBTreeMap.rbtree_get_insert_ne,
  ``Aiur.Library.RBTreeMap.mem_toList_imp_allKeys,
  ``Aiur.Library.RBTreeMap.allKeys_iff_forall_mem_toList,
  ``Aiur.Library.RBTreeMap.rbtreeGet_eq_some_iff_mem_toList,
  ``Aiur.Library.RBTreeMap.rbtreeGet_eq_none_iff_forall_ne,
  ``Aiur.Library.RBTreeMap.toList_buildBalancedTree,
  ``Aiur.Library.RBTreeMap.bst_buildBalancedTree,
  ``Aiur.Library.RBTreeMap.role_tree_get_eq_some_iff,
  ``Aiur.Library.RBTreeMap.role_tree_get_eq_none_iff,
  ``Aiur.Library.IxVMRep.nat_lt_256_inj,
  ``Aiur.Library.IxVMRep.repU32_det,
  ``Aiur.Library.IxVMRep.repU64_det,
  ``Aiur.Library.IxVMRep.repAddress_det,
  ``Aiur.Library.IxVMRep.repAddressRef_det,
  ``Aiur.Library.IxVMRep.repOption_det,
  ``Aiur.Library.IxVMRep.repLinkedList_det,
  ``Aiur.Library.IxVMRep.repList_det,
  ``Aiur.Library.IxVMRep.repBinaryTree_det,
  ``Aiur.Library.IxVMRep.repRBTreePtr_det,
  ``Aiur.Library.IxVMRep.RepIxVMUniv.mono,
  ``Aiur.Library.IxVMRep.HeapMono.repIxVMUniv,
  ``Aiur.Library.IxVMRep.RepIxVMUniv.det,
  ``Aiur.Library.IxVMRep.RepIxVMIExpr.mono,
  ``Aiur.Library.IxVMRep.HeapMono.repIxVMIExpr,
  ``Aiur.Library.IxVMRep.RepIxVMIExpr.det,
  ``Aiur.Library.IxVMRep.RepIxVMKUniv.mono,
  ``Aiur.Library.IxVMRep.repIxVMKUniv_heapMono₂,
  ``Aiur.Library.IxVMRep.HeapMono.repIxVMKUniv,
  ``Aiur.Library.IxVMRep.RepIxVMKUniv.det,
  ``Aiur.Library.IxVMRep.RepIxVMKExpr.mono,
  ``Aiur.Library.IxVMRep.HeapMono.repIxVMKExpr,
  ``Aiur.Library.IxVMRep.RepIxVMKExpr.det,
  ``Aiur.Library.IxVMRep.RepRoleEvidence.mono,
  ``Aiur.Library.IxVMRep.repRoleEvidence_heapMono₂,
  ``Aiur.Library.IxVMRep.RepRoleEvidence.det,
  ``Aiur.Library.IxVMRep.IxVMRoleTable.ext,
  ``Aiur.Library.IxVMRep.repRoleAddrLabel_heapMono₂,
  ``Aiur.Library.IxVMRep.repRoleAddrLabel_det,
  ``Aiur.Library.IxVMRep.RepRoleCtx.mono,
  ``Aiur.Library.IxVMRep.HeapMono.repRoleCtx,
  ``Aiur.Library.IxVMRep.RepRoleCtx.det,
  ``Aiur.Library.IxVMRep.ingress_verify_stream_sound,
  ``Aiur.Library.IxVMRep.repTag4_heapMono₂,
  ``Aiur.Library.IxVMRep.repTag4_inj,
  ``Aiur.Library.IxVMRep.tag_header_split_unique,
  ``Aiur.Library.IxVMRep.tagn4_header_split_unique,
  ``Aiur.Library.IxVMRep.tagn2_header_split_unique,
  ``Aiur.Library.IxVMRep.u64ValLeBytes_lt,
  ``Aiur.Library.IxVMRep.toNat_u64OfLeBytes,
  ``Aiur.Library.IxVMRep.u64OfLeBytes_nil,
  ``Aiur.Library.IxVMRep.u64OfLeBytes_singleton,
  ``Aiur.Library.IxVMRep.u64OfLeBytes_pair,
  ``Aiur.Library.IxVMRep.tagn_tail_two_byte_spec,
  ``Aiur.MultiStarkSpec.checkMemo_of_inspected_field_balance,
  ``Aiur.MultiStarkSpec.depth_sound_of_inspected_field_balance_goldilocks,
  ``Aiur.MultiStarkBridge.circuitRowSatisfied_retune_compile_iff,
  ``Aiur.MultiStarkBridge.circuitRowLedger_retune_compile_eq,
  ``Aiur.MultiStarkBridge.batch_stage2_logup_eq_trimmed_sum,
  ``Aiur.MultiStarkBridge.trimmed_ledger_zero_of_logup_sum,
  ``Aiur.MultiStarkBridge.card_stage2_logup_bad_beta_le,
  ``Aiur.MultiStarkBridge.checkEnables_implies_unit_weight,
  ``Aiur.MultiStarkBridge.extractWidthROM_valid_unsegmented,
  ``Aiur.MultiStarkBridge.extractWidthROM_valid_segmented_zmod,
  ``Aiur.MultiStarkBridge.lowerFullSystem_row_implies_inspectRow,
  ``Aiur.MultiStarkBridge.lowerFullSystem_satisfied_implies_checkMemo,
  ``Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks,
  ``Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_eval_goldilocks,
  ``Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks,
  ``Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_goldilocks
]

/-- The imported audit modules and their repository-relative source files, whose `#check`
commands must match `roots` exactly (enforced at compile time by `#check_audit_roots`). -/
def auditSources : Array (Lean.Name × System.FilePath) := #[
  (`Ix.Cert.MultiStark.Audit, "Ix/Cert/MultiStark/Audit.lean"),
  (`Ix.Cert.MultiStarkRefinement.Audit, "Ix/Cert/MultiStarkRefinement/Audit.lean"),
  (`Ix.Cert.Aggr.Audit, "Ix/Cert/Aggr/Audit.lean"),
  (`Ix.Cert.Compression.Audit, "Ix/Cert/Compression/Audit.lean"),
  (`Ix.Cert.Compression.Bls12381.Audit, "Ix/Cert/Compression/Bls12381/Audit.lean"),
  (`Ix.Cert.Compression.StarkShrinkerAudit, "Ix/Cert/Compression/StarkShrinkerAudit.lean"),
  (`Aiur.Audit, "Aiur/Aiur/Audit.lean")
]

private def stripLeanCommentsAndStrings (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out : Array Char := Array.mkEmpty chars.size
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  for _ in [:chars.size] do
    if h : i < chars.size then
      let c := chars[i]
      let next? := chars[i + 1]?
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        else
          out := out.push ' '
        i := i + 1
      else if inStr then
        if esc then
          esc := false
          out := out.push ' '
        else if c == '\\' then
          esc := true
          out := out.push ' '
        else if c == '"' then
          inStr := false
          out := out.push ' '
        else
          out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
      else if blockDepth > 0 then
        if c == '/' && next? == some '-' then
          blockDepth := blockDepth + 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '-' && next? == some '/' then
          blockDepth := blockDepth - 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else
          out := out.push (if c == '\n' then '\n' else ' ')
          i := i + 1
      else
        if c == '-' && next? == some '-' then
          inLine := true
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '/' && next? == some '-' then
          blockDepth := 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          out := out.push ' '
          i := i + 1
        else
          out := out.push c
          i := i + 1
    else
      break
  return String.ofList out.toList

private def splitWhitespace (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

private def extractAuditCheckNames (text : String) : Array String := Id.run do
  let toks := splitWhitespace (stripLeanCommentsAndStrings text)
  let mut out : Array String := #[]
  let mut i := 0
  while i < toks.size do
    if toks[i]! == "#check" then
      if h : i + 1 < toks.size then
        let raw := toks[i + 1]
        let name := match raw.toList with
          | '@' :: cs => String.ofList cs
          | _ => raw
        if !name.isEmpty then
          out := out.push name
        i := i + 2
      else
        i := i + 1
    else
      i := i + 1
  return out

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/statement-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IX_STATEMENT_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/statement-closure-manifest.txt`. -/
def pinnedDigest : String := "5f14bb75009e64e3293d0887afc75ca6d41fd6b7a97059fe22b9b0358fe573e6"

open Lean Elab Command in
/-- Mechanical drift check (IX-51): verify that every imported audit module is listed in
`auditSources` and that `roots` matches the exact set of constants `#check`ed across all
imported audit modules (no missing roots, no stale extras, no duplicates). -/
elab "#check_audit_roots" : command => do
  let env ← getEnv
  let trackedMods : Std.HashSet Lean.Name :=
    auditSources.foldl (fun s p => s.insert p.1) {}
  let mut untracked : Array String := #[]
  for imp in env.header.imports do
    if imp.module != `IxCK.Kernel.Audit.ClosureManifest && imp.module != `Init &&
        !trackedMods.contains imp.module then
      untracked := untracked.push imp.module.toString
  if !untracked.isEmpty then
    throwError "StatementClosureManifest: imported audit module(s) not listed in auditSources: {untracked.toList}"
  let mut audited : Array String := #[]
  let mut auditedSet : Std.HashSet String := {}
  for (_, relPath) in auditSources do
    let resolved ← Ix.Kernel.Audit.ClosureManifest.resolveManifestPath relPath
    let text ← IO.FS.readFile resolved
    for name in extractAuditCheckNames text do
      audited := audited.push name
      auditedSet := auditedSet.insert name
  let mut rootSet : Std.HashSet String := {}
  let mut dupRoots : Array String := #[]
  for r in roots do
    let s := r.toString
    if rootSet.contains s then
      dupRoots := dupRoots.push s
    rootSet := rootSet.insert s
  let missing := audited.filter (!rootSet.contains ·)
  let extra := (roots.map (·.toString)).filter (!auditedSet.contains ·)
  if !dupRoots.isEmpty || !missing.isEmpty || !extra.isEmpty then
    let fmt (xs : Array String) : String := "\n  ".intercalate (xs.toList.take 40)
    throwError (m!"StatementClosureManifest roots drifted from imported audit `#check` pins " ++
      m!"(audited={audited.size}, roots={roots.size}, duplicates={dupRoots.size}, " ++
      m!"missing={missing.size}, extra={extra.size}):\n" ++
      m!"Missing from roots:\n  {fmt missing}\n" ++
      m!"Extra in roots:\n  {fmt extra}\n" ++
      m!"Duplicate roots:\n  {fmt dupRoots}")

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_STATEMENT_CLOSURE_MANIFEST_WRITE"

#check_audit_roots
#check_closure_manifest

end Ix.Cert.StatementClosureManifest

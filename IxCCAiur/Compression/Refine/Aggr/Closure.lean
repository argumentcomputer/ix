import IxCCAiur.Compression.Refine.Aggr.Static
import Ix.Cert.MultiStarkSource.Lookup

/-! # Closed sets of the aggregator's functions (`Refine.Aggr.Closure`)

`leafNames` is a set of functions of the aggregator closed under call sites (`leafNames_closed`,
checked by the kernel). It contains every function the child check's readers, hashes and claim
accessors call, and none of the names whose recorded calls locate a child: the child check
`aggr_verify_child`, `read_system`, `read_claims`, `verify_batch`, `aggr_load_sys` and
`aggr_dynamic_link` (`not_mem_leafNames`). So the calls recorded below such a function never
include one of those. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

/-- The functions below the child check's callees, closed under call sites. -/
def leafNames : List String := [
  "${\"name\":\"Lists::concat\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}",
  "${\"name\":\"Lists::drop\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}",
  "${\"name\":\"Lists::is_empty\",\"types\":[\"field\"]}",
  "${\"name\":\"Lists::length\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}",
  "${\"name\":\"Lists::lookup\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}",
  "Aggregation::aggr_assert_digest",
  "Aggregation::aggr_claim_digest",
  "Aggregation::aggr_claim_field",
  "Aggregation::aggr_only_claim",
  "array",
  "Blake3::bytes_to_block",
  "Blake3::compress",
  "Blake3::compress_block",
  "Blake3::compress_chunks",
  "Blake3::compress_init",
  "Blake3::compress_inner_j",
  "Blake3::compress_layer",
  "Blake3::finish",
  "Blake3::g_function",
  "Blake3::hash",
  "Blake3::hash_blocks",
  "Blake3::iv",
  "Blake3::next_layer",
  "Blake3::pack_digest",
  "Blake3::pack_word",
  "Blake3::pad_block",
  "Blake3::take_block",
  "element",
  "field",
  "Fields::is_zero",
  "Goldilocks::gl_lt_p",
  "Goldilocks::gl_to_bytes",
  "Goldilocks::gl_val",
  "length",
  "Lists::length",
  "name",
  "ProofDeserialize::assert_u64_list_list_lt_p",
  "ProofDeserialize::assert_u64_list_lt_p",
  "ProofDeserialize::read_active",
  "ProofDeserialize::read_active_n",
  "ProofDeserialize::read_batch",
  "ProofDeserialize::read_batch_opening",
  "ProofDeserialize::read_batch_opening_vec",
  "ProofDeserialize::read_batch_opening_vec_n",
  "ProofDeserialize::read_commitments",
  "ProofDeserialize::read_commit_phase_step",
  "ProofDeserialize::read_commit_phase_step_vec",
  "ProofDeserialize::read_commit_phase_step_vec_n",
  "ProofDeserialize::read_count",
  "ProofDeserialize::read_count_at",
  "ProofDeserialize::read_digest_at",
  "ProofDeserialize::read_digest_vec_at",
  "ProofDeserialize::read_digest_vec_at_n",
  "ProofDeserialize::read_ext_at",
  "ProofDeserialize::read_ext_vec",
  "ProofDeserialize::read_ext_vec_n",
  "ProofDeserialize::read_ext_vec_vec",
  "ProofDeserialize::read_ext_vec_vec_n",
  "ProofDeserialize::read_fri_proof",
  "ProofDeserialize::read_header",
  "ProofDeserialize::read_header_vec",
  "ProofDeserialize::read_header_vec_n",
  "ProofDeserialize::read_merkle_cap_at",
  "ProofDeserialize::read_merkle_cap_vec",
  "ProofDeserialize::read_merkle_cap_vec_n",
  "ProofDeserialize::read_message",
  "ProofDeserialize::read_message_vec",
  "ProofDeserialize::read_message_vec_n",
  "ProofDeserialize::read_opened_round",
  "ProofDeserialize::read_opened_round_n",
  "ProofDeserialize::read_preprocessed",
  "ProofDeserialize::read_proof",
  "ProofDeserialize::read_proof_vec",
  "ProofDeserialize::read_proof_vec_n",
  "ProofDeserialize::read_u64",
  "ProofDeserialize::read_u64_at",
  "ProofDeserialize::read_u64_vec",
  "ProofDeserialize::read_u64_vec_n",
  "ProofDeserialize::read_u64_vec_vec",
  "ProofDeserialize::read_u64_vec_vec_n",
  "ProofDeserialize::read_u64_vec_vec_vec",
  "ProofDeserialize::read_u64_vec_vec_vec_n",
  "ProofDeserialize::read_u8",
  "ProofDeserialize::read_u8_at",
  "ProofDeserialize::read_u8_vec",
  "ProofDeserialize::read_u8_vec_n",
  "StarkIO::read_byte_stream",
  "StarkVerifier::read_claims_n",
  "StarkVerifier::read_claim_vals_n",
  "StarkVerifier::read_one_claim",
  "StarkVerifier::sys_pinning",
  "SystemDeserialize::byte_popcount",
  "SystemDeserialize::cons_shape7",
  "SystemDeserialize::lookup_groups_count",
  "SystemDeserialize::read_field",
  "SystemDeserialize::read_node_ids_n",
  "SystemDeserialize::read_nodes_n",
  "SystemDeserialize::read_opt_commit",
  "SystemDeserialize::read_opt_idx_n",
  "SystemDeserialize::read_sys_circuit",
  "SystemDeserialize::read_sys_circuits_n",
  "SystemDeserialize::read_sys_lookup",
  "SystemDeserialize::read_sys_lookups_n",
  "SystemDeserialize::read_sys_params",
  "SystemDeserialize::read_vk_cap_n",
  "SystemDeserialize::read_vk_digest",
  "SystemDeserialize::read_vk_tag",
  "SystemDeserialize::read_vk_u16",
  "SystemDeserialize::read_vk_u16_limb",
  "SystemDeserialize::read_vk_u32_limb",
  "SystemDeserialize::read_vk_u64",
  "SystemDeserialize::read_vk_u8",
  "SystemDeserialize::trailer_ranked",
  "types",
  "UInt32::add",
  "UInt32::add3",
  "UInt32::compact",
  "UInt32::compact_field",
  "UInt32::from_bytes",
  "UInt32::from_fields",
  "UInt32::less_than_fields",
  "UInt32::rotr16",
  "UInt32::rotr8",
  "UInt32::xor",
  "UInt32::xor_rotr12",
  "UInt32::xor_rotr7",
  "UInt64::is_zero",
  "UInt64::to_field",
  "UInt64::wrapping_succ",
  "UInt8::bit_decomposition",
  "UInt8::from_field",
  "UInt8::from_fields",
  "UInt8::join4",
  "UInt8::join7",
  "UInt8::range_pair",
  "UInt8::raw_bit_decomposition",
  "UInt8::raw_xor",
  "UInt8::raw_xor_split4",
  "UInt8::raw_xor_split7",
  "UInt8::to_field",
  "UInt8::xor",
  "UInt8::xor_split4",
  "UInt8::xor_split7"
  ]

theorem leafNames_check : closedCheck MultiStarkSource.Aggregate.source leafNames = true := by
  decide +kernel

theorem leafNames_closed : Closed MultiStarkSource.Aggregate.W (· ∈ leafNames) :=
  closed_of_check leafNames_check

theorem not_mem_leafNames :
    "Aggregation::aggr_verify_child" ∉ leafNames ∧ "SystemDeserialize::read_system" ∉ leafNames ∧
      "StarkVerifier::read_claims" ∉ leafNames ∧ "StarkVerifier::verify_batch" ∉ leafNames ∧
      "Aggregation::aggr_load_sys" ∉ leafNames ∧ "Aggregation::aggr_dynamic_link" ∉ leafNames := by
  decide +kernel

end Refine.Aggr

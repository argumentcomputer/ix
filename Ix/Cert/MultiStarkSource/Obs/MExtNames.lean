import Ix.Cert.MultiStarkSource.Obs.ExtDerive

set_option autoImplicit false

/-! The instance names and constant facts that the path lemmas of the extended deriver's
functions (`Obs.MAggrHint1` … `Obs.MAggrHint3`, `Obs.MStarkIO`, `Obs.MEntry`) normalize and
`Obs.Names` lacks, declared once in `MultiStarkSource.Aggregate.Obs.Names`. -/

#multistark_obs_ext_names "Aggregation::aggr_read_32" "Aggregation::aggr_load_canonical_tree"
  "Aggregation::aggr_discharge_choice" "Aggregation::aggr_load_preimage"
  "Aggregation::aggr_load_preimage_addr" "Aggregation::aggr_load_sys"
  "Aggregation::aggr_verify_child" "Aggregation::aggr_pair" "Aggregation::aggr_pair_structural"
  "Aggregation::aggr_discharge_binding" "Aggregation::aggr_cross_binding"
  "Aggregation::aggr_catalog_join" "Aggregation::aggr_load_preamble"
  "Aggregation::aggr_output_range" "Aggregation::aggr_range_leaf"
  "Aggregation::aggr_verify_bridge_cert" "StarkIO::read_byte_stream" "MultiStark::ix_aggr"
  "ProofDeserialize::read_u8_at" "ProofDeserialize::read_u64_at" "UInt64::from_field"
  "Aggregation::aggr_dynamic_link" "Aggregation::aggr_discharge_eval"
  "Aggregation::aggr_assert_codec_arity"
  "B2M16::take_word8" "B2M16::take_words4" "B2M16::take_block128"
  "B2M16::take_chunk_blocks" "B2M16::compress_chunk_blocks" "B2M16::hash"
  "Blake2b512::compress_pair"

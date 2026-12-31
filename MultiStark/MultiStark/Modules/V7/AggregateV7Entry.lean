import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Recursive Aggregator Entrypoint (`MultiStark::ix_aggr_v7`)

Top-level entrypoint of `MultiStark.aggregateV7Program`:
- Verifies the 144-byte `B2M16` `allowed_blob` (`B2M16(ixvm_v7_vk) || verify_idx || B2M16(aggr_v7_vk) || aggr_idx`)
  on IO channel 3 against `allowed_digest : [Field; 16]` (full 64-byte `B2M16`, 16 LE `u32` limbs).
- Dispatches shape `0..20` from IO channel 6 to `AggregationV7` over native Protocol `v7`
  (`F9 00`, `GoldilocksExt5` + `BLAKE2b-512` + Stage-1 pinning) child STARK proofs —
  ZERO `Fp^3` and ZERO `BLAKE3`! -/

namespace MultiStark.V7

def aggregateV7Entry : Aiur.Modules.Program Nat := aiur⟦
module MultiStark {
  fn ix_aggr_v7(allowed_digest: [Field; 16], out_claim_digest: [Field; 16]) -> () {
      let (aidx, alen) = hint::<(Field, Field)>("stark.io.info", (3, 0));
      assert_eq!(alen, 144,
        "aggr v7: allowed blob must be exactly 144 bytes");
      let allowed_bytes = StarkIO::read_byte_stream(3, aidx, alen);
      assert_eq!(AggregationV7::aggr_pack_digest64(ChallengerV7::b2m16_hash_v7(allowed_bytes)), allowed_digest,
        "aggr v7: allowed blob digest mismatch");
      let (ixvm_vk_addr, as1) = AggregationV7::aggr_read_address(allowed_bytes);
      let (verify_idx_limb, as2) = ProofDeserializeV7::read_u64(as1);
      let (self_vk_addr, as3) = AggregationV7::aggr_read_address(as2);
      let (aggr_idx_limb, astop) = ProofDeserializeV7::read_u64(as3);
      let Lists::Node::Nil = (*(astop));
      let verify_idx = UInt64::to_field(verify_idx_limb);
      let aggr_idx = UInt64::to_field(aggr_idx_limb);

      let (hidx, hlen) = hint::<(Field, Field)>("stark.io.info", (6, 0));
      assert_eq!(hlen, 1, "aggr v7: shape hint must be exactly one byte");
      let hint_bytes = StarkIO::read_byte_stream(6, hidx, hlen);
      let (shape, hstop) = AggregationV7::aggr_read_byte(hint_bytes);
      let Lists::Node::Nil = (*(hstop));
      match UInt8::to_field(shape) {
        0 => {  AggregationV7::aggr_wrap(0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        1 => {  AggregationV7::aggr_wrap(1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        2 => {  AggregationV7::aggr_pair(0, 0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        3 => {  AggregationV7::aggr_pair(0, 1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        4 => {  AggregationV7::aggr_pair(1, 0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        5 => {  AggregationV7::aggr_pair(1, 1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        6 => {  AggregationV7::aggr_pair_structural(0, 0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        7 => {  AggregationV7::aggr_pair_structural(0, 1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        8 => {  AggregationV7::aggr_pair_structural(1, 0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        9 => {  AggregationV7::aggr_pair_structural(1, 1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        10 => {  AggregationV7::aggr_range_leaf(ixvm_vk_addr, self_vk_addr, out_claim_digest) } ,
        11 => {  AggregationV7::aggr_range_join(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        12 => {  AggregationV7::aggr_range_root(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        13 => {  AggregationV7::aggr_discharge_binding(0, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        14 => {  AggregationV7::aggr_discharge_binding(1, ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        15 => {  AggregationV7::aggr_cross_binding(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        16 => {  AggregationV7::aggr_catalog_join(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        17 => {  AggregationV7::aggr_dynamic_link(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        18 => {  AggregationV7::aggr_discharge_eval(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        19 => {  AggregationV7::aggr_quad_v7(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
        20 => {  AggregationV7::aggr_quad_structural_v7(ixvm_vk_addr, self_vk_addr,
          verify_idx, aggr_idx, allowed_digest, out_claim_digest) } ,
      }
    }
}
⟧

end MultiStark.V7

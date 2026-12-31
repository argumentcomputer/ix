import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Aggregation Module (`AggregationV7`)

Full recursive aggregation of Ix claims over Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512`
+ Stage-1 pinning) and `B2M16` (144-byte `allowed_blob`, 64-byte `B2M16` addresses & Merkle
trees, 16-word full 64-byte `B2M16` claim digests) across all 21 shapes `0..20`:
- ZERO `Fp^3`, ZERO `BLAKE3`!
- Shapes `0..1`: leaf wrap / aggregate wrap (`aggr_wrap`)
- Shapes `2..5`: flat pair joins (`aggr_pair`)
- Shapes `6..9`: structural pair joins with 64-byte `B2M16` Merkle paths (`aggr_pair_structural`)
- Shapes `10..12`: sharded range verification (`aggr_range_leaf`, `aggr_range_join`, `aggr_range_root`)
  with `Ext5` (`40 B`) residuals, `B2M16` preamble digest, `1..=4096` shards, mandatory pinning
- Shapes `13..14`: role-binding discharge (`aggr_discharge_binding`)
- Shape `15`: cross-binding join (`aggr_cross_binding`, tightened: zero trailing bytes on role table)
- Shape `16`: catalog join (`aggr_catalog_join`)
- Shape `17`: dynamic link (`aggr_dynamic_link`, Protocol `v7` `CDHZ25` envelope, fail-closed codec arity,
  strict `cert_claim_addr == cert_const`)
- Shape `18`: Tier-2 eval-assumption discharge (`aggr_discharge_eval`, tightened `flags < 16`,
  `9 <= count <= 128` full role-table walk to `Nil`, Mode 2 & Mode 3a)
- Shape `19`: flat 4-child quad join (`aggr_quad_v7`, arbitrary `(k0, k1, k2, k3) ∈ {0, 1}^4`)
- Shape `20`: structural 4-child quad join with 64-byte `B2M16` Merkle paths (`aggr_quad_structural_v7`). -/

namespace MultiStark.V7

set_option maxRecDepth 16384 in
def aggregationV7 : Aiur.Modules.Program Nat := aiur⟦
module AggregationV7 {
  type U64 = UInt64::U64;
  type Ext5 = ProofDeserializeV7::Ext5;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type MerkleCap64 = ProofDeserializeV7::MerkleCap64;
  type OpenedRound5 = ProofDeserializeV7::OpenedRound5;

  enum AggrNextAssumption {
      Done,
      More(B2M16::Address64Ref, Field, Lists::List<B2M16::Address64Ref>, Lists::List<B2M16::Address64Ref>)
    }

  enum AggrNextQuad {
      Done,
      More(B2M16::Address64Ref, Field,
           Lists::List<B2M16::Address64Ref>, Lists::List<B2M16::Address64Ref>,
           Lists::List<B2M16::Address64Ref>, Lists::List<B2M16::Address64Ref>)
    }

  enum AggrOptBridge {
      NoBridge,
      SomeBridge(B2M16::Address64Ref, B2M16::Address64Ref, B2M16::Address64Ref, U64, B2M16::Address64Ref)
    }

  enum AggrOptCircuitRef {
      NoCircuitRef,
      SomeCircuitRef(B2M16::Address64Ref, U64)
    }

  fn aggr_read_byte(stream: Bytes::Stream) -> (UInt8::U8, Bytes::Stream) {
      let Lists::Node::Cons(byte, rest) = (*(stream));
      (byte, rest)
    }

  fn aggr_read_u32_le(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b0, s1) = aggr_read_byte(stream);
      let (b1, s2) = aggr_read_byte(s1);
      let (b2, s3) = aggr_read_byte(s2);
      let (b3, s4) = aggr_read_byte(s3);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
        + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3), s4)
    }

  fn aggr_read_u64(stream: Bytes::Stream) -> (U64, Bytes::Stream) {
      let (b0, s0) = aggr_read_byte(stream);
      let (b1, s1) = aggr_read_byte(s0);
      let (b2, s2) = aggr_read_byte(s1);
      let (b3, s3) = aggr_read_byte(s2);
      let (b4, s4) = aggr_read_byte(s3);
      let (b5, s5) = aggr_read_byte(s4);
      let (b6, s6) = aggr_read_byte(s5);
      let (b7, s7) = aggr_read_byte(s6);
      ([b0, b1, b2, b3, b4, b5, b6, b7], s7)
    }

  fn aggr_read_u64_list_n(stream: Bytes::Stream, n: Field) -> (Lists::List<U64>, Bytes::Stream) {
      match n {
        0 => { ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (w, s1) = aggr_read_u64(stream);
          let (rest, s2) = aggr_read_u64_list_n(s1, n - 1);
          ((&(Lists::Node::Cons(w, rest))), s2) } ,
      }
    }

  fn aggr_read_32(stream: Bytes::Stream) -> ([UInt8::U8; 32], Bytes::Stream) {
      let Lists::Node::Cons(b0, s) = (*(stream));
      let Lists::Node::Cons(b1, s) = (*(s));
      let Lists::Node::Cons(b2, s) = (*(s));
      let Lists::Node::Cons(b3, s) = (*(s));
      let Lists::Node::Cons(b4, s) = (*(s));
      let Lists::Node::Cons(b5, s) = (*(s));
      let Lists::Node::Cons(b6, s) = (*(s));
      let Lists::Node::Cons(b7, s) = (*(s));
      let Lists::Node::Cons(b8, s) = (*(s));
      let Lists::Node::Cons(b9, s) = (*(s));
      let Lists::Node::Cons(b10, s) = (*(s));
      let Lists::Node::Cons(b11, s) = (*(s));
      let Lists::Node::Cons(b12, s) = (*(s));
      let Lists::Node::Cons(b13, s) = (*(s));
      let Lists::Node::Cons(b14, s) = (*(s));
      let Lists::Node::Cons(b15, s) = (*(s));
      let Lists::Node::Cons(b16, s) = (*(s));
      let Lists::Node::Cons(b17, s) = (*(s));
      let Lists::Node::Cons(b18, s) = (*(s));
      let Lists::Node::Cons(b19, s) = (*(s));
      let Lists::Node::Cons(b20, s) = (*(s));
      let Lists::Node::Cons(b21, s) = (*(s));
      let Lists::Node::Cons(b22, s) = (*(s));
      let Lists::Node::Cons(b23, s) = (*(s));
      let Lists::Node::Cons(b24, s) = (*(s));
      let Lists::Node::Cons(b25, s) = (*(s));
      let Lists::Node::Cons(b26, s) = (*(s));
      let Lists::Node::Cons(b27, s) = (*(s));
      let Lists::Node::Cons(b28, s) = (*(s));
      let Lists::Node::Cons(b29, s) = (*(s));
      let Lists::Node::Cons(b30, s) = (*(s));
      let Lists::Node::Cons(b31, s) = (*(s));
      ([b0, b1, b2, b3, b4, b5, b6, b7,
        b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23,
        b24, b25, b26, b27, b28, b29, b30, b31], s)
    }

  fn aggr_read_address(stream: Bytes::Stream) -> (B2M16::Address64Ref, Bytes::Stream) {
      let (lo, s1) = aggr_read_32(stream);
      let (hi, s2) = aggr_read_32(s1);
      ((&([lo[0], lo[1], lo[2], lo[3], lo[4], lo[5], lo[6], lo[7],
           lo[8], lo[9], lo[10], lo[11], lo[12], lo[13], lo[14], lo[15],
           lo[16], lo[17], lo[18], lo[19], lo[20], lo[21], lo[22], lo[23],
           lo[24], lo[25], lo[26], lo[27], lo[28], lo[29], lo[30], lo[31],
           hi[0], hi[1], hi[2], hi[3], hi[4], hi[5], hi[6], hi[7],
           hi[8], hi[9], hi[10], hi[11], hi[12], hi[13], hi[14], hi[15],
           hi[16], hi[17], hi[18], hi[19], hi[20], hi[21], hi[22], hi[23],
           hi[24], hi[25], hi[26], hi[27], hi[28], hi[29], hi[30], hi[31]])), s2)
    }

  fn aggr_put_32(a: [UInt8::U8; 32], rest: Bytes::Stream) -> Bytes::Stream {
      let s31 = (&(Lists::Node::Cons(a[31], rest)));
      let s30 = (&(Lists::Node::Cons(a[30], s31)));
      let s29 = (&(Lists::Node::Cons(a[29], s30)));
      let s28 = (&(Lists::Node::Cons(a[28], s29)));
      let s27 = (&(Lists::Node::Cons(a[27], s28)));
      let s26 = (&(Lists::Node::Cons(a[26], s27)));
      let s25 = (&(Lists::Node::Cons(a[25], s26)));
      let s24 = (&(Lists::Node::Cons(a[24], s25)));
      let s23 = (&(Lists::Node::Cons(a[23], s24)));
      let s22 = (&(Lists::Node::Cons(a[22], s23)));
      let s21 = (&(Lists::Node::Cons(a[21], s22)));
      let s20 = (&(Lists::Node::Cons(a[20], s21)));
      let s19 = (&(Lists::Node::Cons(a[19], s20)));
      let s18 = (&(Lists::Node::Cons(a[18], s19)));
      let s17 = (&(Lists::Node::Cons(a[17], s18)));
      let s16 = (&(Lists::Node::Cons(a[16], s17)));
      let s15 = (&(Lists::Node::Cons(a[15], s16)));
      let s14 = (&(Lists::Node::Cons(a[14], s15)));
      let s13 = (&(Lists::Node::Cons(a[13], s14)));
      let s12 = (&(Lists::Node::Cons(a[12], s13)));
      let s11 = (&(Lists::Node::Cons(a[11], s12)));
      let s10 = (&(Lists::Node::Cons(a[10], s11)));
      let s9 = (&(Lists::Node::Cons(a[9], s10)));
      let s8 = (&(Lists::Node::Cons(a[8], s9)));
      let s7 = (&(Lists::Node::Cons(a[7], s8)));
      let s6 = (&(Lists::Node::Cons(a[6], s7)));
      let s5 = (&(Lists::Node::Cons(a[5], s6)));
      let s4 = (&(Lists::Node::Cons(a[4], s5)));
      let s3 = (&(Lists::Node::Cons(a[3], s4)));
      let s2 = (&(Lists::Node::Cons(a[2], s3)));
      let s1 = (&(Lists::Node::Cons(a[1], s2)));
      (&(Lists::Node::Cons(a[0], s1)))
    }

  fn aggr_put_address(addr: B2M16::Address64Ref, rest: Bytes::Stream) -> Bytes::Stream {
      let a = (*(addr));
      let hi = [a[32], a[33], a[34], a[35], a[36], a[37], a[38], a[39],
                a[40], a[41], a[42], a[43], a[44], a[45], a[46], a[47],
                a[48], a[49], a[50], a[51], a[52], a[53], a[54], a[55],
                a[56], a[57], a[58], a[59], a[60], a[61], a[62], a[63]];
      let lo = [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
                a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15],
                a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23],
                a[24], a[25], a[26], a[27], a[28], a[29], a[30], a[31]];
      aggr_put_32(lo, aggr_put_32(hi, rest))
    }

  inline fn aggr_pack_le4(b0: UInt8::U8, b1: UInt8::U8, b2: UInt8::U8, b3: UInt8::U8) -> Field {
      UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
        + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3)
    }

  -- Pack the full hash in little-endian u32 limbs, matching the v7 public input and IO channel 4.
  fn aggr_pack_digest(d: Blake2b512::Digest64) -> [Field; 16] {
    [
      Blake2b512::lo32(d[0]), Blake2b512::hi32(d[0]),
      Blake2b512::lo32(d[1]), Blake2b512::hi32(d[1]),
      Blake2b512::lo32(d[2]), Blake2b512::hi32(d[2]),
      Blake2b512::lo32(d[3]), Blake2b512::hi32(d[3]),
      Blake2b512::lo32(d[4]), Blake2b512::hi32(d[4]),
      Blake2b512::lo32(d[5]), Blake2b512::hi32(d[5]),
      Blake2b512::lo32(d[6]), Blake2b512::hi32(d[6]),
      Blake2b512::lo32(d[7]), Blake2b512::hi32(d[7])
    ]
  }

  fn aggr_pack_address(addr: B2M16::Address64Ref) -> [Field; 16] {
      let a = (*(addr));
      [aggr_pack_le4(a[0], a[1], a[2], a[3]),
       aggr_pack_le4(a[4], a[5], a[6], a[7]),
       aggr_pack_le4(a[8], a[9], a[10], a[11]),
       aggr_pack_le4(a[12], a[13], a[14], a[15]),
       aggr_pack_le4(a[16], a[17], a[18], a[19]),
       aggr_pack_le4(a[20], a[21], a[22], a[23]),
       aggr_pack_le4(a[24], a[25], a[26], a[27]),
       aggr_pack_le4(a[28], a[29], a[30], a[31]),
       aggr_pack_le4(a[32], a[33], a[34], a[35]),
       aggr_pack_le4(a[36], a[37], a[38], a[39]),
       aggr_pack_le4(a[40], a[41], a[42], a[43]),
       aggr_pack_le4(a[44], a[45], a[46], a[47]),
       aggr_pack_le4(a[48], a[49], a[50], a[51]),
       aggr_pack_le4(a[52], a[53], a[54], a[55]),
       aggr_pack_le4(a[56], a[57], a[58], a[59]),
       aggr_pack_le4(a[60], a[61], a[62], a[63])]
    }

  fn aggr_node_hash(left: B2M16::Address64Ref, right: B2M16::Address64Ref) -> B2M16::Address64Ref {
      let tail = aggr_put_address(left,
        aggr_put_address(right, (&(Lists::Node::Nil))));
      ChallengerV7::b2m16_bytes_to_addr_v7((&(Lists::Node::Cons(UInt8::BYTE_1, tail))))
    }

  fn aggr_leaf_hash(addr: B2M16::Address64Ref) -> B2M16::Address64Ref {
      let tail = aggr_put_address(addr, (&(Lists::Node::Nil)));
      ChallengerV7::b2m16_bytes_to_addr_v7((&(Lists::Node::Cons(UInt8::BYTE_0, tail))))
    }

  inline fn aggr_pack_be4(a: UInt8::U8, b: UInt8::U8, c: UInt8::U8, d: UInt8::U8) -> Field {
      ((UInt8::to_field(a) * 256 + UInt8::to_field(b)) * 256 + UInt8::to_field(c)) * 256
        + UInt8::to_field(d)
    }

  fn aggr_order_8w(aw: [Field; 8], bw: [Field; 8]) -> Field {
      match aw[0] - bw[0] {
        0 => {
          match aw[1] - bw[1] {
            0 => {
              match aw[2] - bw[2] {
                0 => {
                  match aw[3] - bw[3] {
                    0 => {
                      match aw[4] - bw[4] {
                        0 => {
                          match aw[5] - bw[5] {
                            0 => {
                              match aw[6] - bw[6] {
                                0 => {
                                  match aw[7] - bw[7] {
                                    0 => { 1 },
                                    _ => { match UInt32::less_than_fields(aw[7], bw[7]) { 1 => { 0 }, _ => { 2 }, } },
                                  } },
                                _ => { match UInt32::less_than_fields(aw[6], bw[6]) { 1 => { 0 }, _ => { 2 }, } },
                              } },
                            _ => { match UInt32::less_than_fields(aw[5], bw[5]) { 1 => { 0 }, _ => { 2 }, } },
                          } },
                        _ => { match UInt32::less_than_fields(aw[4], bw[4]) { 1 => { 0 }, _ => { 2 }, } },
                      } },
                    _ => { match UInt32::less_than_fields(aw[3], bw[3]) { 1 => { 0 }, _ => { 2 }, } },
                  } },
                _ => { match UInt32::less_than_fields(aw[2], bw[2]) { 1 => { 0 }, _ => { 2 }, } },
              } },
            _ => { match UInt32::less_than_fields(aw[1], bw[1]) { 1 => { 0 }, _ => { 2 }, } },
          } },
        _ => { match UInt32::less_than_fields(aw[0], bw[0]) { 1 => { 0 }, _ => { 2 }, } },
      }
    }

  fn aggr_address_order(a: B2M16::Address64Ref, b: B2M16::Address64Ref) -> Field {
      let av = (*(a));
      let bv = (*(b));
      let lo = aggr_order_8w(
        [aggr_pack_be4(av[0], av[1], av[2], av[3]),
         aggr_pack_be4(av[4], av[5], av[6], av[7]),
         aggr_pack_be4(av[8], av[9], av[10], av[11]),
         aggr_pack_be4(av[12], av[13], av[14], av[15]),
         aggr_pack_be4(av[16], av[17], av[18], av[19]),
         aggr_pack_be4(av[20], av[21], av[22], av[23]),
         aggr_pack_be4(av[24], av[25], av[26], av[27]),
         aggr_pack_be4(av[28], av[29], av[30], av[31])],
        [aggr_pack_be4(bv[0], bv[1], bv[2], bv[3]),
         aggr_pack_be4(bv[4], bv[5], bv[6], bv[7]),
         aggr_pack_be4(bv[8], bv[9], bv[10], bv[11]),
         aggr_pack_be4(bv[12], bv[13], bv[14], bv[15]),
         aggr_pack_be4(bv[16], bv[17], bv[18], bv[19]),
         aggr_pack_be4(bv[20], bv[21], bv[22], bv[23]),
         aggr_pack_be4(bv[24], bv[25], bv[26], bv[27]),
         aggr_pack_be4(bv[28], bv[29], bv[30], bv[31])]);
      match lo {
        1 => {
          aggr_order_8w(
            [aggr_pack_be4(av[32], av[33], av[34], av[35]),
             aggr_pack_be4(av[36], av[37], av[38], av[39]),
             aggr_pack_be4(av[40], av[41], av[42], av[43]),
             aggr_pack_be4(av[44], av[45], av[46], av[47]),
             aggr_pack_be4(av[48], av[49], av[50], av[51]),
             aggr_pack_be4(av[52], av[53], av[54], av[55]),
             aggr_pack_be4(av[56], av[57], av[58], av[59]),
             aggr_pack_be4(av[60], av[61], av[62], av[63])],
            [aggr_pack_be4(bv[32], bv[33], bv[34], bv[35]),
             aggr_pack_be4(bv[36], bv[37], bv[38], bv[39]),
             aggr_pack_be4(bv[40], bv[41], bv[42], bv[43]),
             aggr_pack_be4(bv[44], bv[45], bv[46], bv[47]),
             aggr_pack_be4(bv[48], bv[49], bv[50], bv[51]),
             aggr_pack_be4(bv[52], bv[53], bv[54], bv[55]),
             aggr_pack_be4(bv[56], bv[57], bv[58], bv[59]),
             aggr_pack_be4(bv[60], bv[61], bv[62], bv[63])]) },
        _ => { lo },
      }
    }

  fn aggr_assert_strict_sorted(leaves: Lists::List<B2M16::Address64Ref>) -> () {
      match (*(leaves)) {
        Lists::Node::Nil => {  () } ,
        Lists::Node::Cons(a, rest) => {
          match (*(rest)) {
            Lists::Node::Nil => {  () } ,
            Lists::Node::Cons(b, _) => {
              assert_eq!(aggr_address_order(a, b), 0,
                "aggr v7: tree leaves are not strictly sorted");
              aggr_assert_strict_sorted(rest) } ,
          } } ,
      }
    }

  fn aggr_parse_tree_body(stream: Bytes::Stream) -> (Lists::List<B2M16::Address64Ref>, Bytes::Stream) {
      let (tag, rest) = aggr_read_byte(stream);
      match UInt8::to_field(tag) {
        0 => {
          let (addr, stop) = aggr_read_address(rest);
          ((&(Lists::Node::Cons(addr, (&(Lists::Node::Nil))))), stop) } ,
        1 => {  ((&(Lists::Node::Nil)), rest) } ,
        2 => {
          let (left, s2) = aggr_parse_tree_body(rest);
          let (right, stop) = aggr_parse_tree_body(s2);
          (Lists::concat(left, right), stop) } ,
      }
    }

  fn aggr_leaf_hashes(leaves: Lists::List<B2M16::Address64Ref>) -> Lists::List<B2M16::Address64Ref> {
      match (*(leaves)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(addr, rest) => {
          (&(Lists::Node::Cons(aggr_leaf_hash(addr), aggr_leaf_hashes(rest)))) } ,
      }
    }

  fn aggr_pair_hashes(nodes: Lists::List<B2M16::Address64Ref>) -> Lists::List<B2M16::Address64Ref> {
      match (*(nodes)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(left, rest) => {
          match (*(rest)) {
            Lists::Node::Nil => {
              let zero = (&([UInt8::BYTE_0; 64]));
              (&(Lists::Node::Cons(aggr_node_hash(left, zero), (&(Lists::Node::Nil))))) } ,
            Lists::Node::Cons(right, tail) => {
              (&(Lists::Node::Cons(aggr_node_hash(left, right), aggr_pair_hashes(tail)))) } ,
          } } ,
      }
    }

  fn aggr_reduce_hashes(nodes: Lists::List<B2M16::Address64Ref>) -> B2M16::Address64Ref {
      let Lists::Node::Cons(root, rest) = (*(nodes));
      match (*(rest)) {
        Lists::Node::Nil => {  root } ,
        _ => {  aggr_reduce_hashes(aggr_pair_hashes(nodes)) } ,
      }
    }

  fn aggr_canonical_root(leaves: Lists::List<B2M16::Address64Ref>) -> B2M16::Address64Ref {
      aggr_reduce_hashes(aggr_leaf_hashes(leaves))
    }

  fn aggr_load_canonical_tree(root: B2M16::Address64Ref) -> Lists::List<B2M16::Address64Ref> {
      let raw = (*(root));
      let (idx, len) = hint::<(Field, Field)>("stark.io.address", (5, B2M16::address64_to_fields(raw)));
      let bytes = StarkIO::read_byte_stream(5, idx, len);
      let (tag, body) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag), 226, "aggr v7: tree has the wrong Ixon tag");
      let (leaves, stop) = aggr_parse_tree_body(body);
      let Lists::Node::Nil = (*(stop));
      assert_eq!(Lists::is_empty(leaves), 0,
        "aggr v7: a present tree must contain at least one leaf");
      aggr_assert_strict_sorted(leaves);
      let expected = aggr_canonical_root(leaves);
      assert_eq!(B2M16::address64_eq(expected, root), 1,
        "aggr v7: tree leaves do not reproduce the canonical root");
      leaves
    }

  fn aggr_load_optional_tree(root: Options::Option<B2M16::Address64Ref>) -> Lists::List<B2M16::Address64Ref> {
      match root {
        Options::Option::None => {  (&(Lists::Node::Nil)) } ,
        Options::Option::Some(addr) => {  aggr_load_canonical_tree(addr) } ,
      }
    }

  fn aggr_assert_same_list(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>) -> () {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, Lists::Node::Nil) => {  () } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          assert_eq!(B2M16::address64_eq(a, b), 1, "aggr v7: set element mismatch");
          aggr_assert_same_list(ar, br) } ,
      }
    }

  fn aggr_assert_union(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>,
        output: Lists::List<B2M16::Address64Ref>) -> () {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, _) => {  aggr_assert_same_list(right, output) } ,
        (_, Lists::Node::Nil) => {  aggr_assert_same_list(left, output) } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          let Lists::Node::Cons(o, or) = (*(output));
          match aggr_address_order(a, b) {
            0 => {
              assert_eq!(B2M16::address64_eq(a, o), 1, "aggr v7: subject union mismatch");
              aggr_assert_union(ar, right, or) } ,
            1 => {
              assert_eq!(B2M16::address64_eq(a, o), 1, "aggr v7: subject union mismatch");
              aggr_assert_union(ar, br, or) } ,
            _ => {
              assert_eq!(B2M16::address64_eq(b, o), 1, "aggr v7: subject union mismatch");
              aggr_assert_union(left, br, or) } ,
          } } ,
      }
    }

  fn aggr_assert_disjoint_union(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>,
        output: Lists::List<B2M16::Address64Ref>) -> () {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, _) => {  aggr_assert_same_list(right, output) } ,
        (_, Lists::Node::Nil) => {  aggr_assert_same_list(left, output) } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          let Lists::Node::Cons(o, or) = (*(output));
          match aggr_address_order(a, b) {
            0 => {
              assert_eq!(B2M16::address64_eq(a, o), 1, "aggr v7: subject union mismatch");
              aggr_assert_disjoint_union(ar, right, or) } ,
            1 => {
              assert_eq!(0, 1, "aggr v7: child subject sets overlap");
              () } ,
            _ => {
              assert_eq!(B2M16::address64_eq(b, o), 1, "aggr v7: subject union mismatch");
              aggr_assert_disjoint_union(left, br, or) } ,
          } } ,
      }
    }

  fn aggr_assert_disjoint(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>) -> () {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, _) => {  () } ,
        (_, Lists::Node::Nil) => {  () } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          match aggr_address_order(a, b) {
            0 => {  aggr_assert_disjoint(ar, right) } ,
            1 => {
              assert_eq!(0, 1, "aggr v7: subject set overlaps assumption set");
              () } ,
            _ => {  aggr_assert_disjoint(left, br) } ,
          } } ,
      }
    }

  fn aggr_next_assumption(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>)
        -> AggrNextAssumption {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, Lists::Node::Nil) => {  AggrNextAssumption::Done } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Nil) => {
          AggrNextAssumption::More(a, 0, ar, right) } ,
        (Lists::Node::Nil, Lists::Node::Cons(b, br)) => {
          AggrNextAssumption::More(b, 2, left, br) } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          match aggr_address_order(a, b) {
            0 => {  AggrNextAssumption::More(a, 0, ar, right) } ,
            1 => {  AggrNextAssumption::More(a, 1, ar, br) } ,
            _ => {  AggrNextAssumption::More(b, 2, left, br) } ,
          } } ,
      }
    }

  fn aggr_seek_subject(target: B2M16::Address64Ref, subjects: Lists::List<B2M16::Address64Ref>)
        -> (Field, Lists::List<B2M16::Address64Ref>) {
      match (*(subjects)) {
        Lists::Node::Nil => {  (0, subjects) } ,
        Lists::Node::Cons(subject, rest) => {
          match aggr_address_order(subject, target) {
            0 => {  aggr_seek_subject(target, rest) } ,
            1 => {  (1, rest) } ,
            _ => {  (0, subjects) } ,
          } } ,
      }
    }

  fn aggr_assert_difference(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>,
        left_subjects: Lists::List<B2M16::Address64Ref>, output: Lists::List<B2M16::Address64Ref>) -> () {
      match aggr_next_assumption(left, right) {
        AggrNextAssumption::Done => {
          let Lists::Node::Nil = (*(output));
          () } ,
        AggrNextAssumption::More(candidate, source, left_rest, right_rest) => {
          match Fields::is_zero(source - 2) {
            1 => {
              let (discharged, subject_rest) = aggr_seek_subject(candidate, left_subjects);
              match discharged {
                1 => {  aggr_assert_difference(left_rest, right_rest, subject_rest, output) } ,
                _ => {
                  let Lists::Node::Cons(actual, output_rest) = (*(output));
                  assert_eq!(B2M16::address64_eq(candidate, actual), 1,
                    "aggr v7: outstanding assumption mismatch");
                  aggr_assert_difference(left_rest, right_rest, subject_rest, output_rest) } ,
              } } ,
            _ => {
              let Lists::Node::Cons(actual, output_rest) = (*(output));
              assert_eq!(B2M16::address64_eq(candidate, actual), 1,
                "aggr v7: outstanding assumption mismatch");
              aggr_assert_difference(left_rest, right_rest, left_subjects, output_rest) } ,
          } } ,
      }
    }

  fn aggr_fold_path(hash: B2M16::Address64Ref, remaining: Field, stream: Bytes::Stream)
        -> (B2M16::Address64Ref, Bytes::Stream) {
      match remaining {
        0 => {  (hash, stream) } ,
        _ => {
          let (side, s1) = aggr_read_byte(stream);
          assert_eq!(UInt8::less_than(side, UInt8::BYTE_2), 1,
            "aggr v7 structural: path side must be 0 or 1");
          let (sibling, s2) = aggr_read_address(s1);
          let parent = match UInt8::to_field(side) {
            0 => {  aggr_node_hash(sibling, hash) } ,
            _ => {  aggr_node_hash(hash, sibling) } ,
          };
          aggr_fold_path(parent, remaining - 1, s2) } ,
      }
    }

  fn aggr_discharge_choice(candidate: B2M16::Address64Ref, source: Field,
        left_root: B2M16::Address64Ref, right_root: B2M16::Address64Ref) -> Field {
      let (idx, len) = hint::<(Field, Field)>("stark.io.address", (6, B2M16::address64_to_fields((*(candidate)))));
      let bytes = StarkIO::read_byte_stream(6, idx, len);
      let (choice, rest) = aggr_read_byte(bytes);
      assert_eq!(UInt8::less_than(choice, UInt8::BYTE_2), 1,
        "aggr v7 structural: discharge choice must be 0 or 1");
      match UInt8::to_field(choice) {
        0 => {
          let Lists::Node::Nil = (*(rest));
          0 } ,
        _ => {
          let (count, path) = aggr_read_byte(rest);
          assert_eq!(UInt8::less_than(UInt8::BYTE_0, count), 1,
            "aggr v7 structural: Merkle path must have at least 1 step");
          assert_eq!(UInt8::less_than(count, UInt8::BYTE_65), 1,
            "aggr v7 structural: Merkle path exceeds 64 steps");
          let (child_actual, last_step) = aggr_fold_path(aggr_leaf_hash(candidate),
            UInt8::to_field(count) - 1, path);
          let (last_side, s1) = aggr_read_byte(last_step);
          let (last_sibling, stop) = aggr_read_address(s1);
          let Lists::Node::Nil = (*(stop));
          assert_eq!(source, 2,
            "aggr v7 structural: only right-only assumptions may be discharged by left child");
          assert_eq!(UInt8::to_field(last_side), 1,
            "aggr v7 structural: right assumption must be discharged by left child");
          assert_eq!(B2M16::address64_eq(last_sibling, right_root), 1,
            "aggr v7 structural: final step sibling is not right subject root");
          assert_eq!(B2M16::address64_eq(child_actual, left_root), 1,
            "aggr v7 structural: assumption path does not reach left subject root");
          1 } ,
      }
    }

  fn aggr_assert_structural_difference(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>,
        left_root: B2M16::Address64Ref, right_root: B2M16::Address64Ref, output: Lists::List<B2M16::Address64Ref>) -> () {
      match aggr_next_assumption(left, right) {
        AggrNextAssumption::Done => {
          let Lists::Node::Nil = (*(output));
          () } ,
        AggrNextAssumption::More(candidate, source, left_rest, right_rest) => {
          match aggr_discharge_choice(candidate, source, left_root, right_root) {
            1 => {  aggr_assert_structural_difference(left_rest, right_rest,
              left_root, right_root, output) } ,
            _ => {
              let Lists::Node::Cons(actual, output_rest) = (*(output));
              assert_eq!(B2M16::address64_eq(candidate, actual), 1,
                "aggr v7 structural: outstanding assumption mismatch");
              aggr_assert_structural_difference(left_rest, right_rest,
                left_root, right_root, output_rest) } ,
          } } ,
      }
    }

  fn aggr_get_opt_address(stream: Bytes::Stream) -> (Options::Option<B2M16::Address64Ref>, Bytes::Stream) {
      let (tag, rest) = aggr_read_byte(stream);
      match UInt8::to_field(tag) {
        0 => {  (Options::Option::None, rest) } ,
        1 => {
          let (addr, stop) = aggr_read_address(rest);
          (Options::Option::Some(addr), stop) } ,
      }
    }

  fn aggr_parse_check_env(bytes: Bytes::Stream)
        -> ((B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field), B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>) {
      let (tag, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag), 229, "aggr v7: claim is not CheckEnv");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7: unsupported object format");
      let (validator_byte, s) = aggr_read_byte(s);
      let validator = UInt8::to_field(validator_byte);
      assert_eq!((validator - 3) * (validator - 4) * (validator - 5), 0,
        "aggr v7: wrong validator identity");
      let (spec, s) = aggr_read_address(s);
      let (binding, s) = aggr_read_address(s);
      let (axioms, s) = aggr_get_opt_address(s);
      let (root, s2) = aggr_read_address(s);
      let (assumptions, stop) = aggr_get_opt_address(s2);
      let Lists::Node::Nil = (*(stop));
      ((spec, binding, axioms, validator), root, assumptions)
    }

  fn aggr_parse_binding(bytes: Bytes::Stream) -> (B2M16::Address64Ref, B2M16::Address64Ref) {
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7: claim is not Binding");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 2, "aggr v7: claim is not Binding");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7: unsupported object format");
      let (validator, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(validator), 3, "aggr v7: wrong validator identity");
      let (spec, s) = aggr_read_address(s);
      let (binding, stop) = aggr_read_address(s);
      let Lists::Node::Nil = (*(stop));
      (spec, binding)
    }

  fn aggr_parse_catalog(bytes: Bytes::Stream) -> B2M16::Address64Ref {
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7: claim is not Catalog");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 0, "aggr v7: claim is not Catalog");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7: unsupported object format");
      let (validator, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(validator), 3, "aggr v7: wrong validator identity");
      let (members, stop) = aggr_read_address(s);
      let Lists::Node::Nil = (*(stop));
      members
    }

  fn aggr_opt_address_eq(a: Options::Option<B2M16::Address64Ref>, b: Options::Option<B2M16::Address64Ref>) -> Field {
      match a {
        Options::Option::None => {
          match b {
            Options::Option::None => {  1 } ,
            Options::Option::Some(_) => {  0 } ,
          } } ,
        Options::Option::Some(x) => {
          match b {
            Options::Option::None => {  0 } ,
            Options::Option::Some(y) => {  B2M16::address64_eq(x, y) } ,
          } } ,
      }
    }

  fn aggr_assert_same_context_base(a: (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field),
        b: (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field)) -> () {
      let (spec_a, binding_a, _axioms_a, validator_a) = a;
      let (spec_b, binding_b, _axioms_b, validator_b) = b;
      assert_eq!(B2M16::address64_eq(spec_a, spec_b), 1,
        "aggr v7: claims differ in specification digest");
      assert_eq!(B2M16::address64_eq(binding_a, binding_b), 1,
        "aggr v7: claims differ in binding hash");
      assert_eq!(validator_a, validator_b,
        "aggr v7: claims differ in whether they assume their binding");
      ()
    }

  fn aggr_assert_axioms_merge(left: Options::Option<B2M16::Address64Ref>,
        right: Options::Option<B2M16::Address64Ref>,
        output: Options::Option<B2M16::Address64Ref>) -> () {
      match left {
        Options::Option::None => {
          assert_eq!(aggr_opt_address_eq(right, output), 1, "aggr v7: claims differ in axioms");
          () } ,
        Options::Option::Some(la) => {
          match right {
            Options::Option::None => {
              assert_eq!(aggr_opt_address_eq(left, output), 1, "aggr v7: claims differ in axioms");
              () } ,
            Options::Option::Some(ra) => {
              match B2M16::address64_eq(la, ra) {
                1 => {
                  assert_eq!(aggr_opt_address_eq(left, output), 1, "aggr v7: claims differ in axioms");
                  () } ,
                _ => {
                  let Options::Option::Some(oa) = output;
                  let left_leaves = aggr_load_canonical_tree(la);
                  let right_leaves = aggr_load_canonical_tree(ra);
                  let out_leaves = aggr_load_canonical_tree(oa);
                  aggr_assert_union(left_leaves, right_leaves, out_leaves) } ,
              } } ,
          } } ,
      }
    }

  fn aggr_assert_same_context(a: (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field),
        b: (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field)) -> () {
      let (spec_a, binding_a, axioms_a, validator_a) = a;
      let (spec_b, binding_b, axioms_b, validator_b) = b;
      assert_eq!(B2M16::address64_eq(spec_a, spec_b), 1,
        "aggr v7: claims differ in specification digest");
      assert_eq!(B2M16::address64_eq(binding_a, binding_b), 1,
        "aggr v7: claims differ in binding hash");
      assert_eq!(aggr_opt_address_eq(axioms_a, axioms_b), 1,
        "aggr v7: claims differ in axioms");
      assert_eq!(validator_a, validator_b,
        "aggr v7: claims differ in whether they assume their binding");
      ()
    }

  fn aggr_load_preimage(digest: [Field; 16]) -> Bytes::Stream {
      let (idx, len) = hint::<(Field, Field)>("stark.io.digest", digest);
      let bytes = StarkIO::read_byte_stream(4, idx, len);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(bytes)), digest,
        "aggr v7: claim preimage digest mismatch");
      bytes
    }

  fn aggr_load_preimage_addr(addr: B2M16::Address64Ref) -> Bytes::Stream {
      let (idx, len) = hint::<(Field, Field)>("stark.io.digest", aggr_pack_address(addr));
      let bytes = StarkIO::read_byte_stream(4, idx, len);
      assert_eq!(B2M16::address64_eq(ChallengerV7::b2m16_bytes_to_addr_v7(bytes), addr), 1,
        "aggr v7: address preimage digest mismatch");
      bytes
    }

  fn aggr_claim_field(claim: Lists::List<U64>, index: Field) -> Field {
      Goldilocks::gl_val(Lists::lookup(claim, index))
    }

  -- The wire decoder checks Goldilocks canonicality. Digest words have the stricter u32 ABI.
  fn aggr_claim_limb(claim: Lists::List<U64>, index: Field) -> Field {
      let x = Lists::lookup(claim, index);
      assert_eq!(UInt8::to_field(x[4]) + UInt8::to_field(x[5])
        + UInt8::to_field(x[6]) + UInt8::to_field(x[7]), 0,
        "aggr v7: digest limb must fit in 32 bits");
      aggr_pack_le4(x[0], x[1], x[2], x[3])
    }

  fn aggr_claim_digest(claim: Lists::List<U64>, start: Field) -> [Field; 16] {
      [aggr_claim_limb(claim, start),
       aggr_claim_limb(claim, start + 1),
       aggr_claim_limb(claim, start + 2),
       aggr_claim_limb(claim, start + 3),
       aggr_claim_limb(claim, start + 4),
       aggr_claim_limb(claim, start + 5),
       aggr_claim_limb(claim, start + 6),
       aggr_claim_limb(claim, start + 7),
       aggr_claim_limb(claim, start + 8),
       aggr_claim_limb(claim, start + 9),
       aggr_claim_limb(claim, start + 10),
       aggr_claim_limb(claim, start + 11),
       aggr_claim_limb(claim, start + 12),
       aggr_claim_limb(claim, start + 13),
       aggr_claim_limb(claim, start + 14),
       aggr_claim_limb(claim, start + 15)]
    }

  fn aggr_assert_digest(actual: [Field; 16], expected: [Field; 16]) -> () {
      assert_eq!(actual[0], expected[0]);
      assert_eq!(actual[1], expected[1]);
      assert_eq!(actual[2], expected[2]);
      assert_eq!(actual[3], expected[3]);
      assert_eq!(actual[4], expected[4]);
      assert_eq!(actual[5], expected[5]);
      assert_eq!(actual[6], expected[6]);
      assert_eq!(actual[7], expected[7]);
      assert_eq!(actual[8], expected[8]);
      assert_eq!(actual[9], expected[9]);
      assert_eq!(actual[10], expected[10]);
      assert_eq!(actual[11], expected[11]);
      assert_eq!(actual[12], expected[12]);
      assert_eq!(actual[13], expected[13]);
      assert_eq!(actual[14], expected[14]);
      assert_eq!(actual[15], expected[15]);
      ()
    }

  fn aggr_only_claim(claims: Lists::List<Lists::List<U64>>) -> Lists::List<U64> {
      let Lists::Node::Cons(claim, rest) = (*(claims));
      let Lists::Node::Nil = (*(rest));
      claim
    }

  fn aggr_load_sys_v7(kind: Field, ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref)
        -> SystemDeserializeV7::SysV7 {
      let (sidx, slen) = hint::<(Field, Field)>("stark.io.info", (1, kind));
      let sbytes = StarkIO::read_byte_stream(1, sidx, slen);
      let digest_addr = ChallengerV7::b2m16_bytes_to_addr_v7(sbytes);
      match kind {
        0 => {
          assert_eq!(B2M16::address64_eq(digest_addr, ixvm_vk_addr), 1,
            "aggr v7: IxVM VK B2M16 digest mismatch");
          () } ,
        _ => {
          assert_eq!(B2M16::address64_eq(digest_addr, self_vk_addr), 1,
            "aggr v7: self VK B2M16 digest mismatch");
          () } ,
      };
      let (sys, srest) = SystemDeserializeV7::read_system(sbytes);
      let Lists::Node::Nil = (*(srest));
      sys
    }

  fn aggr_verify_child_v7(sys: SystemDeserializeV7::SysV7, key: Field) -> Lists::List<Lists::List<U64>> {
      let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, key));
      let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, key));
      let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
      let (claims, crest) = BatchVerifierV7::read_claims(cbytes);
      let Lists::Node::Nil = (*(crest));
      assert_eq!(BatchVerifierV7::verify_batch_at_v7(sys, idx, len, claims), 1);
      claims
    }

  -- Both generic and fixed-key verifiers, including range roots, use the same exact ABI.
  inline fn aggr_checked_child_digest(kind: Field, claim: Lists::List<U64>,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16]) -> [Field; 16] {
      assert_eq!(aggr_claim_field(claim, 0), 1,
        "aggr v7: child has the wrong claim channel");
      match kind {
        0 => {
          assert_eq!(Lists::length(claim), 18,
            "aggr v7: IxVM child must expose an 18-word verify_claim claim");
          assert_eq!(aggr_claim_field(claim, 1), verify_idx,
            "aggr v7: IxVM child has the wrong entrypoint");
          aggr_claim_digest(claim, 2) } ,
        1 => {
          assert_eq!(Lists::length(claim), 34,
            "aggr v7: recursive child must expose a 34-word ix_aggr_v7 claim");
          assert_eq!(aggr_claim_field(claim, 1), aggr_idx,
            "aggr v7: recursive child has the wrong entrypoint");
          aggr_assert_digest(aggr_claim_digest(claim, 2), allowed_digest);
          aggr_claim_digest(claim, 18) } ,
      }
    }

  fn aggr_child_check_env_digest(kind: Field, key: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16]) -> [Field; 16] {
      let sys = aggr_load_sys_v7(kind, ixvm_vk_addr, self_vk_addr);
      let claim = aggr_only_claim(aggr_verify_child_v7(sys, key));
      aggr_checked_child_digest(kind, claim, verify_idx, aggr_idx, allowed_digest)
    }

  fn aggr_wrap(kind: Field, ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let child = aggr_child_check_env_digest(kind, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      aggr_assert_digest(child, out_claim_digest)
    }

  fn aggr_pair(left_kind: Field, right_kind: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let left_digest = aggr_child_check_env_digest(left_kind, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let right_digest = aggr_child_check_env_digest(right_kind, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (left_ctx, left_root, left_asm) =
        aggr_parse_check_env(aggr_load_preimage(left_digest));
      let (right_ctx, right_root, right_asm) =
        aggr_parse_check_env(aggr_load_preimage(right_digest));

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7: output claim digest mismatch");
      let (output_ctx, output_root, output_asm) = aggr_parse_check_env(output_bytes);
      aggr_assert_same_context_base(left_ctx, right_ctx);
      aggr_assert_same_context_base(left_ctx, output_ctx);
      let (_ls, _lb, left_axioms, _lv) = left_ctx;
      let (_rs, _rb, right_axioms, _rv) = right_ctx;
      let (_os, _ob, output_axioms, _ov) = output_ctx;
      aggr_assert_axioms_merge(left_axioms, right_axioms, output_axioms);

      let left_subjects = aggr_load_canonical_tree(left_root);
      let right_subjects = aggr_load_canonical_tree(right_root);
      let left_assumptions = aggr_load_optional_tree(left_asm);
      let right_assumptions = aggr_load_optional_tree(right_asm);
      let output_subjects = aggr_load_canonical_tree(output_root);
      let output_assumptions = aggr_load_optional_tree(output_asm);

      aggr_assert_disjoint(left_subjects, left_assumptions);
      aggr_assert_disjoint(right_subjects, right_assumptions);
      aggr_assert_disjoint_union(left_subjects, right_subjects, output_subjects);
      aggr_assert_difference(left_assumptions, right_assumptions,
        left_subjects, output_assumptions);
      ()
    }

  fn aggr_pair_structural(left_kind: Field, right_kind: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let left_digest = aggr_child_check_env_digest(left_kind, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let right_digest = aggr_child_check_env_digest(right_kind, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (left_ctx, left_root, left_asm) =
        aggr_parse_check_env(aggr_load_preimage(left_digest));
      let (right_ctx, right_root, right_asm) =
        aggr_parse_check_env(aggr_load_preimage(right_digest));

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 structural: output claim digest mismatch");
      let (output_ctx, output_root, output_asm) = aggr_parse_check_env(output_bytes);
      aggr_assert_same_context_base(left_ctx, right_ctx);
      aggr_assert_same_context_base(left_ctx, output_ctx);
      let (_ls, _lb, left_axioms, _lv) = left_ctx;
      let (_rs, _rb, right_axioms, _rv) = right_ctx;
      let (_os, _ob, output_axioms, _ov) = output_ctx;
      aggr_assert_axioms_merge(left_axioms, right_axioms, output_axioms);

      assert_eq!(B2M16::address64_eq(left_root, right_root), 0,
        "aggr v7 structural: child subject roots must be distinct");
      let expected_root = aggr_node_hash(left_root, right_root);
      assert_eq!(B2M16::address64_eq(output_root, expected_root), 1,
        "aggr v7 structural: output subject root is not nodeHash(left, right)");

      let left_assumptions = aggr_load_optional_tree(left_asm);
      let right_assumptions = aggr_load_optional_tree(right_asm);
      let output_assumptions = aggr_load_optional_tree(output_asm);
      aggr_assert_structural_difference(left_assumptions, right_assumptions,
        left_root, right_root, output_assumptions);
      ()
    }

  -- Shape 19 & 20 (`k = 4` quad-arity flat & structural aggregation) helpers.
  fn aggr_merge_disjoint(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>)
        -> Lists::List<B2M16::Address64Ref> {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, _) => { right } ,
        (_, Lists::Node::Nil) => { left } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          match aggr_address_order(a, b) {
            0 => { (&(Lists::Node::Cons(a, aggr_merge_disjoint(ar, right)))) } ,
            1 => {
              assert_eq!(0, 1, "aggr v7 quad: child subject sets overlap");
              left } ,
            _ => { (&(Lists::Node::Cons(b, aggr_merge_disjoint(left, br)))) } ,
          } } ,
      }
    }

  fn aggr_merge_union(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>)
        -> Lists::List<B2M16::Address64Ref> {
      match ((*(left)), (*(right))) {
        (Lists::Node::Nil, _) => { right } ,
        (_, Lists::Node::Nil) => { left } ,
        (Lists::Node::Cons(a, ar), Lists::Node::Cons(b, br)) => {
          match aggr_address_order(a, b) {
            0 => { (&(Lists::Node::Cons(a, aggr_merge_union(ar, right)))) } ,
            1 => { (&(Lists::Node::Cons(a, aggr_merge_union(ar, br)))) } ,
            _ => { (&(Lists::Node::Cons(b, aggr_merge_union(left, br)))) } ,
          } } ,
      }
    }

  fn aggr_difference_list(left: Lists::List<B2M16::Address64Ref>, right: Lists::List<B2M16::Address64Ref>,
        left_subjects: Lists::List<B2M16::Address64Ref>) -> Lists::List<B2M16::Address64Ref> {
      match aggr_next_assumption(left, right) {
        AggrNextAssumption::Done => { (&(Lists::Node::Nil)) } ,
        AggrNextAssumption::More(candidate, source, left_rest, right_rest) => {
          match Fields::is_zero(source - 2) {
            1 => {
              let (discharged, subject_rest) = aggr_seek_subject(candidate, left_subjects);
              match discharged {
                1 => { aggr_difference_list(left_rest, right_rest, subject_rest) } ,
                _ => { (&(Lists::Node::Cons(candidate,
                  aggr_difference_list(left_rest, right_rest, subject_rest)))) } ,
              } } ,
            _ => { (&(Lists::Node::Cons(candidate,
              aggr_difference_list(left_rest, right_rest, left_subjects)))) } ,
          } } ,
      }
    }

  fn aggr_assert_axioms_merge_4(
        ax0: Options::Option<B2M16::Address64Ref>,
        ax1: Options::Option<B2M16::Address64Ref>,
        ax2: Options::Option<B2M16::Address64Ref>,
        ax3: Options::Option<B2M16::Address64Ref>,
        out_ax: Options::Option<B2M16::Address64Ref>) -> () {
      let same = aggr_opt_address_eq(ax0, ax1)
        * aggr_opt_address_eq(ax0, ax2)
        * aggr_opt_address_eq(ax0, ax3);
      match same {
        1 => {
          assert_eq!(aggr_opt_address_eq(ax0, out_ax), 1,
            "aggr v7 quad: claims differ in axioms");
          () } ,
        _ => {
          let l0 = aggr_load_optional_tree(ax0);
          let l1 = aggr_load_optional_tree(ax1);
          let l2 = aggr_load_optional_tree(ax2);
          let l3 = aggr_load_optional_tree(ax3);
          let merged = aggr_merge_union(aggr_merge_union(l0, l1), aggr_merge_union(l2, l3));
          match (*(merged)) {
            Lists::Node::Nil => {
              assert_eq!(aggr_opt_address_eq(out_ax, Options::Option::None), 1,
                "aggr v7 quad: expected empty axioms");
              () } ,
            _ => {
              let Options::Option::Some(oa) = out_ax;
              let out_leaves = aggr_load_canonical_tree(oa);
              aggr_assert_same_list(merged, out_leaves) } ,
          } } ,
      }
    }

  -- Single-pass sorted merge of 4 child assumption lists yielding each unique candidate once
  -- together with `first_idx ∈ {0, 1, 2, 3}` (the smallest child index containing it).
  fn aggr_next_quad_assumption(
        l0: Lists::List<B2M16::Address64Ref>,
        l1: Lists::List<B2M16::Address64Ref>,
        l2: Lists::List<B2M16::Address64Ref>,
        l3: Lists::List<B2M16::Address64Ref>) -> AggrNextQuad {
      match (aggr_next_assumption(l0, l1), aggr_next_assumption(l2, l3)) {
        (AggrNextAssumption::Done, AggrNextAssumption::Done) => { AggrNextQuad::Done } ,
        (AggrNextAssumption::More(a, src01, l0r, l1r), AggrNextAssumption::Done) => {
          let f01 = match Fields::is_zero(src01 - 2) { 1 => { 1 } , _ => { 0 } , };
          AggrNextQuad::More(a, f01, l0r, l1r, l2, l3) } ,
        (AggrNextAssumption::Done, AggrNextAssumption::More(b, src23, l2r, l3r)) => {
          let f23 = match Fields::is_zero(src23 - 2) { 1 => { 3 } , _ => { 2 } , };
          AggrNextQuad::More(b, f23, l0, l1, l2r, l3r) } ,
        (AggrNextAssumption::More(a, src01, l0r, l1r), AggrNextAssumption::More(b, src23, l2r, l3r)) => {
          let f01 = match Fields::is_zero(src01 - 2) { 1 => { 1 } , _ => { 0 } , };
          let f23 = match Fields::is_zero(src23 - 2) { 1 => { 3 } , _ => { 2 } , };
          match aggr_address_order(a, b) {
            0 => { AggrNextQuad::More(a, f01, l0r, l1r, l2, l3) } ,
            1 => { AggrNextQuad::More(a, f01, l0r, l1r, l2r, l3r) } ,
            _ => { AggrNextQuad::More(b, f23, l0, l1, l2r, l3r) } ,
          } } ,
      }
    }

  -- Structural discharge choice on IO channel 6 keyed by `candidate`:
  -- `[0]` = keep; `[1, target_child, count, (side_i, sib_i)...]` = prove `candidate ∈ S_{target_child}`
  -- with `target_child < first_idx` and `0 <= count <= 64` (0 permitted for singleton subject root).
  fn aggr_quad_discharge_choice(candidate: B2M16::Address64Ref, first_idx: Field,
        r0: B2M16::Address64Ref, r1: B2M16::Address64Ref, r2: B2M16::Address64Ref) -> Field {
      let (idx, len) = hint::<(Field, Field)>("stark.io.address", (6, B2M16::address64_to_fields((*(candidate)))));
      let bytes = StarkIO::read_byte_stream(6, idx, len);
      let (choice, rest) = aggr_read_byte(bytes);
      assert_eq!(UInt8::less_than(choice, UInt8::BYTE_2), 1,
        "aggr v7 quad structural: discharge choice must be 0 or 1");
      match UInt8::to_field(choice) {
        0 => {
          let Lists::Node::Nil = (*(rest));
          0 } ,
        _ => {
          let (target_byte, rest1) = aggr_read_byte(rest);
          let target = UInt8::to_field(target_byte);
          assert_eq!(UInt32::less_than_fields(target, first_idx), 1,
            "aggr v7 quad structural: discharge target child must precede first assuming child");
          let target_root = match target {
            0 => { r0 } ,
            1 => { r1 } ,
            _ => {
              assert_eq!(target, 2, "aggr v7 quad structural: target child out of range");
              r2 } ,
          };
          let (count, path) = aggr_read_byte(rest1);
          assert_eq!(UInt8::less_than(count, UInt8::BYTE_65), 1,
            "aggr v7 quad structural: Merkle path exceeds 64 steps");
          let (actual_root, stop) = aggr_fold_path(aggr_leaf_hash(candidate),
            UInt8::to_field(count), path);
          let Lists::Node::Nil = (*(stop));
          assert_eq!(B2M16::address64_eq(actual_root, target_root), 1,
            "aggr v7 quad structural: assumption path does not reach target child root");
          1 } ,
      }
    }

  fn aggr_assert_quad_structural_difference(
        l0: Lists::List<B2M16::Address64Ref>,
        l1: Lists::List<B2M16::Address64Ref>,
        l2: Lists::List<B2M16::Address64Ref>,
        l3: Lists::List<B2M16::Address64Ref>,
        r0: B2M16::Address64Ref, r1: B2M16::Address64Ref, r2: B2M16::Address64Ref,
        output: Lists::List<B2M16::Address64Ref>) -> () {
      match aggr_next_quad_assumption(l0, l1, l2, l3) {
        AggrNextQuad::Done => {
          let Lists::Node::Nil = (*(output));
          () } ,
        AggrNextQuad::More(candidate, first_idx, l0r, l1r, l2r, l3r) => {
          match aggr_quad_discharge_choice(candidate, first_idx, r0, r1, r2) {
            1 => { aggr_assert_quad_structural_difference(l0r, l1r, l2r, l3r, r0, r1, r2, output) } ,
            _ => {
              let Lists::Node::Cons(actual, output_rest) = (*(output));
              assert_eq!(B2M16::address64_eq(candidate, actual), 1,
                "aggr v7 quad structural: outstanding assumption mismatch");
              aggr_assert_quad_structural_difference(l0r, l1r, l2r, l3r, r0, r1, r2, output_rest) } ,
          } } ,
      }
    }

  fn aggr_read_quad_kinds() -> (Field, Field, Field, Field) {
      let (kidx, klen) = hint::<(Field, Field)>("stark.io.info", (6, 1));
      assert_eq!(klen, 4, "aggr v7 quad: child-kind hint must be 4 bytes");
      let ks = StarkIO::read_byte_stream(6, kidx, klen);
      let (b0, ks1) = aggr_read_byte(ks);
      let (b1, ks2) = aggr_read_byte(ks1);
      let (b2, ks3) = aggr_read_byte(ks2);
      let (b3, kstop) = aggr_read_byte(ks3);
      let Lists::Node::Nil = (*(kstop));
      let k0 = UInt8::to_field(b0);
      let k1 = UInt8::to_field(b1);
      let k2 = UInt8::to_field(b2);
      let k3 = UInt8::to_field(b3);
      assert_eq!(k0 * (k0 - 1), 0, "aggr v7 quad: child 0 kind must be 0 or 1");
      assert_eq!(k1 * (k1 - 1), 0, "aggr v7 quad: child 1 kind must be 0 or 1");
      assert_eq!(k2 * (k2 - 1), 0, "aggr v7 quad: child 2 kind must be 0 or 1");
      assert_eq!(k3 * (k3 - 1), 0, "aggr v7 quad: child 3 kind must be 0 or 1");
      (k0, k1, k2, k3)
    }

  -- Shape 19: Flat 4-child aggregation (`((c0 + c1) + (c2 + c3))`, arbitrary leaf/aggr kind mix).
  -- Channel 6 key 1 carries `[k0, k1, k2, k3] ∈ {0, 1}^4`; output claim bytes on Channel 2 key 4.
  fn aggr_quad_v7(
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (k0, k1, k2, k3) = aggr_read_quad_kinds();
      let d0 = aggr_child_check_env_digest(k0, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d1 = aggr_child_check_env_digest(k1, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d2 = aggr_child_check_env_digest(k2, 2,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d3 = aggr_child_check_env_digest(k3, 3,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);

      let (ctx0, r0, asm0) = aggr_parse_check_env(aggr_load_preimage(d0));
      let (ctx1, r1, asm1) = aggr_parse_check_env(aggr_load_preimage(d1));
      let (ctx2, r2, asm2) = aggr_parse_check_env(aggr_load_preimage(d2));
      let (ctx3, r3, asm3) = aggr_parse_check_env(aggr_load_preimage(d3));

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 4));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 quad: output claim digest mismatch");
      let (out_ctx, out_root, out_asm) = aggr_parse_check_env(output_bytes);
      aggr_assert_same_context_base(ctx0, ctx1);
      aggr_assert_same_context_base(ctx0, ctx2);
      aggr_assert_same_context_base(ctx0, ctx3);
      aggr_assert_same_context_base(ctx0, out_ctx);
      let (_s0, _b0, ax0, _v0) = ctx0;
      let (_s1, _b1, ax1, _v1) = ctx1;
      let (_s2, _b2, ax2, _v2) = ctx2;
      let (_s3, _b3, ax3, _v3) = ctx3;
      let (_so, _bo, axo, _vo) = out_ctx;
      aggr_assert_axioms_merge_4(ax0, ax1, ax2, ax3, axo);

      let s0 = aggr_load_canonical_tree(r0);
      let s1 = aggr_load_canonical_tree(r1);
      let s2 = aggr_load_canonical_tree(r2);
      let s3 = aggr_load_canonical_tree(r3);
      let a0 = aggr_load_optional_tree(asm0);
      let a1 = aggr_load_optional_tree(asm1);
      let a2 = aggr_load_optional_tree(asm2);
      let a3 = aggr_load_optional_tree(asm3);
      let out_subjects = aggr_load_canonical_tree(out_root);
      let out_assumptions = aggr_load_optional_tree(out_asm);

      aggr_assert_disjoint(s0, a0);
      aggr_assert_disjoint(s1, a1);
      aggr_assert_disjoint(s2, a2);
      aggr_assert_disjoint(s3, a3);
      let s01 = aggr_merge_disjoint(s0, s1);
      let s23 = aggr_merge_disjoint(s2, s3);
      let a01 = aggr_difference_list(a0, a1, s0);
      let a23 = aggr_difference_list(a2, a3, s2);
      aggr_assert_disjoint(s01, a01);
      aggr_assert_disjoint(s23, a23);
      aggr_assert_disjoint_union(s01, s23, out_subjects);
      aggr_assert_difference(a01, a23, s01, out_assumptions);
      ()
    }

  -- Shape 20: Structural 4-child aggregation (`node_hash(node_hash(r0, r1), node_hash(r2, r3))`,
  -- arbitrary leaf/aggr kind mix), bit-exact with binary `((c0 + c1) + (c2 + c3))`.
  -- Channel 6 key 1 carries `[k0, k1, k2, k3] ∈ {0, 1}^4`; output claim bytes on Channel 2 key 4.
  fn aggr_quad_structural_v7(
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (k0, k1, k2, k3) = aggr_read_quad_kinds();
      let d0 = aggr_child_check_env_digest(k0, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d1 = aggr_child_check_env_digest(k1, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d2 = aggr_child_check_env_digest(k2, 2,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let d3 = aggr_child_check_env_digest(k3, 3,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);

      let (ctx0, r0, asm0) = aggr_parse_check_env(aggr_load_preimage(d0));
      let (ctx1, r1, asm1) = aggr_parse_check_env(aggr_load_preimage(d1));
      let (ctx2, r2, asm2) = aggr_parse_check_env(aggr_load_preimage(d2));
      let (ctx3, r3, asm3) = aggr_parse_check_env(aggr_load_preimage(d3));

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 4));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 quad structural: output claim digest mismatch");
      let (out_ctx, out_root, out_asm) = aggr_parse_check_env(output_bytes);
      aggr_assert_same_context_base(ctx0, ctx1);
      aggr_assert_same_context_base(ctx0, ctx2);
      aggr_assert_same_context_base(ctx0, ctx3);
      aggr_assert_same_context_base(ctx0, out_ctx);
      let (_s0, _b0, ax0, _v0) = ctx0;
      let (_s1, _b1, ax1, _v1) = ctx1;
      let (_s2, _b2, ax2, _v2) = ctx2;
      let (_s3, _b3, ax3, _v3) = ctx3;
      let (_so, _bo, axo, _vo) = out_ctx;
      aggr_assert_axioms_merge_4(ax0, ax1, ax2, ax3, axo);

      assert_eq!(B2M16::address64_eq(r0, r1), 0,
        "aggr v7 quad structural: child 0 and 1 subject roots must be distinct");
      assert_eq!(B2M16::address64_eq(r2, r3), 0,
        "aggr v7 quad structural: child 2 and 3 subject roots must be distinct");
      let r01 = aggr_node_hash(r0, r1);
      let r23 = aggr_node_hash(r2, r3);
      assert_eq!(B2M16::address64_eq(r01, r23), 0,
        "aggr v7 quad structural: left-pair and right-pair subject roots must be distinct");
      let expected_root = aggr_node_hash(r01, r23);
      assert_eq!(B2M16::address64_eq(out_root, expected_root), 1,
        "aggr v7 quad structural: output subject root mismatch");

      let a0 = aggr_load_optional_tree(asm0);
      let a1 = aggr_load_optional_tree(asm1);
      let a2 = aggr_load_optional_tree(asm2);
      let a3 = aggr_load_optional_tree(asm3);
      let out_assumptions = aggr_load_optional_tree(out_asm);
      aggr_assert_quad_structural_difference(a0, a1, a2, a3, r0, r1, r2, out_assumptions);
      ()
    }

  fn aggr_discharge_binding(kind: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let child_digest = aggr_child_check_env_digest(kind, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let binding_digest = aggr_child_check_env_digest(0, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (child_ctx, child_root, child_asm) =
        aggr_parse_check_env(aggr_load_preimage(child_digest));
      let (spec, binding, axioms, validator) = child_ctx;
      assert_eq!(validator, 4,
        "aggr v7 discharge: the claim does not assume its binding");
      let (bound_spec, bound_binding) =
        aggr_parse_binding(aggr_load_preimage(binding_digest));
      assert_eq!(B2M16::address64_eq(spec, bound_spec), 1,
        "aggr v7 discharge: the binding claim is for another specification digest");
      assert_eq!(B2M16::address64_eq(binding, bound_binding), 1,
        "aggr v7 discharge: the binding claim is for another binding");

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 discharge: output claim digest mismatch");
      let (output_ctx, output_root, output_asm) = aggr_parse_check_env(output_bytes);
      aggr_assert_same_context((spec, binding, axioms, 3), output_ctx);
      assert_eq!(B2M16::address64_eq(child_root, output_root), 1,
        "aggr v7 discharge: output subject root differs from the child's");
      assert_eq!(aggr_opt_address_eq(child_asm, output_asm), 1,
        "aggr v7 discharge: output assumptions differ from the child's");
      ()
    }

  fn aggr_is_class_role(i: Field) -> Field {
      match i {
        0 => {  1 } , 1 => {  1 } , 2 => {  1 } ,
        29 => {  1 } , 30 => {  1 } , 31 => {  1 } ,
        36 => {  1 } , 37 => {  1 } , 38 => {  1 } , 39 => {  1 } , 40 => {  1 } ,
        56 => {  1 } , 57 => {  1 } ,
        _ => {  0 } ,
      }
    }

  fn aggr_class_walk(stream: Bytes::Stream, i: Field, remaining: Field)
        -> (Lists::List<B2M16::Address64Ref>, Bytes::Stream) {
      match remaining {
        0 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (role, s) = aggr_read_byte(stream);
          assert_eq!(UInt8::to_field(role), i,
            "aggr v7 cross-binding: the binding does not bind every role in order");
          let (addr, s2) = aggr_read_address(s);
          let (rest, stop) = aggr_class_walk(s2, i + 1, remaining - 1);
          match aggr_is_class_role(i) {
            1 => {  ((&(Lists::Node::Cons(addr, rest))), stop) } ,
            _ => {  (rest, stop) } ,
          } } ,
      }
    }

  fn aggr_put_addresses(addrs: Lists::List<B2M16::Address64Ref>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(addrs)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(a, rest) => {  aggr_put_address(a, aggr_put_addresses(rest, tail)) } ,
      }
    }

  -- A binding section always ends with the evidence table, even when
  -- its count is zero. Match RoleTable.decEvidence and decEntries.
  fn aggr_skip_role_evidence(s: Bytes::Stream, n: Field) -> Bytes::Stream {
      match n {
        0 => { s },
        _ => {
          let (tag, tail) = aggr_read_byte(s);
          match UInt8::to_field(tag) {
            0 => { aggr_skip_role_evidence(tail, n - 1) },
            1 => {
              let (_proof, rest) = aggr_read_address(tail);
              aggr_skip_role_evidence(rest, n - 1)
            },
          }
        },
      }
    }

  fn aggr_read_role_entries(s: Bytes::Stream, n: Field, next: Field) -> Bytes::Stream {
      match n {
        0 => { s },
        _ => {
          let (rb, tail) = aggr_read_byte(s);
          let role = UInt8::to_field(rb);
          assert_eq!(UInt32::less_than_fields(role, 108), 1,
            "aggr v7 cross-binding: unknown evidence role");
          assert_eq!(UInt32::less_than_fields(role, next), 0,
            "aggr v7 cross-binding: evidence roles out of order");
          let (count, entries) = aggr_read_byte(tail);
          let rest = aggr_skip_role_evidence(entries, UInt8::to_field(count));
          aggr_read_role_entries(rest, n - 1, role + 1)
        },
      }
    }

  -- Only the thirteen class addresses enter the literal-class digest.
  -- The complete canonical section is already bound by the binding address.
  fn aggr_binding_class(binding: B2M16::Address64Ref) -> B2M16::Address64Ref {
      let bytes = aggr_load_preimage_addr(binding);
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7 cross-binding: not a role binding section");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 3, "aggr v7 cross-binding: not a role binding section");
      let (_version, s) = aggr_read_byte(s);
      let (count, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(count), 108,
        "aggr v7 cross-binding: the binding does not bind every role");
      let (addrs, tail) = aggr_class_walk(s, 0, 108);
      let (evidence_count, entries) = aggr_read_byte(tail);
      let stop = aggr_read_role_entries(entries, UInt8::to_field(evidence_count), 0);
      let Lists::Node::Nil = (*(stop));
      let body = aggr_put_addresses(addrs, (&(Lists::Node::Nil)));
      ChallengerV7::b2m16_bytes_to_addr_v7((&(Lists::Node::Cons(UInt8::BYTE_232, (&(Lists::Node::Cons(UInt8::BYTE_4, body)))))))
    }

  fn aggr_context_class(ctx: (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field)) -> B2M16::Address64Ref {
      let (_spec, binding, _axioms, validator) = ctx;
      assert_eq!((validator - 3) * (validator - 5), 0,
        "aggr v7 cross-binding: the claim assumes its binding");
      match validator {
        5 => {  binding } ,
        _ => {  aggr_binding_class(binding) } ,
      }
    }

  fn aggr_cross_binding(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let left_digest = aggr_child_check_env_digest(1, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let right_digest = aggr_child_check_env_digest(1, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (left_ctx, left_root, left_asm) =
        aggr_parse_check_env(aggr_load_preimage(left_digest));
      let (right_ctx, right_root, right_asm) =
        aggr_parse_check_env(aggr_load_preimage(right_digest));
      let left_class = aggr_context_class(left_ctx);
      let right_class = aggr_context_class(right_ctx);
      assert_eq!(B2M16::address64_eq(left_class, right_class), 1,
        "aggr v7 cross-binding: the bindings' literal classes differ");
      let (left_spec, _lb, left_axioms, _lv) = left_ctx;
      let (right_spec, _rb, right_axioms, _rv) = right_ctx;

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 cross-binding: output claim digest mismatch");
      let (output_ctx, output_root, output_asm) = aggr_parse_check_env(output_bytes);
      let (_os, _ob, output_axioms, _ov) = output_ctx;
      aggr_assert_same_context_base((left_spec, left_class, left_axioms, 5), output_ctx);
      aggr_assert_same_context_base((right_spec, right_class, right_axioms, 5), output_ctx);
      aggr_assert_axioms_merge(left_axioms, right_axioms, output_axioms);

      assert_eq!(B2M16::address64_eq(left_root, right_root), 0,
        "aggr v7 cross-binding: child subject roots must be distinct");
      let expected_root = aggr_node_hash(left_root, right_root);
      assert_eq!(B2M16::address64_eq(output_root, expected_root), 1,
        "aggr v7 cross-binding: output subject root is not nodeHash(left, right)");
      assert_eq!(aggr_opt_address_eq(left_asm, Options::Option::None), 1,
        "aggr v7 cross-binding: left child must have no typing assumptions");
      assert_eq!(aggr_opt_address_eq(right_asm, Options::Option::None), 1,
        "aggr v7 cross-binding: right child must have no typing assumptions");
      assert_eq!(aggr_opt_address_eq(output_asm, Options::Option::None), 1,
        "aggr v7 cross-binding: output claim must have no typing assumptions");
      ()
    }

  fn aggr_catalog_part(digest: [Field; 16]) -> Lists::List<B2M16::Address64Ref> {
      let bytes = aggr_load_preimage(digest);
      let (tag, _rest) = aggr_read_byte(bytes);
      match UInt8::to_field(tag) {
        229 => {
          let (ctx, _root, asm) = aggr_parse_check_env(bytes);
          let (_spec, _binding, _axioms, validator) = ctx;
          assert_eq!((validator - 3) * (validator - 5), 0,
            "aggr v7 catalog: a member claim assumes its binding");
          assert_eq!(aggr_opt_address_eq(asm, Options::Option::None), 1,
            "aggr v7 catalog: a member claim has assumptions");
          (&(Lists::Node::Cons(ChallengerV7::b2m16_bytes_to_addr_v7(bytes), (&(Lists::Node::Nil))))) } ,
        _ => {  aggr_load_canonical_tree(aggr_parse_catalog(bytes)) } ,
      }
    }

  fn aggr_catalog_join(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let left_digest = aggr_child_check_env_digest(1, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let right_digest = aggr_child_check_env_digest(1, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let left = aggr_catalog_part(left_digest);
      let right = aggr_catalog_part(right_digest);

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 catalog: output claim digest mismatch");
      let output = aggr_load_canonical_tree(aggr_parse_catalog(output_bytes));
      aggr_assert_union(left, right, output);
      ()
    }

  -- Shapes 10..12 (Protocol `v7` range proofs with `Ext5` 40-byte residuals & `B2M16` preamble digest).
  fn aggr_parse_range_v7(bytes: Bytes::Stream) -> (B2M16::Address64Ref, U64, U64, Ext5) {
      let (tag, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag), 82, "aggr v7 range: statement has the wrong tag");
      let (d, s2) = aggr_read_address(s);
      let (lo, s3) = ProofDeserializeV7::read_u64(s2);
      let (hi, s4) = ProofDeserializeV7::read_u64(s3);
      let (r0, s5) = ProofDeserializeV7::read_u64(s4);
      let (r1, s6) = ProofDeserializeV7::read_u64(s5);
      let (r2, s7) = ProofDeserializeV7::read_u64(s6);
      let (r3, s8) = ProofDeserializeV7::read_u64(s7);
      let (r4, stop) = ProofDeserializeV7::read_u64(s8);
      let Lists::Node::Nil = (*(stop));
      assert_eq!(Goldilocks::gl_lt_p(lo), 1, "aggr v7 range: non-canonical range start");
      assert_eq!(Goldilocks::gl_lt_p(hi), 1, "aggr v7 range: non-canonical range end");
      assert_eq!(Goldilocks::gl_lt_p(r0), 1);
      assert_eq!(Goldilocks::gl_lt_p(r1), 1);
      assert_eq!(Goldilocks::gl_lt_p(r2), 1);
      assert_eq!(Goldilocks::gl_lt_p(r3), 1);
      assert_eq!(Goldilocks::gl_lt_p(r4), 1);
      (d, lo, hi,
       [Goldilocks::gl_val(r0), Goldilocks::gl_val(r1), Goldilocks::gl_val(r2),
        Goldilocks::gl_val(r3), Goldilocks::gl_val(r4)])
    }

  fn aggr_read_digest64(s: Bytes::Stream) -> (Digest64P, Bytes::Stream) {
      let (w0, s0) = ProofDeserializeV7::read_u64(s);
      let (w1, s1) = ProofDeserializeV7::read_u64(s0);
      let (w2, s2) = ProofDeserializeV7::read_u64(s1);
      let (w3, s3) = ProofDeserializeV7::read_u64(s2);
      let (w4, s4) = ProofDeserializeV7::read_u64(s3);
      let (w5, s5) = ProofDeserializeV7::read_u64(s4);
      let (w6, s6) = ProofDeserializeV7::read_u64(s5);
      let (w7, s7) = ProofDeserializeV7::read_u64(s6);
      ((&([w0, w1, w2, w3, w4, w5, w6, w7])), s7)
    }

  fn aggr_read_cap64_n(s: Bytes::Stream, n: Field) -> (MerkleCap64, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (x, s1) = aggr_read_digest64(s);
          let (rest, s2) = aggr_read_cap64_n(s1, n - 1);
          ((&(Lists::Node::Cons(x, rest))), s2) } ,
      }
    }

  fn aggr_read_bits_n(s: Bytes::Stream, n: Field) -> (Lists::List<Field>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (b, s1) = aggr_read_byte(s);
          let (rest, s2) = aggr_read_bits_n(s1, n - 1);
          ((&(Lists::Node::Cons(UInt8::to_field(b), rest))), s2) } ,
      }
    }

  fn aggr_read_bytes_n(s: Bytes::Stream, n: Field) -> (Lists::List<UInt8::U8>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (b, s1) = aggr_read_byte(s);
          let (rest, s2) = aggr_read_bytes_n(s1, n - 1);
          ((&(Lists::Node::Cons(b, rest))), s2) } ,
      }
    }

  fn aggr_read_header_v7(s: Bytes::Stream) -> (ProofDeserializeV7::ShardHeaderV7, Bytes::Stream) {
      let (na, s1) = ProofDeserializeV7::read_count(s);
      let (active, s2) = aggr_read_bits_n(s1, na);
      let (nc, s3) = ProofDeserializeV7::read_count(s2);
      assert_eq!(nc, 1, "aggr v7 range: shard header Merkle cap must have length 1");
      let (cap, s4) = aggr_read_cap64_n(s3, nc);
      let (nl, s5) = ProofDeserializeV7::read_count(s4);
      let (lds, s6) = aggr_read_bytes_n(s5, nl);
      let (claims, s7) = BatchVerifierV7::read_claims(s6);
      (ProofDeserializeV7::ShardHeaderV7::Mk(active, cap, lds, claims), s7)
    }

  fn aggr_read_headers_v7_n(s: Bytes::Stream, n: Field)
        -> (Lists::List<ProofDeserializeV7::ShardHeaderV7>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (h, s1) = aggr_read_header_v7(s);
          let (rest, s2) = aggr_read_headers_v7_n(s1, n - 1);
          ((&(Lists::Node::Cons(h, rest))), s2) } ,
      }
    }

  fn aggr_read_message_v7(s: Bytes::Stream) -> (ProofDeserializeV7::BatchMessageV7, Bytes::Stream) {
      let (args, s1) = BatchVerifierV7::read_one_claim(s);
      assert_eq!(ProofDeserializeV7::assert_u64_list_lt_p(args), 1);
      let (mult, s2) = ProofDeserializeV7::read_u64(s1);
      assert_eq!(Goldilocks::gl_lt_p(mult), 1);
      (ProofDeserializeV7::BatchMessageV7::Mk(args, mult), s2)
    }

  fn aggr_read_messages_v7_n(s: Bytes::Stream, n: Field)
        -> (Lists::List<ProofDeserializeV7::BatchMessageV7>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (m, s1) = aggr_read_message_v7(s);
          let (rest, s2) = aggr_read_messages_v7_n(s1, n - 1);
          ((&(Lists::Node::Cons(m, rest))), s2) } ,
      }
    }

  fn aggr_read_ext5(s: Bytes::Stream) -> (Ext5, Bytes::Stream) {
      let (a0, s0) = ProofDeserializeV7::read_u64(s);
      let (a1, s1) = ProofDeserializeV7::read_u64(s0);
      let (a2, s2) = ProofDeserializeV7::read_u64(s1);
      let (a3, s3) = ProofDeserializeV7::read_u64(s2);
      let (a4, s4) = ProofDeserializeV7::read_u64(s3);
      assert_eq!(Goldilocks::gl_lt_p(a0), 1);
      assert_eq!(Goldilocks::gl_lt_p(a1), 1);
      assert_eq!(Goldilocks::gl_lt_p(a2), 1);
      assert_eq!(Goldilocks::gl_lt_p(a3), 1);
      assert_eq!(Goldilocks::gl_lt_p(a4), 1);
      ([Goldilocks::gl_val(a0), Goldilocks::gl_val(a1), Goldilocks::gl_val(a2),
        Goldilocks::gl_val(a3), Goldilocks::gl_val(a4)], s4)
    }

  fn aggr_read_ext5s_n(s: Bytes::Stream, n: Field) -> (Lists::List<Ext5>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (x, s1) = aggr_read_ext5(s);
          let (rest, s2) = aggr_read_ext5s_n(s1, n - 1);
          ((&(Lists::Node::Cons(x, rest))), s2) } ,
      }
    }

  fn aggr_read_pin_rows_n(s: Bytes::Stream, n: Field) -> (Lists::List<Lists::List<Ext5>>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (m, s1) = ProofDeserializeV7::read_count(s);
          let (row, s2) = aggr_read_ext5s_n(s1, m);
          let (rest, s3) = aggr_read_pin_rows_n(s2, n - 1);
          ((&(Lists::Node::Cons(row, rest))), s3) } ,
      }
    }

  fn aggr_read_pins_n(s: Bytes::Stream, n: Field) -> (OpenedRound5, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), s) } ,
        _ => {
          let (m, s1) = ProofDeserializeV7::read_count(s);
          let (rows, s2) = aggr_read_pin_rows_n(s1, m);
          let (rest, s3) = aggr_read_pins_n(s2, n - 1);
          ((&(Lists::Node::Cons(rows, rest))), s3) } ,
      }
    }

  fn aggr_load_preamble_v7(key: Field, d: B2M16::Address64Ref)
        -> (Lists::List<ProofDeserializeV7::ShardHeaderV7>,
            Lists::List<ProofDeserializeV7::BatchMessageV7>, OpenedRound5) {
      let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, key));
      let bytes = StarkIO::read_byte_stream(0, idx, len);
      assert_eq!(B2M16::address64_eq(ChallengerV7::b2m16_bytes_to_addr_v7(bytes), d), 1,
        "aggr v7 range: preamble does not hash to the statement's batch digest");
      let (nh, s1) = ProofDeserializeV7::read_count(bytes);
      let (headers, s2) = aggr_read_headers_v7_n(s1, nh);
      let (nm, s3) = ProofDeserializeV7::read_count(s2);
      let (messages, s4) = aggr_read_messages_v7_n(s3, nm);
      let (np, s5) = ProofDeserializeV7::read_count(s4);
      let (pinned, stop) = aggr_read_pins_n(s5, np);
      let Lists::Node::Nil = (*(stop));
      (headers, messages, pinned)
    }

  fn aggr_verify_range_v7(sys: SystemDeserializeV7::SysV7,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        pinned: OpenedRound5, i: Field, shard: Field, n: Field, ch: ChallengerV7::V7Ch,
        lch: Ext5, fch: Ext5, z0: Ext5, acc: Ext5) -> (Ext5, Field) {
      match n {
        0 => {  (acc, i) } ,
        _ => {
          let Lists::Node::Cons(h, hrest) = (*(headers));
          let (pins, pinned_rest) = BatchVerifierV7::next_pins(pinned);
          let (p, j) = ProofDeserializeV7::read_proof(i);
          let r = BatchVerifierV7::verify_shard_v7(sys, h, shard, p, ch, lch, fch, z0, pins);
          aggr_verify_range_v7(sys, hrest, pinned_rest, j, shard + 1, n - 1, ch, lch, fch, z0,
            GoldilocksExt5::eg5_add(acc, r)) } ,
      }
    }

  fn aggr_output_range_v7(out_claim_digest: [Field; 16]) -> (B2M16::Address64Ref, U64, U64, Ext5) {
      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 range: output statement digest mismatch");
      aggr_parse_range_v7(output_bytes)
    }

  fn aggr_child_range_v7(key: Field, ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16])
        -> (B2M16::Address64Ref, U64, U64, Ext5) {
      let digest = aggr_child_check_env_digest(1, key,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      aggr_parse_range_v7(aggr_load_preimage(digest))
    }

  fn aggr_range_leaf(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        out_claim_digest: [Field; 16]) -> () {
      let sys = aggr_load_sys_v7(0, ixvm_vk_addr, self_vk_addr);
      let (d, lo_limb, hi_limb, r) = aggr_output_range_v7(out_claim_digest);
      let (headers, messages, pinned) = aggr_load_preamble_v7(0, d);
      let (z0, lch, fch, ch) = BatchVerifierV7::batch_challenges_v7(sys, headers, messages, pinned);
      assert_eq!(BatchVerifierV7::bytes8_le(lo_limb, hi_limb), 1,
        "aggr v7 range: the range ends before it starts");
      let lo = UInt64::to_field(lo_limb);
      let n = UInt64::to_field(hi_limb) - lo;
      let (pidx, plen) = hint::<(Field, Field)>("stark.io.info", (0, 1));
      let (count, j) = ProofDeserializeV7::read_count_at(pidx);
      assert_eq!(count, n, "aggr v7 range: proof count differs from the range");
      let range_pins = Lists::drop(pinned, lo);
      let (total, stop) = aggr_verify_range_v7(sys, Lists::drop(headers, lo), range_pins, j, lo,
        n, ch, lch, fch, z0, [0, 0, 0, 0, 0]);
      assert_eq!(stop, pidx + plen, "aggr v7 range: trailing bytes after the proofs");
      assert_eq!(GoldilocksExt5::eg5_eq(total, r), 1,
        "aggr v7 range: residual sum differs from the statement");
      ()
    }

  fn aggr_range_join(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (ld, llo, lhi, lr) = aggr_child_range_v7(0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (rd, rlo, rhi, rr) = aggr_child_range_v7(1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (d, lo, hi, r) = aggr_output_range_v7(out_claim_digest);
      assert_eq!(B2M16::address64_eq(ld, rd), 1,
        "aggr v7 range: children verify different batches");
      assert_eq!(B2M16::address64_eq(d, ld), 1,
        "aggr v7 range: output names a different batch than the children");
      assert_eq!(UInt64::to_field(lhi), UInt64::to_field(rlo),
        "aggr v7 range: children are not adjacent");
      assert_eq!(UInt64::to_field(lo), UInt64::to_field(llo),
        "aggr v7 range: output starts elsewhere than the left child");
      assert_eq!(UInt64::to_field(hi), UInt64::to_field(rhi),
        "aggr v7 range: output ends elsewhere than the right child");
      assert_eq!(GoldilocksExt5::eg5_eq(GoldilocksExt5::eg5_add(lr, rr), r), 1,
        "aggr v7 range: output residual is not the children's sum");
      ()
    }

  fn aggr_range_root(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (d, lo, hi, r) = aggr_child_range_v7(0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let sys = aggr_load_sys_v7(0, ixvm_vk_addr, self_vk_addr);
      let (headers, messages, pinned) = aggr_load_preamble_v7(1, d);
      let k = Lists::length(headers);
      assert_eq!(BatchVerifierV7::assert_shard_count_ok_v7(k), 1);
      assert_eq!(RomAdmissionV7::assert_system_rom_admission(sys, headers, messages), 1);
      assert_eq!(BatchVerifierV7::assert_row_budget_v7(sys, headers), 1);
      assert_eq!(UInt64::to_field(lo), 0,
        "aggr v7 range: root range does not start at shard 0");
      assert_eq!(UInt64::to_field(hi), k,
        "aggr v7 range: root range does not end at the last shard");
      let (_z0, lch, fch, _ch) = BatchVerifierV7::batch_challenges_v7(sys, headers, messages, pinned);
      let total = BatchVerifierV7::messages_acc_v7(r, messages, lch, fch);
      assert_eq!(BatchVerifierV7::ext5_is_zero(total), 1, "aggr v7 range: the batch does not balance");
      let claim = aggr_only_claim(BatchVerifierV7::batch_claims(headers));
      aggr_assert_digest(aggr_checked_child_digest(0, claim, verify_idx, aggr_idx, allowed_digest),
        out_claim_digest)
    }

  -- Shape 17: Dynamic Circuit Linking (`aggr_dynamic_link`, tag 0xE8 0x0D)
  fn aggr_parse_dynamic_link(bytes: Bytes::Stream)
        -> (B2M16::Address64Ref, U64, Lists::List<U64>, Lists::List<U64>, AggrOptBridge) {
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7 dynamic link: wrong tag byte 0");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 13, "aggr v7 dynamic link: wrong tag byte 1");
      let (vk_digest, s) = aggr_read_address(s);
      let (entry_idx, s) = aggr_read_u64(s);
      let (nin, s) = aggr_read_u32_le(s);
      let (pub_inputs, s) = aggr_read_u64_list_n(s, nin);
      let (nout, s) = aggr_read_u32_le(s);
      let (pub_outputs, s) = aggr_read_u64_list_n(s, nout);
      let (btag, s) = aggr_read_byte(s);
      match UInt8::to_field(btag) {
        0 => {
          let Lists::Node::Nil = (*(s));
          (vk_digest, entry_idx, pub_inputs, pub_outputs, AggrOptBridge::NoBridge) } ,
        1 => {
          let (spec, s1) = aggr_read_address(s);
          let (binding, s2) = aggr_read_address(s1);
          let (target_const, s3) = aggr_read_address(s2);
          let (codec, s4) = aggr_read_u64(s3);
          let (cert_const, stop) = aggr_read_address(s4);
          let Lists::Node::Nil = (*(stop));
          (vk_digest, entry_idx, pub_inputs, pub_outputs,
            AggrOptBridge::SomeBridge(spec, binding, target_const, codec, cert_const)) } ,
      }
    }

  fn aggr_parse_check(bytes: Bytes::Stream)
        -> ((B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field), B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>) {
      let (tag, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag), 228, "aggr v7: claim is not Check");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7: unsupported object format");
      let (validator_byte, s) = aggr_read_byte(s);
      let validator = UInt8::to_field(validator_byte);
      assert_eq!((validator - 3) * (validator - 4), 0,
        "aggr v7: wrong validator identity");
      let (spec, s) = aggr_read_address(s);
      let (binding, s) = aggr_read_address(s);
      let (axioms, s) = aggr_get_opt_address(s);
      let (const_addr, s2) = aggr_read_address(s);
      let (assumptions, stop) = aggr_get_opt_address(s2);
      let Lists::Node::Nil = (*(stop));
      ((spec, binding, axioms, validator), const_addr, assumptions)
    }

  -- Tightened fail-closed `assertCodecArityV10`: only `codec = 1` (8, 8) or `codec = 2` (8, 0).
  fn aggr_assert_codec_arity(codec: U64,
        pub_inputs: Lists::List<U64>, pub_outputs: Lists::List<U64>) -> () {
      let two = [UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                 UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let is_c1 = UInt64::eq(codec, UInt64::ONE);
      let is_c2 = UInt64::eq(codec, two);
      assert_eq!(is_c1 + is_c2, 1, "aggr v7 dynamic link: unsupported codec (only 1 or 2 permitted)");
      assert_eq!(Lists::length(pub_inputs), 8,
        "aggr v7 dynamic link: requires 8 pub_inputs words");
      let exp_out = is_c1 * 8;
      assert_eq!(Lists::length(pub_outputs), exp_out,
        "aggr v7 dynamic link: pub_outputs arity mismatch for codec");
      ()
    }

  -- Tightened `verifyBridgeCertMatchesV10`: strict `cert_claim_addr == cert_const` for BOTH 228 & 229.
  fn aggr_verify_bridge_cert(expected_spec: B2M16::Address64Ref, expected_binding: B2M16::Address64Ref,
        cert_const: B2M16::Address64Ref,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16]) -> () {
      let (kidx, klen) = hint::<(Field, Field)>("stark.io.info", (6, 1));
      assert_eq!(klen, 1, "aggr v7 dynamic link: bridge cert kind hint must be 1 byte");
      let kstream = StarkIO::read_byte_stream(6, kidx, klen);
      let (kbyte, kstop) = aggr_read_byte(kstream);
      let Lists::Node::Nil = (*(kstop));
      let cert_kind = UInt8::to_field(kbyte);
      assert_eq!(cert_kind * (cert_kind - 1), 0,
        "aggr v7 dynamic link: bridge cert kind must be 0 or 1");
      let cert_digest = aggr_child_check_env_digest(cert_kind, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let cert_bytes = aggr_load_preimage(cert_digest);
      let cert_claim_addr = ChallengerV7::b2m16_bytes_to_addr_v7(cert_bytes);
      let (tag, _rest) = aggr_read_byte(cert_bytes);
      match UInt8::to_field(tag) {
        228 => {
          let (ctx, _checked_const, asm) = aggr_parse_check(cert_bytes);
          let (spec, binding, axioms, validator) = ctx;
          assert_eq!(validator, 3,
            "aggr v7 dynamic link: bridge cert check claim must validate its binding");
          assert_eq!(B2M16::address64_eq(spec, expected_spec), 1,
            "aggr v7 dynamic link: bridge cert specification digest mismatch");
          assert_eq!(B2M16::address64_eq(binding, expected_binding), 1,
            "aggr v7 dynamic link: bridge cert role binding mismatch");
          assert_eq!(aggr_opt_address_eq(axioms, Options::Option::None), 1,
            "aggr v7 dynamic link: bridge cert must not depend on user axioms");
          assert_eq!(aggr_opt_address_eq(asm, Options::Option::None), 1,
            "aggr v7 dynamic link: bridge cert must be unconditional");
          assert_eq!(B2M16::address64_eq(cert_claim_addr, cert_const), 1,
            "aggr v7 dynamic link: bridge cert claim digest does not match certConst");
          () } ,
        229 => {
          let (ctx, _root, asm) = aggr_parse_check_env(cert_bytes);
          let (spec, binding, axioms, validator) = ctx;
          assert_eq!(validator, 3,
            "aggr v7 dynamic link: bridge cert checkEnv must validate its role binding");
          assert_eq!(B2M16::address64_eq(spec, expected_spec), 1,
            "aggr v7 dynamic link: bridge cert specification digest mismatch");
          assert_eq!(B2M16::address64_eq(binding, expected_binding), 1,
            "aggr v7 dynamic link: bridge cert role binding mismatch");
          assert_eq!(aggr_opt_address_eq(axioms, Options::Option::None), 1,
            "aggr v7 dynamic link: bridge cert must not depend on user axioms");
          assert_eq!(aggr_opt_address_eq(asm, Options::Option::None), 1,
            "aggr v7 dynamic link: bridge cert must be unconditional");
          assert_eq!(B2M16::address64_eq(cert_claim_addr, cert_const), 1,
            "aggr v7 dynamic link: bridge cert claim digest does not match certConst");
          () } ,
      }
    }

  fn aggr_dynamic_link(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (sidx, slen) = hint::<(Field, Field)>("stark.io.info", (1, 2));
      let sbytes = StarkIO::read_byte_stream(1, sidx, slen);
      let ext_vk_addr = ChallengerV7::b2m16_bytes_to_addr_v7(sbytes);
      -- `SystemDeserializeV7::read_system` already enforces the full Protocol `v7` CDHZ25
      -- security envelope (`ext_deg=5, Tensor, cap=0, lfp=8, mla∈{3,4}, cpow=0, qpow=28, q>=187/142 or q==136, pinning=1`).
      let (sys, srest) = SystemDeserializeV7::read_system(sbytes);
      let Lists::Node::Nil = (*(srest));

      let ext_claim = aggr_only_claim(aggr_verify_child_v7(sys, 0));

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 dynamic link: output statement digest mismatch");
      let (vk_digest, entry_idx, pub_inputs, pub_outputs, bridge) =
        aggr_parse_dynamic_link(output_bytes);
      assert_eq!(B2M16::address64_eq(vk_digest, ext_vk_addr), 1,
        "aggr v7 dynamic link: statement vkDigest does not match external VK");
      let expected_claim = (&(Lists::Node::Cons(UInt64::ONE,
        (&(Lists::Node::Cons(entry_idx, Lists::concat(pub_inputs, pub_outputs)))))));
      assert_eq!(BatchVerifierV7::assert_same_limbs(ext_claim, expected_claim), 1,
        "aggr v7 dynamic link: external claim words mismatch");

      match bridge {
        AggrOptBridge::NoBridge => { () } ,
        AggrOptBridge::SomeBridge(b_spec, b_binding, _target_const, codec, cert_const) => {
          aggr_assert_codec_arity(codec, pub_inputs, pub_outputs);
          aggr_verify_bridge_cert(b_spec, b_binding, cert_const, ixvm_vk_addr, self_vk_addr,
            verify_idx, aggr_idx, allowed_digest) } ,
      }
    }

  -- Shape 18: Tier-2 Eval-Assumption Discharge (`aggr_discharge_eval`)
  fn aggr_parse_eval_assumption(bytes: Bytes::Stream)
        -> (B2M16::Address64Ref, B2M16::Address64Ref, B2M16::Address64Ref, AggrOptCircuitRef) {
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7 discharge eval: leaf wrong tag byte 0");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 14, "aggr v7 discharge eval: leaf wrong tag byte 1");
      let (lhs, s) = aggr_read_address(s);
      let (rhs, s) = aggr_read_address(s);
      let (typ, s) = aggr_read_address(s);
      let (ctag, s) = aggr_read_byte(s);
      match UInt8::to_field(ctag) {
        0 => {
          let Lists::Node::Nil = (*(s));
          (lhs, rhs, typ, AggrOptCircuitRef::NoCircuitRef) } ,
        1 => {
          let (vk, s1) = aggr_read_address(s);
          let (entry, stop) = aggr_read_u64(s1);
          let Lists::Node::Nil = (*(stop));
          (lhs, rhs, typ, AggrOptCircuitRef::SomeCircuitRef(vk, entry)) } ,
      }
    }

  fn aggr_put_u64(u: U64, rest: Bytes::Stream) -> Bytes::Stream {
      let s7 = (&(Lists::Node::Cons(u[7], rest)));
      let s6 = (&(Lists::Node::Cons(u[6], s7)));
      let s5 = (&(Lists::Node::Cons(u[5], s6)));
      let s4 = (&(Lists::Node::Cons(u[4], s5)));
      let s3 = (&(Lists::Node::Cons(u[3], s4)));
      let s2 = (&(Lists::Node::Cons(u[2], s3)));
      let s1 = (&(Lists::Node::Cons(u[1], s2)));
      (&(Lists::Node::Cons(u[0], s1)))
    }

  fn aggr_linked_entry_addr(vk_digest: B2M16::Address64Ref, entry_idx: U64,
        codec: U64, target_const: B2M16::Address64Ref, cert_const: B2M16::Address64Ref,
        eval_type: B2M16::Address64Ref,
        spec: B2M16::Address64Ref, binding: B2M16::Address64Ref) -> B2M16::Address64Ref {
      let s7 = aggr_put_address(binding, (&(Lists::Node::Nil)));
      let s6 = aggr_put_address(spec, s7);
      let s5 = aggr_put_address(eval_type, s6);
      let s4 = aggr_put_address(cert_const, s5);
      let s3 = aggr_put_address(target_const, s4);
      let s2 = aggr_put_u64(codec, s3);
      let s1 = aggr_put_u64(entry_idx, s2);
      let s0 = aggr_put_address(vk_digest, s1);
      ChallengerV7::b2m16_bytes_to_addr_v7((&(Lists::Node::Cons(UInt8::BYTE_232,
        (&(Lists::Node::Cons(UInt8::BYTE_15, s0)))))))
    }

  fn aggr_assert_linked_merge(prev_linked: Options::Option<B2M16::Address64Ref>,
        added_entry: Options::Option<B2M16::Address64Ref>,
        out_linked: Options::Option<B2M16::Address64Ref>) -> () {
      match added_entry {
        Options::Option::None => {
          assert_eq!(aggr_opt_address_eq(prev_linked, out_linked), 1,
            "aggr v7 discharge eval: linked circuits mismatch");
          () } ,
        Options::Option::Some(entry_addr) => {
          let Options::Option::Some(out_root) = out_linked;
          let single_root = aggr_leaf_hash(entry_addr);
          match prev_linked {
            Options::Option::None => {
              assert_eq!(B2M16::address64_eq(single_root, out_root), 1,
                "aggr v7 discharge eval: singleton linked circuits root mismatch");
              () } ,
            Options::Option::Some(prev_root) => {
              match B2M16::address64_eq(prev_root, single_root) {
                1 => {
                  assert_eq!(B2M16::address64_eq(prev_root, out_root), 1,
                    "aggr v7 discharge eval: linked circuits root mismatch");
                  () } ,
                _ => {
                  let prev_leaves = aggr_load_canonical_tree(prev_root);
                  let added_leaves = (&(Lists::Node::Cons(entry_addr, (&(Lists::Node::Nil)))));
                  let out_leaves = aggr_load_canonical_tree(out_root);
                  aggr_assert_union(prev_leaves, added_leaves, out_leaves) } ,
              } } ,
          } } ,
      }
    }

  fn aggr_parse_eval_assumed(bytes: Bytes::Stream)
        -> (Field, (B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field),
            B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>,
            B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>) {
      let (tag_byte, s) = aggr_read_byte(bytes);
      let tag = UInt8::to_field(tag_byte);
      assert_eq!((tag - 228) * (tag - 229), 0,
        "aggr v7 discharge eval: child 0 is not Check or CheckEnv");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7 discharge eval: unsupported object format");
      let (val_byte, s) = aggr_read_byte(s);
      let validator = UInt8::to_field(val_byte);
      let (spec, s) = aggr_read_address(s);
      let (binding, s) = aggr_read_address(s);
      let (axioms, s) = aggr_get_opt_address(s);
      let (target, s) = aggr_read_address(s);
      let (assumptions, s) = aggr_get_opt_address(s);
      match validator {
        10 => {
          let (eval_asm, stop) = aggr_read_address(s);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::None) } ,
        11 => {
          let (eval_asm, stop) = aggr_read_address(s);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::None) } ,
        12 => {
          let (eval_opt, s1) = aggr_get_opt_address(s);
          let Options::Option::Some(eval_asm) = eval_opt;
          let (linked_root, stop) = aggr_read_address(s1);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::Some(linked_root)) } ,
        13 => {
          let (eval_opt, s1) = aggr_get_opt_address(s);
          let Options::Option::Some(eval_asm) = eval_opt;
          let (linked_root, stop) = aggr_read_address(s1);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::Some(linked_root)) } ,
        16 => {
          let (eval_asm, stop) = aggr_read_address(s);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::None) } ,
        17 => {
          let (eval_asm, stop) = aggr_read_address(s);
          let Lists::Node::Nil = (*(stop));
          (tag, (spec, binding, axioms, validator), target, assumptions,
            eval_asm, Options::Option::None) } ,
      }
    }

  fn aggr_parse_eval_discharge_out(bytes: Bytes::Stream, expected_tag: Field, c0_validator: Field)
        -> ((B2M16::Address64Ref, B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>, Field),
            B2M16::Address64Ref, Options::Option<B2M16::Address64Ref>,
            Options::Option<B2M16::Address64Ref>, Options::Option<B2M16::Address64Ref>) {
      let (tag_byte, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag_byte), expected_tag,
        "aggr v7 discharge eval: output claim tag differs from child 0");
      let (format, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(format), 4, "aggr v7 discharge eval: unsupported object format");
      let (val_byte, s) = aggr_read_byte(s);
      let out_validator = UInt8::to_field(val_byte);
      let (spec, s) = aggr_read_address(s);
      let (binding, s) = aggr_read_address(s);
      let (axioms, s) = aggr_get_opt_address(s);
      let (target, s) = aggr_read_address(s);
      let (assumptions, s) = aggr_get_opt_address(s);
      let ba = match c0_validator {
        10 => {  0 } , 11 => {  1 } , 12 => {  0 } , 13 => {  1 } , 16 => {  0 } , 17 => {  1 } ,
      };
      let linked_val = 12 + ba;
      let mode2_partial_val = 16 + ba;
      let mode2_final_val = 14 + ba;
      match Fields::is_zero(out_validator - linked_val) {
        1 => {
          assert_eq!(Fields::is_zero(c0_validator - mode2_partial_val), 0,
            "aggr v7 discharge eval: Mode 2 partial claim cannot transition to linked validator");
          let (eval_opt, s1) = aggr_get_opt_address(s);
          let (linked_root, stop) = aggr_read_address(s1);
          let Lists::Node::Nil = (*(stop));
          ((spec, binding, axioms, out_validator), target, assumptions,
            eval_opt, Options::Option::Some(linked_root)) } ,
        _ => {
          assert_eq!(Fields::is_zero(c0_validator - linked_val), 0,
            "aggr v7 discharge eval: linked claim cannot transition to unlinked validator");
          match Fields::is_zero(out_validator - mode2_partial_val) {
            1 => {
              let (eval_asm, stop) = aggr_read_address(s);
              let Lists::Node::Nil = (*(stop));
              ((spec, binding, axioms, out_validator), target, assumptions,
                Options::Option::Some(eval_asm), Options::Option::None) } ,
            _ => {
              assert_eq!(out_validator, mode2_final_val,
                "aggr v7 discharge eval: full Mode 2 discharge validator mismatch");
              let Lists::Node::Nil = (*(s));
              ((spec, binding, axioms, out_validator), target, assumptions,
                Options::Option::None, Options::Option::None) } ,
          } } ,
      }
    }

  fn aggr_extract_removed_leaf(before: Lists::List<B2M16::Address64Ref>,
        after: Lists::List<B2M16::Address64Ref>) -> B2M16::Address64Ref {
      let Lists::Node::Cons(a, ar) = (*(before));
      match (*(after)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(ar));
          a } ,
        Lists::Node::Cons(b, br) => {
          match B2M16::address64_eq(a, b) {
            1 => { aggr_extract_removed_leaf(ar, br) } ,
            _ => {
              aggr_assert_same_list(ar, after);
              a } ,
          } } ,
      }
    }

  -- DynamicLink codec 1 has a separate eight-limb address ABI for its inputs/outputs.
  -- This is independent of the full-width child claim and allowed-program hashes.
  fn aggr_assert_packed_addr_u64s(words: Lists::List<U64>, addr: B2M16::Address64Ref) -> () {
      let a = (*(addr));
      let Lists::Node::Cons(w0, r1) = (*(words));
      let Lists::Node::Cons(w1, r2) = (*(r1));
      let Lists::Node::Cons(w2, r3) = (*(r2));
      let Lists::Node::Cons(w3, r4) = (*(r3));
      let Lists::Node::Cons(w4, r5) = (*(r4));
      let Lists::Node::Cons(w5, r6) = (*(r5));
      let Lists::Node::Cons(w6, r7) = (*(r6));
      let Lists::Node::Cons(w7, r8) = (*(r7));
      let Lists::Node::Nil = (*(r8));
      assert_eq!(UInt64::eq(w0, [a[0], a[1], a[2], a[3], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w1, [a[4], a[5], a[6], a[7], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w2, [a[8], a[9], a[10], a[11], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w3, [a[12], a[13], a[14], a[15], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w4, [a[16], a[17], a[18], a[19], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w5, [a[20], a[21], a[22], a[23], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w6, [a[24], a[25], a[26], a[27], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      assert_eq!(UInt64::eq(w7, [a[28], a[29], a[30], a[31], UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), 1);
      ()
    }

  fn aggr_read_u16_le(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b0, s1) = aggr_read_byte(stream);
      let (b1, s2) = aggr_read_byte(s1);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1), s2)
    }

  fn aggr_read_u24_le(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b0, s1) = aggr_read_byte(stream);
      let (b1, s2) = aggr_read_byte(s1);
      let (b2, s3) = aggr_read_byte(s2);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1) + 65536 * UInt8::to_field(b2), s3)
    }

  fn aggr_read_tagn0(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b, s1) = aggr_read_byte(stream);
      let bits = MmcsV7::u8_bits(b);
      let bv = UInt8::to_field(b);
      match bits[7] {
        0 => { (bv, s1) } ,
        _ => {
          match bits[6] {
            0 => {
              let (b1, s2) = aggr_read_byte(s1);
              (128 + (bv - 128) * 256 + UInt8::to_field(b1), s2) } ,
            _ => {
              match bv - 192 {
                0 => {
                  let (v, s2) = aggr_read_u16_le(s1);
                  (16512 + v, s2) } ,
                1 => {
                  let (v, s2) = aggr_read_u24_le(s1);
                  (82048 + v, s2) } ,
                2 => {
                  let (v, s2) = aggr_read_u32_le(s1);
                  (16859264 + v, s2) } ,
                3 => {
                  let (u, s2) = aggr_read_u64(s1);
                  assert_eq!(UInt8::less_than(u[6], UInt8::BYTE_255), 1,
                    "aggr v7 tagn0: u64 payload exceeds no-wrap bound");
                  (4311826560 + UInt64::to_field(u), s2) } ,
              } } ,
          } } ,
      }
    }

  fn aggr_skip_tagn0_n(stream: Bytes::Stream, n: Field) -> Bytes::Stream {
      match n {
        0 => { stream } ,
        _ => {
          let (_v, s1) = aggr_read_tagn0(stream);
          aggr_skip_tagn0_n(s1, n - 1) } ,
      }
    }

  fn aggr_read_tagn4(stream: Bytes::Stream) -> (Field, Field, Bytes::Stream) {
      let (b, s1) = aggr_read_byte(stream);
      let bits = MmcsV7::u8_bits(b);
      let flag = bits[4] + 2 * bits[5] + 4 * bits[6] + 8 * bits[7];
      let payload = bits[0] + 2 * bits[1] + 4 * bits[2] + 8 * bits[3];
      match bits[3] {
        0 => { (flag, payload, s1) } ,
        _ => {
          match bits[2] {
            0 => {
              let (b1, s2) = aggr_read_byte(s1);
              (flag, 8 + (payload - 8) * 256 + UInt8::to_field(b1), s2) } ,
            _ => {
              match payload - 12 {
                0 => {
                  let (v, s2) = aggr_read_u16_le(s1);
                  (flag, 1032 + v, s2) } ,
                1 => {
                  let (v, s2) = aggr_read_u24_le(s1);
                  (flag, 66568 + v, s2) } ,
                2 => {
                  let (v, s2) = aggr_read_u32_le(s1);
                  (flag, 16843784 + v, s2) } ,
                3 => {
                  let (u, s2) = aggr_read_u64(s1);
                  assert_eq!(UInt8::less_than(u[6], UInt8::BYTE_255), 1,
                    "aggr v7 tagn4: u64 payload exceeds no-wrap bound");
                  (flag, 4311811080 + UInt64::to_field(u), s2) } ,
              } } ,
          } } ,
      }
    }

  fn aggr_skip_expr(stream: Bytes::Stream) -> Bytes::Stream {
      let (flag, val, s1) = aggr_read_tagn4(stream);
      match flag {
        0 => { s1 } , 1 => { s1 } ,
        2 => { aggr_skip_tagn0_n(s1, 1 + val) } ,
        3 => { aggr_skip_tagn0_n(s1, 1 + val) } ,
        4 => {
          let (_tref, s2) = aggr_read_tagn0(s1);
          aggr_skip_expr(s2) } ,
        5 => { s1 } , 6 => { s1 } ,
        7 => {
          assert_eq!(Fields::is_zero(val), 0, "aggr v7 discharge eval: empty app spine");
          aggr_skip_exprs_n(s1, 1 + val) } ,
        8 => {
          assert_eq!(Fields::is_zero(val), 0, "aggr v7 discharge eval: empty lam telescope");
          aggr_skip_exprs_n(s1, 1 + val) } ,
        9 => {
          assert_eq!(Fields::is_zero(val), 0, "aggr v7 discharge eval: empty all telescope");
          aggr_skip_exprs_n(s1, 1 + val) } ,
        10 => { aggr_skip_exprs_n(s1, 3) } ,
        11 => { s1 } ,
      }
    }

  fn aggr_skip_exprs_n(stream: Bytes::Stream, n: Field) -> Bytes::Stream {
      match n {
        0 => { stream } ,
        _ => {
          let s1 = aggr_skip_expr(stream);
          aggr_skip_exprs_n(s1, n - 1) } ,
      }
    }

  -- Tightened: walks ALL remaining entries verifying zero trailing bytes, returning `Option<Address64Ref>`.
  fn aggr_walk_role_eq(stream: Bytes::Stream, remaining: Field, target_role: Field,
        found: Options::Option<B2M16::Address64Ref>) -> B2M16::Address64Ref {
      match remaining {
        0 => {
          let Lists::Node::Nil = (*(stream));
          let Options::Option::Some(addr) = found;
          addr } ,
        _ => {
          let (role, s1) = aggr_read_byte(stream);
          let (addr, s2) = aggr_read_address(s1);
          let next_found = match Fields::is_zero(UInt8::to_field(role) - target_role) {
            1 => { Options::Option::Some(addr) } ,
            _ => { found } ,
          };
          aggr_walk_role_eq(s2, remaining - 1, target_role, next_found) } ,
      }
    }

  -- Tightened `bindingEqAddrV10`: requires `9 <= count <= 128` and exact end (`Nil`).
  fn aggr_binding_eq_addr(binding: B2M16::Address64Ref) -> B2M16::Address64Ref {
      let bytes = aggr_load_preimage_addr(binding);
      let (tag0, s) = aggr_read_byte(bytes);
      assert_eq!(UInt8::to_field(tag0), 232, "aggr v7 discharge eval: not a role binding section");
      let (tag1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(tag1), 3, "aggr v7 discharge eval: not a role binding section");
      let (_version, s) = aggr_read_byte(s);
      let (count, s) = aggr_read_byte(s);
      let c = UInt8::to_field(count);
      let _ = PcsFriExt5::assert_u32_le(9, c);
      let _ = PcsFriExt5::assert_u32_le(c, 128);
      aggr_walk_role_eq(s, c, 8, Options::Option::None)
    }

  -- Tightened `verifyEqCheckRecordFlagsV10`: enforces `flags < 16`, `safety = 1`, `kind ∈ {0, 2}`.
  fn aggr_verify_eq_check_record(const_addr: B2M16::Address64Ref, binding: B2M16::Address64Ref,
        leaf_lhs: B2M16::Address64Ref, leaf_rhs: B2M16::Address64Ref, leaf_typ: B2M16::Address64Ref) -> () {
      let eq_addr = aggr_binding_eq_addr(binding);
      let rec_bytes = aggr_load_preimage_addr(const_addr);
      let (ctag, s) = aggr_read_byte(rec_bytes);
      assert_eq!(UInt8::to_field(ctag), 208,
        "aggr v7 discharge eval: check witness must be a Definition/Theorem constant");
      let (flags, s) = aggr_read_byte(s);
      let f = UInt8::to_field(flags);
      let f1 = Fields::is_zero(f - 1);
      let f9 = Fields::is_zero(f - 9);
      assert_eq!(f1 + f9, 1,
        "aggr v7 discharge eval: flags must be 1 (safe defn) or 9 (safe thm) with high bits zero");
      let (lvls, s) = aggr_read_tagn0(s);
      assert_eq!(lvls, 0, "aggr v7 discharge eval: check witness must be closed");
      let (t0, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t0), 115);
      let (t1, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t1), 33);
      let (t2, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t2), 0);
      let (_u_idx, s) = aggr_read_tagn0(s);
      let (t3, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t3), 32);
      let (t4, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t4), 1);
      let (t5, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t5), 32);
      let (t6, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t6), 2);
      let (t7, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t7), 32);
      let (t8, s) = aggr_read_byte(s);
      assert_eq!(UInt8::to_field(t8), 3);
      let s = aggr_skip_expr(s);
      let (nshare, s) = aggr_read_tagn0(s);
      let s = aggr_skip_exprs_n(s, nshare);
      let (nrefs, s) = aggr_read_tagn0(s);
      assert_eq!(UInt32::less_than_fields(3, nrefs), 1);
      let (r0, s) = aggr_read_address(s);
      let (r1, s) = aggr_read_address(s);
      let (r2, s) = aggr_read_address(s);
      let (r3, _s) = aggr_read_address(s);
      assert_eq!(B2M16::address64_eq(r0, eq_addr), 1);
      assert_eq!(B2M16::address64_eq(r1, leaf_typ), 1);
      assert_eq!(B2M16::address64_eq(r2, leaf_lhs), 1);
      assert_eq!(B2M16::address64_eq(r3, leaf_rhs), 1);
      ()
    }

  fn aggr_discharge_eval(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (kidx, klen) = hint::<(Field, Field)>("stark.io.info", (6, 1));
      assert_eq!(klen, 2, "aggr v7 discharge eval: child-kind hint must be 2 bytes");
      let kstream = StarkIO::read_byte_stream(6, kidx, klen);
      let (k0b, ks1) = aggr_read_byte(kstream);
      let (k1b, kstop) = aggr_read_byte(ks1);
      let Lists::Node::Nil = (*(kstop));
      let kind0 = UInt8::to_field(k0b);
      let kind1 = UInt8::to_field(k1b);
      assert_eq!(kind0 * (kind0 - 1), 0);
      assert_eq!(kind1 * (kind1 - 1), 0);

      let c0_digest = aggr_child_check_env_digest(kind0, 0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let c1_digest = aggr_child_check_env_digest(kind1, 1,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      let (c0_tag, c0_ctx, c0_target, c0_asm, c0_eval_root, c0_linked_opt) =
        aggr_parse_eval_assumed(aggr_load_preimage(c0_digest));
      let (c0_spec, c0_binding, c0_axioms, c0_validator) = c0_ctx;

      let (oidx, olen) = hint::<(Field, Field)>("stark.io.info", (2, 2));
      let output_bytes = StarkIO::read_byte_stream(2, oidx, olen);
      assert_eq!(aggr_pack_digest(ChallengerV7::b2m16_hash_v7(output_bytes)), out_claim_digest,
        "aggr v7 discharge eval: output claim digest mismatch");
      let (out_ctx, out_target, out_asm, out_eval_opt, out_linked_opt) =
        aggr_parse_eval_discharge_out(output_bytes, c0_tag, c0_validator);
      let (out_spec, out_binding, out_axioms, _out_validator) = out_ctx;
      assert_eq!(B2M16::address64_eq(c0_spec, out_spec), 1);
      assert_eq!(B2M16::address64_eq(c0_binding, out_binding), 1);
      assert_eq!(B2M16::address64_eq(c0_target, out_target), 1);
      assert_eq!(aggr_opt_address_eq(c0_asm, out_asm), 1);

      let c0_eval_leaves = aggr_load_canonical_tree(c0_eval_root);
      let out_eval_leaves = aggr_load_optional_tree(out_eval_opt);
      let removed_leaf_addr = aggr_extract_removed_leaf(c0_eval_leaves, out_eval_leaves);
      let leaf_bytes = aggr_load_preimage_addr(removed_leaf_addr);
      let (leaf_lhs, leaf_rhs, leaf_typ, leaf_circuit) = aggr_parse_eval_assumption(leaf_bytes);

      let c1_bytes = aggr_load_preimage(c1_digest);
      let (c1_tag, _c1_rest) = aggr_read_byte(c1_bytes);
      match UInt8::to_field(c1_tag) {
        228 => {
          assert_eq!(aggr_opt_address_eq(c0_linked_opt, Options::Option::None), 1);
          assert_eq!(aggr_opt_address_eq(out_linked_opt, Options::Option::None), 1);
          let (c1_ctx, const_addr, c1_asm) = aggr_parse_check(c1_bytes);
          let (c1_spec, c1_binding, c1_axioms, c1_val) = c1_ctx;
          assert_eq!(c1_val, 3);
          assert_eq!(B2M16::address64_eq(c0_spec, c1_spec), 1);
          assert_eq!(B2M16::address64_eq(c0_binding, c1_binding), 1);
          assert_eq!(aggr_opt_address_eq(c1_asm, Options::Option::None), 1);
          aggr_verify_eq_check_record(const_addr, c0_binding, leaf_lhs, leaf_rhs, leaf_typ);
          aggr_assert_axioms_merge(c0_axioms, c1_axioms, out_axioms) } ,
        232 => {
          assert_eq!(kind1, 1);
          let (dl_vk, dl_entry, dl_inputs, dl_outputs, dl_bridge) =
            aggr_parse_dynamic_link(c1_bytes);
          let AggrOptCircuitRef::SomeCircuitRef(leaf_vk, leaf_entry) = leaf_circuit;
          assert_eq!(B2M16::address64_eq(dl_vk, leaf_vk), 1);
          assert_eq!(UInt64::eq(dl_entry, leaf_entry), 1);
          let AggrOptBridge::SomeBridge(dl_spec, dl_binding, target_const, codec, cert_const) = dl_bridge;
          assert_eq!(B2M16::address64_eq(dl_spec, c0_spec), 1);
          assert_eq!(B2M16::address64_eq(dl_binding, c0_binding), 1);
          assert_eq!(UInt64::eq(codec, UInt64::ONE), 1);
          aggr_assert_packed_addr_u64s(dl_inputs, leaf_lhs);
          aggr_assert_packed_addr_u64s(dl_outputs, leaf_rhs);
          let linked_entry_addr = aggr_linked_entry_addr(
            dl_vk, dl_entry, codec, target_const, cert_const, leaf_typ, dl_spec, dl_binding);
          aggr_assert_linked_merge(c0_linked_opt, Options::Option::Some(linked_entry_addr), out_linked_opt);
          aggr_assert_axioms_merge(c0_axioms, Options::Option::None, out_axioms) } ,
      }
    }
}
⟧

end MultiStark.V7

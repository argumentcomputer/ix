import Aiur.Modules.Function

/-! # IxVM module `B2M16`

Native 64-byte `B2M16` (`BLAKE2b-512` 16 KiB streaming Merkle tree) in-circuit gadget
for `IxVM_A`, matching `Cryptix.B2M16.root` and `ix_common::b2m16::root` bit-for-bit
across all input lengths (`L = 0`, single-chunk `L ≤ 16384`, and multi-chunk `L > 16384`
with `leftSplit(N) = 2^floor(log2(N-1))`).

Reuses `Aiur.Library.Blake2b512` (zero new fixed lookup tables), packs 8 bytes per
`take_word8` row and 128 bytes per `Blake2b512::compress` block (`12` `blake2b_round`
rows per 128 bytes) to keep trace row counts compact across `v6`, `v7`, and `v7-zk`.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module B2M16 where

aiur_decls⟦
module B2M16 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type DigestRef = &Blake2b512::Digest64;
  type BlockRef = &Blake2b512::Block128;

  enum Word16Read {
    Full(U64, U64, Bytes::Stream),
    Short(U64, U64, Field)
  }

  enum Block128Read {
    Full(BlockRef, Bytes::Stream),
    Short(BlockRef, Field)
  }

  enum CvStackNode {
    Nil,
    Push(Field, DigestRef, CvStack)
  }
  type CvStack = &CvStackNode;
}
⟧

def address_to_fields := aiur_fn⟦
  inline fn address_to_fields(a: Bytes::Address) -> [Field; 64] {
      [
        UInt8::to_field(a[0]),  UInt8::to_field(a[1]),  UInt8::to_field(a[2]),  UInt8::to_field(a[3]),
        UInt8::to_field(a[4]),  UInt8::to_field(a[5]),  UInt8::to_field(a[6]),  UInt8::to_field(a[7]),
        UInt8::to_field(a[8]),  UInt8::to_field(a[9]),  UInt8::to_field(a[10]), UInt8::to_field(a[11]),
        UInt8::to_field(a[12]), UInt8::to_field(a[13]), UInt8::to_field(a[14]), UInt8::to_field(a[15]),
        UInt8::to_field(a[16]), UInt8::to_field(a[17]), UInt8::to_field(a[18]), UInt8::to_field(a[19]),
        UInt8::to_field(a[20]), UInt8::to_field(a[21]), UInt8::to_field(a[22]), UInt8::to_field(a[23]),
        UInt8::to_field(a[24]), UInt8::to_field(a[25]), UInt8::to_field(a[26]), UInt8::to_field(a[27]),
        UInt8::to_field(a[28]), UInt8::to_field(a[29]), UInt8::to_field(a[30]), UInt8::to_field(a[31]),
        UInt8::to_field(a[32]), UInt8::to_field(a[33]), UInt8::to_field(a[34]), UInt8::to_field(a[35]),
        UInt8::to_field(a[36]), UInt8::to_field(a[37]), UInt8::to_field(a[38]), UInt8::to_field(a[39]),
        UInt8::to_field(a[40]), UInt8::to_field(a[41]), UInt8::to_field(a[42]), UInt8::to_field(a[43]),
        UInt8::to_field(a[44]), UInt8::to_field(a[45]), UInt8::to_field(a[46]), UInt8::to_field(a[47]),
        UInt8::to_field(a[48]), UInt8::to_field(a[49]), UInt8::to_field(a[50]), UInt8::to_field(a[51]),
        UInt8::to_field(a[52]), UInt8::to_field(a[53]), UInt8::to_field(a[54]), UInt8::to_field(a[55]),
        UInt8::to_field(a[56]), UInt8::to_field(a[57]), UInt8::to_field(a[58]), UInt8::to_field(a[59]),
        UInt8::to_field(a[60]), UInt8::to_field(a[61]), UInt8::to_field(a[62]), UInt8::to_field(a[63])
      ]
    }
⟧

def address_from_fields := aiur_fn⟦
  inline fn address_from_fields(raw: [Field; 64]) -> Bytes::Address {
      let (b0, b1) = UInt8::from_fields(raw[0], raw[1]);
      let (b2, b3) = UInt8::from_fields(raw[2], raw[3]);
      let (b4, b5) = UInt8::from_fields(raw[4], raw[5]);
      let (b6, b7) = UInt8::from_fields(raw[6], raw[7]);
      let (b8, b9) = UInt8::from_fields(raw[8], raw[9]);
      let (b10, b11) = UInt8::from_fields(raw[10], raw[11]);
      let (b12, b13) = UInt8::from_fields(raw[12], raw[13]);
      let (b14, b15) = UInt8::from_fields(raw[14], raw[15]);
      let (b16, b17) = UInt8::from_fields(raw[16], raw[17]);
      let (b18, b19) = UInt8::from_fields(raw[18], raw[19]);
      let (b20, b21) = UInt8::from_fields(raw[20], raw[21]);
      let (b22, b23) = UInt8::from_fields(raw[22], raw[23]);
      let (b24, b25) = UInt8::from_fields(raw[24], raw[25]);
      let (b26, b27) = UInt8::from_fields(raw[26], raw[27]);
      let (b28, b29) = UInt8::from_fields(raw[28], raw[29]);
      let (b30, b31) = UInt8::from_fields(raw[30], raw[31]);
      let (b32, b33) = UInt8::from_fields(raw[32], raw[33]);
      let (b34, b35) = UInt8::from_fields(raw[34], raw[35]);
      let (b36, b37) = UInt8::from_fields(raw[36], raw[37]);
      let (b38, b39) = UInt8::from_fields(raw[38], raw[39]);
      let (b40, b41) = UInt8::from_fields(raw[40], raw[41]);
      let (b42, b43) = UInt8::from_fields(raw[42], raw[43]);
      let (b44, b45) = UInt8::from_fields(raw[44], raw[45]);
      let (b46, b47) = UInt8::from_fields(raw[46], raw[47]);
      let (b48, b49) = UInt8::from_fields(raw[48], raw[49]);
      let (b50, b51) = UInt8::from_fields(raw[50], raw[51]);
      let (b52, b53) = UInt8::from_fields(raw[52], raw[53]);
      let (b54, b55) = UInt8::from_fields(raw[54], raw[55]);
      let (b56, b57) = UInt8::from_fields(raw[56], raw[57]);
      let (b58, b59) = UInt8::from_fields(raw[58], raw[59]);
      let (b60, b61) = UInt8::from_fields(raw[60], raw[61]);
      let (b62, b63) = UInt8::from_fields(raw[62], raw[63]);
      [b0, b1, b2, b3, b4, b5, b6, b7,
       b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23,
       b24, b25, b26, b27, b28, b29, b30, b31,
       b32, b33, b34, b35, b36, b37, b38, b39,
       b40, b41, b42, b43, b44, b45, b46, b47,
       b48, b49, b50, b51, b52, b53, b54, b55,
       b56, b57, b58, b59, b60, b61, b62, b63]
    }
⟧

  -- Pack all 64 bytes of a `B2M16` digest as sixteen little-endian `u32` Goldilocks fields,
  -- matching `IxVM.Refinement.packDigest` and `IxVM.ClaimHarness.packedDigestKey`.
def pack_digest := aiur_fn⟦
  fn pack_digest(d: Blake2b512::Digest64) -> [Field; 16] {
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
⟧

def digest64_bytes := aiur_fn⟦
  inline fn digest64_bytes(d: Blake2b512::Digest64) -> Bytes::Address {
      let w0 = d[0]; let w1 = d[1]; let w2 = d[2]; let w3 = d[3];
      let w4 = d[4]; let w5 = d[5]; let w6 = d[6]; let w7 = d[7];
      [
        w0[0], w0[1], w0[2], w0[3], w0[4], w0[5], w0[6], w0[7],
        w1[0], w1[1], w1[2], w1[3], w1[4], w1[5], w1[6], w1[7],
        w2[0], w2[1], w2[2], w2[3], w2[4], w2[5], w2[6], w2[7],
        w3[0], w3[1], w3[2], w3[3], w3[4], w3[5], w3[6], w3[7],
        w4[0], w4[1], w4[2], w4[3], w4[4], w4[5], w4[6], w4[7],
        w5[0], w5[1], w5[2], w5[3], w5[4], w5[5], w5[6], w5[7],
        w6[0], w6[1], w6[2], w6[3], w6[4], w6[5], w6[6], w6[7],
        w7[0], w7[1], w7[2], w7[3], w7[4], w7[5], w7[6], w7[7]
      ]
    }
⟧

def digest64_to_addr := aiur_fn⟦
  fn digest64_to_addr(d: Blake2b512::Digest64) -> Bytes::AddressRef {
      (&(digest64_bytes(d)))
    }
⟧

  -- RFC 7693 `initState512` for `IxB2mLeaf` (`personal = "ix/b2m/leaf/v1\0\0"`,
  -- `salt = chunk_idx_u64_le || chunk_len_u32_le || is_root_u32_le`, with `chunk_len <= 16384`).
def leaf_init := aiur_fn⟦
  inline fn leaf_init(chunk_idx: U64, len_u64: U64, is_root: Field) -> Blake2b512::Digest64 {
      let h4 = Blake2b512::u64_xor(
        [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173,
         UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
        chunk_idx);
      let h5_b4 = match is_root {
        0 => { UInt8::BYTE_140 },
        _ => { UInt8::BYTE_141 },
      };
      let h5 = [
        UInt8::xor(UInt8::BYTE_31, len_u64[0]),
        UInt8::xor(UInt8::BYTE_108, len_u64[1]),
        UInt8::BYTE_62, UInt8::BYTE_43,
        h5_b4, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155
      ];
      [
        [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
        [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
        [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
        [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
        h4,
        h5,
        [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_180, UInt8::BYTE_172, UInt8::BYTE_115],
        [UInt8::BYTE_28, UInt8::BYTE_64, UInt8::BYTE_24, UInt8::BYTE_60, UInt8::BYTE_111, UInt8::BYTE_252, UInt8::BYTE_224, UInt8::BYTE_91]
      ]
    }
⟧

  -- RFC 7693 `initState512` for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`, `is_root = 0`).
def node_init_nonroot := aiur_fn⟦
  inline fn node_init_nonroot() -> Blake2b512::Digest64 {
      [
        [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
        [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
        [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
        [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
        [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
        [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
        [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_180, UInt8::BYTE_172, UInt8::BYTE_113],
        [UInt8::BYTE_22, UInt8::BYTE_69, UInt8::BYTE_27, UInt8::BYTE_60, UInt8::BYTE_111, UInt8::BYTE_252, UInt8::BYTE_224, UInt8::BYTE_91]
      ]
    }
⟧

  -- RFC 7693 `initState512` for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`, `is_root = 1`).
def node_init_root := aiur_fn⟦
  inline fn node_init_root() -> Blake2b512::Digest64 {
      [
        [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
        [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
        [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
        [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
        [UInt8::BYTE_208, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
        [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
        [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_180, UInt8::BYTE_172, UInt8::BYTE_113],
        [UInt8::BYTE_22, UInt8::BYTE_69, UInt8::BYTE_27, UInt8::BYTE_60, UInt8::BYTE_111, UInt8::BYTE_252, UInt8::BYTE_224, UInt8::BYTE_91]
      ]
    }
⟧

  -- Read up to 16 bytes into two little-endian `U64` words, zero-padding any short tail.
def take_word16 := aiur_fn⟦
  fn take_word16(input: Bytes::Stream) -> Word16Read {
      let z = UInt64::ZERO;
      let z0 = UInt8::BYTE_0;
      match *(input) {
        Lists::Node::Nil => { Word16Read::Short(z, z, 0) },
        Lists::Node::Cons(b0, l1) => {
          match *(l1) {
            Lists::Node::Nil => {
              Word16Read::Short([b0, z0, z0, z0, z0, z0, z0, z0], z, 1) },
            Lists::Node::Cons(b1, l2) => {
              match *(l2) {
                Lists::Node::Nil => {
                  Word16Read::Short([b0, b1, z0, z0, z0, z0, z0, z0], z, 2) },
                Lists::Node::Cons(b2, l3) => {
                  match *(l3) {
                    Lists::Node::Nil => {
                      Word16Read::Short([b0, b1, b2, z0, z0, z0, z0, z0], z, 3) },
                    Lists::Node::Cons(b3, l4) => {
                      match *(l4) {
                        Lists::Node::Nil => {
                          Word16Read::Short([b0, b1, b2, b3, z0, z0, z0, z0], z, 4) },
                        Lists::Node::Cons(b4, l5) => {
                          match *(l5) {
                            Lists::Node::Nil => {
                              Word16Read::Short([b0, b1, b2, b3, b4, z0, z0, z0], z, 5) },
                            Lists::Node::Cons(b5, l6) => {
                              match *(l6) {
                                Lists::Node::Nil => {
                                  Word16Read::Short([b0, b1, b2, b3, b4, b5, z0, z0], z, 6) },
                                Lists::Node::Cons(b6, l7) => {
                                  match *(l7) {
                                    Lists::Node::Nil => {
                                      Word16Read::Short([b0, b1, b2, b3, b4, b5, b6, z0], z, 7) },
                                    Lists::Node::Cons(b7, l8) => {
                                      let w0 = [b0, b1, b2, b3, b4, b5, b6, b7];
                                      match *(l8) {
                                        Lists::Node::Nil => {
                                          Word16Read::Short(w0, z, 8) },
                                        Lists::Node::Cons(b8, l9) => {
                                          match *(l9) {
                                            Lists::Node::Nil => {
                                              Word16Read::Short(w0, [b8, z0, z0, z0, z0, z0, z0, z0], 9) },
                                            Lists::Node::Cons(b9, l10) => {
                                              match *(l10) {
                                                Lists::Node::Nil => {
                                                  Word16Read::Short(w0, [b8, b9, z0, z0, z0, z0, z0, z0], 10) },
                                                Lists::Node::Cons(b10, l11) => {
                                                  match *(l11) {
                                                    Lists::Node::Nil => {
                                                      Word16Read::Short(w0, [b8, b9, b10, z0, z0, z0, z0, z0], 11) },
                                                    Lists::Node::Cons(b11, l12) => {
                                                      match *(l12) {
                                                        Lists::Node::Nil => {
                                                          Word16Read::Short(w0, [b8, b9, b10, b11, z0, z0, z0, z0], 12) },
                                                        Lists::Node::Cons(b12, l13) => {
                                                          match *(l13) {
                                                            Lists::Node::Nil => {
                                                              Word16Read::Short(w0, [b8, b9, b10, b11, b12, z0, z0, z0], 13) },
                                                            Lists::Node::Cons(b13, l14) => {
                                                              match *(l14) {
                                                                Lists::Node::Nil => {
                                                                  Word16Read::Short(w0, [b8, b9, b10, b11, b12, b13, z0, z0], 14) },
                                                                Lists::Node::Cons(b14, l15) => {
                                                                  match *(l15) {
                                                                    Lists::Node::Nil => {
                                                                      Word16Read::Short(w0, [b8, b9, b10, b11, b12, b13, b14, z0], 15) },
                                                                    Lists::Node::Cons(b15, l16) => {
                                                                      Word16Read::Full(w0, [b8, b9, b10, b11, b12, b13, b14, b15], l16) },
                                                                  } },
                                                              } },
                                                          } },
                                                      } },
                                                  } },
                                              } },
                                          } },
                                      } },
                                  } },
                              } },
                          } },
                      } },
                  } },
              } },
          } },
      }
    }
⟧

  -- Read up to 128 bytes (one BLAKE2b block) via 8 calls to `take_word16`, zero-padding any short tail.
def take_block128 := aiur_fn⟦
  fn take_block128(input: Bytes::Stream) -> Block128Read {
      let z = UInt64::ZERO;
      match take_word16(input) {
        Word16Read::Short(w0, w1, n0) => {
          Block128Read::Short(&([w0, w1, z, z, z, z, z, z, z, z, z, z, z, z, z, z]), n0) },
        Word16Read::Full(w0, w1, s1) => {
          match take_word16(s1) {
            Word16Read::Short(w2, w3, n1) => {
              Block128Read::Short(&([w0, w1, w2, w3, z, z, z, z, z, z, z, z, z, z, z, z]), 16 + n1) },
            Word16Read::Full(w2, w3, s2) => {
              match take_word16(s2) {
                Word16Read::Short(w4, w5, n2) => {
                  Block128Read::Short(&([w0, w1, w2, w3, w4, w5, z, z, z, z, z, z, z, z, z, z]), 32 + n2) },
                Word16Read::Full(w4, w5, s3) => {
                  match take_word16(s3) {
                    Word16Read::Short(w6, w7, n3) => {
                      Block128Read::Short(&([w0, w1, w2, w3, w4, w5, w6, w7, z, z, z, z, z, z, z, z]), 48 + n3) },
                    Word16Read::Full(w6, w7, s4) => {
                      match take_word16(s4) {
                        Word16Read::Short(w8, w9, n4) => {
                          Block128Read::Short(&([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, z, z, z, z, z, z]), 64 + n4) },
                        Word16Read::Full(w8, w9, s5) => {
                          match take_word16(s5) {
                            Word16Read::Short(w10, w11, n5) => {
                              Block128Read::Short(&([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, z, z, z, z]), 80 + n5) },
                            Word16Read::Full(w10, w11, s6) => {
                              match take_word16(s6) {
                                Word16Read::Short(w12, w13, n6) => {
                                  Block128Read::Short(&([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, z, z]), 96 + n6) },
                                Word16Read::Full(w12, w13, s7) => {
                                  match take_word16(s7) {
                                    Word16Read::Short(w14, w15, n7) => {
                                      Block128Read::Short(&([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]), 112 + n7) },
                                    Word16Read::Full(w14, w15, s8) => {
                                      Block128Read::Full(&([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]), s8) },
                                  } },
                              } },
                          } },
                      } },
                  } },
              } },
          } },
      }
    }
⟧

  -- Collect up to 128 blocks (`CHUNK_SIZE = 16,384` bytes) for one leaf chunk,
  -- returning `(blocks, chunk_len, rest_stream)`. For empty input at `block_no == 0`,
  -- returns one all-zero block with `chunk_len = 0` and `rest = Nil`.
def take_chunk_blocks := aiur_fn⟦
  fn take_chunk_blocks(input: Bytes::Stream, block_no: Field)
        -> (Lists::List<BlockRef>, Field, Bytes::Stream) {
      match Fields::is_zero(block_no - 128) {
        1 => { (&(Lists::Node::Nil), 0, input) },
        _ => {
          match *(input) {
            Lists::Node::Nil => {
              match block_no {
                0 => {
                  let z = &([UInt64::ZERO; 16]);
                  (&(Lists::Node::Cons(z, &(Lists::Node::Nil))), 0, input) },
                _ => { (&(Lists::Node::Nil), 0, input) },
              } },
            _ => {
              match take_block128(input) {
                Block128Read::Full(blk, rest) => {
                  let (tail, tail_len, rem) = take_chunk_blocks(rest, block_no + 1);
                  (&(Lists::Node::Cons(blk, tail)), 128 + tail_len, rem) },
                Block128Read::Short(blk, count) => {
                  (&(Lists::Node::Cons(blk, &(Lists::Node::Nil))), count, &(Lists::Node::Nil)) },
              } },
          } },
      }
    }
⟧

  -- RFC 7693 Section 3.2 `BLAKE2b` 12-round compression taking `h_ref: DigestRef` and
  -- `blk_ref: BlockRef` with all 12 rounds inlined into a single row (`m` loaded once,
  -- zero inter-round copies or round-helper rows) and returning `DigestRef`.
def compress_ref := aiur_fn⟦
  fn compress_ref(h_ref: DigestRef, blk_ref: BlockRef,
                  t_lo: U64, t_hi: U64, is_last: Field) -> DigestRef {
      let h = *(h_ref);
      let m = *(blk_ref);
      let iv_w = Blake2b512::iv();
      let v12 = Blake2b512::u64_xor(iv_w[4], t_lo);
      let v13 = Blake2b512::u64_xor(iv_w[5], t_hi);
      let f0 = match is_last {
        0 => { UInt64::ZERO },
        _ => { UInt64::MAX },
      };
      let v14 = Blake2b512::u64_xor(iv_w[6], f0);
      -- Round 0: [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(h[0], h[4], iv_w[0], v12, m[0], m[1]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(h[1], h[5], iv_w[1], v13, m[2], m[3]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(h[2], h[6], iv_w[2], v14, m[4], m[5]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(h[3], h[7], iv_w[3], iv_w[7], m[6], m[7]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[8], m[9]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[10], m[11]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[12], m[13]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[14], m[15]);
      -- Round 1: [14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[14], m[10]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[4], m[8]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[9], m[15]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[13], m[6]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[1], m[12]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[0], m[2]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[11], m[7]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[5], m[3]);
      -- Round 2: [11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[11], m[8]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[12], m[0]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[5], m[2]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[15], m[13]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[10], m[14]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[3], m[6]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[7], m[1]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[9], m[4]);
      -- Round 3: [7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[7], m[9]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[3], m[1]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[13], m[12]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[11], m[14]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[2], m[6]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[5], m[10]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[4], m[0]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[15], m[8]);
      -- Round 4: [9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[9], m[0]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[5], m[7]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[2], m[4]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[10], m[15]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[14], m[1]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[11], m[12]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[6], m[8]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[3], m[13]);
      -- Round 5: [2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[2], m[12]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[6], m[10]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[0], m[11]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[8], m[3]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[4], m[13]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[7], m[5]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[15], m[14]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[1], m[9]);
      -- Round 6: [12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[12], m[5]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[1], m[15]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[14], m[13]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[4], m[10]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[0], m[7]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[6], m[3]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[9], m[2]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[8], m[11]);
      -- Round 7: [13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[13], m[11]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[7], m[14]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[12], m[1]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[3], m[9]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[5], m[0]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[15], m[4]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[8], m[6]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[2], m[10]);
      -- Round 8: [6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[6], m[15]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[14], m[9]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[11], m[3]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[0], m[8]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[12], m[2]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[13], m[7]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[1], m[4]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[10], m[5]);
      -- Round 9: [10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[10], m[2]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[8], m[4]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[7], m[6]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[1], m[5]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[15], m[11]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[9], m[14]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[3], m[12]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[13], m[0]);
      -- Round 10: [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[0], m[1]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[2], m[3]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[4], m[5]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[6], m[7]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[8], m[9]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[10], m[11]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[12], m[13]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[14], m[15]);
      -- Round 11: [14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3]
      let [v0, v4, v8, v12]  = Blake2b512::g_fn(v0, v4, v8, v12, m[14], m[10]);
      let [v1, v5, v9, v13]  = Blake2b512::g_fn(v1, v5, v9, v13, m[4], m[8]);
      let [v2, v6, v10, v14] = Blake2b512::g_fn(v2, v6, v10, v14, m[9], m[15]);
      let [v3, v7, v11, v15] = Blake2b512::g_fn(v3, v7, v11, v15, m[13], m[6]);
      let [v0, v5, v10, v15] = Blake2b512::g_fn(v0, v5, v10, v15, m[1], m[12]);
      let [v1, v6, v11, v12] = Blake2b512::g_fn(v1, v6, v11, v12, m[0], m[2]);
      let [v2, v7, v8, v13]  = Blake2b512::g_fn(v2, v7, v8, v13, m[11], m[7]);
      let [v3, v4, v9, v14]  = Blake2b512::g_fn(v3, v4, v9, v14, m[5], m[3]);
      &([
        Blake2b512::u64_xor(h[0], Blake2b512::u64_xor(v0, v8)),
        Blake2b512::u64_xor(h[1], Blake2b512::u64_xor(v1, v9)),
        Blake2b512::u64_xor(h[2], Blake2b512::u64_xor(v2, v10)),
        Blake2b512::u64_xor(h[3], Blake2b512::u64_xor(v3, v11)),
        Blake2b512::u64_xor(h[4], Blake2b512::u64_xor(v4, v12)),
        Blake2b512::u64_xor(h[5], Blake2b512::u64_xor(v5, v13)),
        Blake2b512::u64_xor(h[6], Blake2b512::u64_xor(v6, v14)),
        Blake2b512::u64_xor(h[7], Blake2b512::u64_xor(v7, v15))
      ])
    }
⟧

  -- Single-block 2-to-1 Merkle node compression (`128` bytes = `left || right`).
def compress_pair := aiur_fn⟦
  fn compress_pair(init_h: Blake2b512::Digest64, left: Blake2b512::Digest64,
                   right: Blake2b512::Digest64) -> Blake2b512::Digest64 {
      let block: Blake2b512::Block128 = [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7]
      ];
      let t128: U64 = [UInt8::BYTE_128, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                       UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      *(compress_ref(&(init_h), &(block), t128, UInt64::ZERO, 1))
    }
⟧

  -- Compress the non-empty block list of one leaf chunk (`chunk_len <= 16384`, `t_hi = 0`).
def compress_chunk_blocks := aiur_fn⟦
  fn compress_chunk_blocks(h_ref: DigestRef, blocks: Lists::List<BlockRef>,
        t_prev: Field, len_u64: U64) -> DigestRef {
      let Lists::Node::Cons(blk_ref, tail) = *(blocks);
      match *(tail) {
        Lists::Node::Nil => {
          compress_ref(h_ref, blk_ref, len_u64, UInt64::ZERO, 1) },
        _ => {
          let t_next = t_prev + 128;
          let h1 = compress_ref(h_ref, blk_ref, UInt64::from_field(t_next), UInt64::ZERO, 0);
          compress_chunk_blocks(h1, tail, t_next, len_u64) },
      }
    }
⟧

  -- Eagerly merge equal-height completed subtrees with `is_root = 0`.
def merge_stack := aiur_fn⟦
  fn merge_stack(stack: CvStack, height: Field, cv: DigestRef) -> CvStack {
      match *(stack) {
        CvStackNode::Nil => { &(CvStackNode::Push(height, cv, stack)) },
        CvStackNode::Push(top_h, top_cv, rest) => {
          match Fields::is_zero(top_h - height) {
            1 => {
              let merged = compress_pair(node_init_nonroot(), *(top_cv), *(cv));
              merge_stack(rest, height + 1, &(merged)) },
            _ => { &(CvStackNode::Push(height, cv, stack)) },
          } },
      }
    }
⟧

  -- Fold the remaining CV stack right-to-left with the final chunk (`N >= 2`),
  -- setting `is_root = 1` strictly on the outermost root merge.
def fold_stack := aiur_fn⟦
  fn fold_stack(stack: CvStack, acc: DigestRef) -> Blake2b512::Digest64 {
      match *(stack) {
        CvStackNode::Nil => { *(acc) },
        CvStackNode::Push(_h, left_cv, rest) => {
          match *(rest) {
            CvStackNode::Nil => {
              compress_pair(node_init_root(), *(left_cv), *(acc)) },
            _ => {
              let merged = compress_pair(node_init_nonroot(), *(left_cv), *(acc));
              fold_stack(rest, &(merged)) },
          } },
      }
    }
⟧

def hash_chunks := aiur_fn⟦
  fn hash_chunks(input: Bytes::Stream, chunk_idx: U64, stack: CvStack) -> Blake2b512::Digest64 {
      let (blocks, chunk_len, rest) = take_chunk_blocks(input, 0);
      let has_more = match *(rest) {
        Lists::Node::Nil => { 0 },
        _ => { 1 },
      };
      let is_first = UInt64::is_zero(chunk_idx);
      let is_root = is_first * (1 - has_more);
      let len_u64 = UInt64::from_field(chunk_len);
      let h0 = leaf_init(chunk_idx, len_u64, is_root);
      let cv_ref = compress_chunk_blocks(&(h0), blocks, 0, len_u64);
      match has_more {
        0 => {
          match is_first {
            1 => { *(cv_ref) },
            _ => { fold_stack(stack, cv_ref) },
          } },
        _ => {
          let stack2 = merge_stack(stack, 0, cv_ref);
          hash_chunks(rest, UInt64::wrapping_succ(chunk_idx), stack2) },
      }
    }
⟧

def hash := aiur_fn⟦
  fn hash(input: Bytes::Stream) -> Blake2b512::Digest64 {
      hash_chunks(input, UInt64::ZERO, &(CvStackNode::Nil))
    }
⟧

def bytes_to_addr := aiur_fn⟦
  fn bytes_to_addr(input: Bytes::Stream) -> Bytes::AddressRef {
      digest64_to_addr(hash(input))
    }
⟧

def verify_bytes_against := aiur_fn⟦
  fn verify_bytes_against(bytes: Bytes::Stream, expected: Bytes::Address) -> () {
      let h = hash(bytes);
      let actual = digest64_bytes(h);
      assert_eq!(address_to_fields(actual), address_to_fields(expected),
        "b2m16: bytes do not hash to expected address");
      ()
    }
⟧

end

end IxVM_A

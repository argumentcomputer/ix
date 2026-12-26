import Aiur.Modules.Frontend

/-! # MultiStark module `B2M16`

Native 64-byte `B2M16` (`BLAKE2b-512` 16 KiB streaming Merkle tree) in-circuit gadget
for `MultiStark::ix_aggr`, matching `Cryptix.B2M16.root` and `ix_common::b2m16::root`
bit-for-bit across all input lengths (`L = 0`, single-chunk `L ≤ 16384`, and multi-chunk
`L > 16384` with `leftSplit(N) = 2^floor(log2(N-1))`).

Reuses `Aiur.Library.Blake2b512` (zero new fixed lookup tables) and defines 64-byte
`Address64` / `Address64Ref` helpers for `Aggregation` and `FixedIxvmKey`. -/

namespace MultiStark.Source

def b2m16 : Aiur.Modules.Program Nat := aiur⟦
module B2M16 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Address64 = [U8; 64];
  type Address64Ref = &Address64;
  type DigestRef = &Blake2b512::Digest64;
  type BlockRef = &Blake2b512::Block128;

  enum Word8Read {
    Full(U64, Bytes::Stream),
    Short(U64, Field)
  }

  enum Words4Read {
    Full([U64; 4], Bytes::Stream),
    Short([U64; 4], Field)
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

  inline fn pack7(b0: U8, b1: U8, b2: U8, b3: U8, b4: U8, b5: U8, b6: U8) -> Field {
    ((((((UInt8::to_field(b6) * 256) + UInt8::to_field(b5)) * 256 +
         UInt8::to_field(b4)) * 256 + UInt8::to_field(b3)) * 256 +
         UInt8::to_field(b2)) * 256 + UInt8::to_field(b1)) * 256 + UInt8::to_field(b0)
  }

  -- Compare bytes 1..63 in nine exact 7-byte Goldilocks-packed limbs (9 * 7 = 63, 256^7 = 2^56 < p).
  fn address64_eq_tail(a: Address64Ref, b: Address64Ref) -> Field {
    let av = (*(a));
    let bv = (*(b));
    match pack7(av[1], av[2], av[3], av[4], av[5], av[6], av[7])
        - pack7(bv[1], bv[2], bv[3], bv[4], bv[5], bv[6], bv[7]) {
      0 => {
        match pack7(av[8], av[9], av[10], av[11], av[12], av[13], av[14])
            - pack7(bv[8], bv[9], bv[10], bv[11], bv[12], bv[13], bv[14]) {
          0 => {
            match pack7(av[15], av[16], av[17], av[18], av[19], av[20], av[21])
                - pack7(bv[15], bv[16], bv[17], bv[18], bv[19], bv[20], bv[21]) {
              0 => {
                match pack7(av[22], av[23], av[24], av[25], av[26], av[27], av[28])
                    - pack7(bv[22], bv[23], bv[24], bv[25], bv[26], bv[27], bv[28]) {
                  0 => {
                    match pack7(av[29], av[30], av[31], av[32], av[33], av[34], av[35])
                        - pack7(bv[29], bv[30], bv[31], bv[32], bv[33], bv[34], bv[35]) {
                      0 => {
                        match pack7(av[36], av[37], av[38], av[39], av[40], av[41], av[42])
                            - pack7(bv[36], bv[37], bv[38], bv[39], bv[40], bv[41], bv[42]) {
                          0 => {
                            match pack7(av[43], av[44], av[45], av[46], av[47], av[48], av[49])
                                - pack7(bv[43], bv[44], bv[45], bv[46], bv[47], bv[48], bv[49]) {
                              0 => {
                                match pack7(av[50], av[51], av[52], av[53], av[54], av[55], av[56])
                                    - pack7(bv[50], bv[51], bv[52], bv[53], bv[54], bv[55], bv[56]) {
                                  0 => {
                                    match pack7(av[57], av[58], av[59], av[60], av[61], av[62], av[63])
                                        - pack7(bv[57], bv[58], bv[59], bv[60], bv[61], bv[62], bv[63]) {
                                      0 => { 1 },
                                      _ => { 0 },
                                    }
                                  },
                                  _ => { 0 },
                                }
                              },
                              _ => { 0 },
                            }
                          },
                          _ => { 0 },
                        }
                      },
                      _ => { 0 },
                    }
                  },
                  _ => { 0 },
                }
              },
              _ => { 0 },
            }
          },
          _ => { 0 },
        }
      },
      _ => { 0 },
    }
  }

  fn address64_eq(a: Address64Ref, b: Address64Ref) -> Field {
    let av = (*(a));
    let bv = (*(b));
    match UInt8::to_field(av[0]) - UInt8::to_field(bv[0]) {
      0 => { address64_eq_tail(a, b) },
      _ => { 0 },
    }
  }

  inline fn address64_to_fields(a: Address64) -> [Field; 64] {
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

  -- Pack bytes 0..31 of a 64-byte `B2M16` digest as eight little-endian `u32` Goldilocks fields,
  -- matching `MultiStark.digestGs` and `aggregate_controller::streams::digest_key`.
  fn pack_digest(d: Blake2b512::Digest64) -> [Field; 8] {
    [
      Blake2b512::lo32(d[0]), Blake2b512::hi32(d[0]),
      Blake2b512::lo32(d[1]), Blake2b512::hi32(d[1]),
      Blake2b512::lo32(d[2]), Blake2b512::hi32(d[2]),
      Blake2b512::lo32(d[3]), Blake2b512::hi32(d[3])
    ]
  }

  fn digest64_to_addr(d: Blake2b512::Digest64) -> Address64Ref {
    let w0 = d[0]; let w1 = d[1]; let w2 = d[2]; let w3 = d[3];
    let w4 = d[4]; let w5 = d[5]; let w6 = d[6]; let w7 = d[7];
    &([
      w0[0], w0[1], w0[2], w0[3], w0[4], w0[5], w0[6], w0[7],
      w1[0], w1[1], w1[2], w1[3], w1[4], w1[5], w1[6], w1[7],
      w2[0], w2[1], w2[2], w2[3], w2[4], w2[5], w2[6], w2[7],
      w3[0], w3[1], w3[2], w3[3], w3[4], w3[5], w3[6], w3[7],
      w4[0], w4[1], w4[2], w4[3], w4[4], w4[5], w4[6], w4[7],
      w5[0], w5[1], w5[2], w5[3], w5[4], w5[5], w5[6], w5[7],
      w6[0], w6[1], w6[2], w6[3], w6[4], w6[5], w6[6], w6[7],
      w7[0], w7[1], w7[2], w7[3], w7[4], w7[5], w7[6], w7[7]
    ])
  }

  -- RFC 7693 `initState512` for `IxB2mLeaf` (`personal = "ix/b2m/leaf/v1\0\0"`,
  -- `salt = chunk_idx_u64_le || chunk_len_u32_le || is_root_u32_le`, with `chunk_len <= 16384`).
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

  -- RFC 7693 `initState512` for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`, `is_root = 0`).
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

  -- RFC 7693 `initState512` for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`, `is_root = 1`).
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

  -- Read up to 8 bytes into one little-endian `U64`, zero-padding any short tail.
  fn take_word8(input: Bytes::Stream) -> Word8Read {
    match *(input) {
      Lists::Node::Nil => { Word8Read::Short(UInt64::ZERO, 0) },
      Lists::Node::Cons(b0, l1) => {
        match *(l1) {
          Lists::Node::Nil => {
            Word8Read::Short([b0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], 1) },
          Lists::Node::Cons(b1, l2) => {
            match *(l2) {
              Lists::Node::Nil => {
                Word8Read::Short([b0, b1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], 2) },
              Lists::Node::Cons(b2, l3) => {
                match *(l3) {
                  Lists::Node::Nil => {
                    Word8Read::Short([b0, b1, b2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], 3) },
                  Lists::Node::Cons(b3, l4) => {
                    match *(l4) {
                      Lists::Node::Nil => {
                        Word8Read::Short([b0, b1, b2, b3, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], 4) },
                      Lists::Node::Cons(b4, l5) => {
                        match *(l5) {
                          Lists::Node::Nil => {
                            Word8Read::Short([b0, b1, b2, b3, b4, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], 5) },
                          Lists::Node::Cons(b5, l6) => {
                            match *(l6) {
                              Lists::Node::Nil => {
                                Word8Read::Short([b0, b1, b2, b3, b4, b5, UInt8::BYTE_0, UInt8::BYTE_0], 6) },
                              Lists::Node::Cons(b6, l7) => {
                                match *(l7) {
                                  Lists::Node::Nil => {
                                    Word8Read::Short([b0, b1, b2, b3, b4, b5, b6, UInt8::BYTE_0], 7) },
                                  Lists::Node::Cons(b7, l8) => {
                                    Word8Read::Full([b0, b1, b2, b3, b4, b5, b6, b7], l8) },
                                } },
                            } },
                        } },
                    } },
                } },
            } },
        } },
    }
  }

  -- Read up to 32 bytes (4 `U64` words), zero-padding any short tail.
  fn take_words4(input: Bytes::Stream) -> Words4Read {
    match take_word8(input) {
      Word8Read::Short(w0, n0) => {
        Words4Read::Short([w0, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO], n0) },
      Word8Read::Full(w0, s1) => {
        match take_word8(s1) {
          Word8Read::Short(w1, n1) => {
            Words4Read::Short([w0, w1, UInt64::ZERO, UInt64::ZERO], 8 + n1) },
          Word8Read::Full(w1, s2) => {
            match take_word8(s2) {
              Word8Read::Short(w2, n2) => {
                Words4Read::Short([w0, w1, w2, UInt64::ZERO], 16 + n2) },
              Word8Read::Full(w2, s3) => {
                match take_word8(s3) {
                  Word8Read::Short(w3, n3) => {
                    Words4Read::Short([w0, w1, w2, w3], 24 + n3) },
                  Word8Read::Full(w3, s4) => {
                    Words4Read::Full([w0, w1, w2, w3], s4) },
                } },
            } },
        } },
    }
  }

  -- Read up to 128 bytes (one BLAKE2b block), zero-padding any short tail.
  fn take_block128(input: Bytes::Stream) -> Block128Read {
    let z = UInt64::ZERO;
    match take_words4(input) {
      Words4Read::Short(q0, n0) => {
        Block128Read::Short(&([q0[0], q0[1], q0[2], q0[3], z, z, z, z, z, z, z, z, z, z, z, z]), n0) },
      Words4Read::Full(q0, s1) => {
        match take_words4(s1) {
          Words4Read::Short(q1, n1) => {
            Block128Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], z, z, z, z, z, z, z, z]), 32 + n1) },
          Words4Read::Full(q1, s2) => {
            match take_words4(s2) {
              Words4Read::Short(q2, n2) => {
                Block128Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], z, z, z, z]), 64 + n2) },
              Words4Read::Full(q2, s3) => {
                match take_words4(s3) {
                  Words4Read::Short(q3, n3) => {
                    Block128Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), 96 + n3) },
                  Words4Read::Full(q3, s4) => {
                    Block128Read::Full(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), s4) },
                } },
            } },
        } },
    }
  }

  -- Collect up to 128 blocks (`CHUNK_SIZE = 16,384` bytes) for one leaf chunk,
  -- returning `(blocks, chunk_len, rest_stream)`. For empty input at `block_no == 0`,
  -- returns one all-zero block with `chunk_len = 0` and `rest = Nil`.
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

  -- Compress the non-empty block list of one leaf chunk (`chunk_len <= 16384`, `t_hi = 0`).
  fn compress_chunk_blocks(h: Blake2b512::Digest64, blocks: Lists::List<BlockRef>,
        t_prev: Field, len_u64: U64) -> Blake2b512::Digest64 {
    let Lists::Node::Cons(blk_ref, tail) = *(blocks);
    match *(tail) {
      Lists::Node::Nil => {
        Blake2b512::compress(h, *(blk_ref), len_u64, UInt64::ZERO, 1) },
      _ => {
        let t_next = t_prev + 128;
        let h1 = Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_next), UInt64::ZERO, 0);
        compress_chunk_blocks(h1, tail, t_next, len_u64) },
    }
  }

  -- Eagerly merge equal-height completed subtrees with `is_root = 0`.
  fn merge_stack(stack: CvStack, height: Field, cv: DigestRef) -> CvStack {
    match *(stack) {
      CvStackNode::Nil => { &(CvStackNode::Push(height, cv, stack)) },
      CvStackNode::Push(top_h, top_cv, rest) => {
        match Fields::is_zero(top_h - height) {
          1 => {
            let merged = Blake2b512::compress_pair(node_init_nonroot(), *(top_cv), *(cv));
            merge_stack(rest, height + 1, &(merged)) },
          _ => { &(CvStackNode::Push(height, cv, stack)) },
        } },
    }
  }

  -- Fold the remaining CV stack right-to-left with the final chunk (`N >= 2`),
  -- setting `is_root = 1` strictly on the outermost root merge.
  fn fold_stack(stack: CvStack, acc: DigestRef) -> Blake2b512::Digest64 {
    match *(stack) {
      CvStackNode::Nil => { *(acc) },
      CvStackNode::Push(_h, left_cv, rest) => {
        match *(rest) {
          CvStackNode::Nil => {
            Blake2b512::compress_pair(node_init_root(), *(left_cv), *(acc)) },
          _ => {
            let merged = Blake2b512::compress_pair(node_init_nonroot(), *(left_cv), *(acc));
            fold_stack(rest, &(merged)) },
        } },
    }
  }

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
    let cv = compress_chunk_blocks(h0, blocks, 0, len_u64);
    match has_more {
      0 => {
        match is_first {
          1 => { cv },
          _ => { fold_stack(stack, &(cv)) },
        } },
      _ => {
        let stack2 = merge_stack(stack, 0, &(cv));
        hash_chunks(rest, UInt64::wrapping_succ(chunk_idx), stack2) },
    }
  }

  fn hash(input: Bytes::Stream) -> Blake2b512::Digest64 {
    hash_chunks(input, UInt64::ZERO, &(CvStackNode::Nil))
  }

  fn bytes_to_addr(input: Bytes::Stream) -> Address64Ref {
    digest64_to_addr(hash(input))
  }
}
⟧

end MultiStark.Source

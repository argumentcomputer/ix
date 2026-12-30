import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Full Chained-Absorb / Counter-Squeeze Challenger (`ChallengerV7`)

Exact bit-for-bit Aiur mirror of `multi_stark::p3_adapter::domain_blake2b::Blake2b512V7Challenger`
(batch mode: `V7TranscriptAbsorbBatch` / `V7TranscriptSqueezeBatch`) and packed `B2M16` streaming
hashing over `MmcsV7::b2_compress_p` / `MmcsV7::b2_compress_pair` (`Block128P` = `<ROM:32>`):
- Streaming RFC 7693 `BLAKE2b-512` over arbitrary `Bytes::Stream` (`hash_stream`), handling
  empty, partial, and exact 128-byte-multiple streams identically to `blake2b_simd`.
- Packed `b2m16_hash_v7` / `b2m16_bytes_to_addr_v7` eliminating `<ROM:128>` and duplicate
  `Blake2b512::compress`/`blake2b_round` circuits from `ix-aggr-v7`.
- Full stateful `V7Ch` (`round, state, pending, dirty, sqz_ctr, sqz_buf, sqz_pos`).
- Canonical Goldilocks (`< p = 2^64 - 2^32 + 1`) rejection sampling for `Ext5`.
- Exact `GrindingChallenger::check_witness`, `pinned_fiat_shamir_v7`, `shard_fiat_shamir_v7`. -/

namespace MultiStark.V7

def challengerV7 : Aiur.Modules.Program Nat := aiur⟦
module ChallengerV7 {
  type U64 = UInt64::U64;
  type Digest64 = ProofDeserializeV7::Digest64;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type Ext5 = ProofDeserializeV7::Ext5;
  type WordP = MmcsV7::WordP;
  type Block128P = MmcsV7::Block128P;
  type Block128PRef = &Block128P;

  -- `(round, state, pending, dirty, sqz_ctr, sqz_buf, sqz_pos)`
  enum V7Ch {
      Mk(U64, Digest64P, Bytes::Stream, Field, U64, Digest64P, Field)
    }

  enum WordPRead {
      Full(WordP, Bytes::Stream),
      Short(WordP, Field)
    }

  enum Words4PRead {
      Full([WordP; 4], Bytes::Stream),
      Short([WordP; 4], Field)
    }

  enum Block128PRead {
      Full(Block128PRef, Bytes::Stream),
      Short(Block128PRef, Field)
    }

  -- Read up to 8 bytes into one packed little-endian `WordP = [lo32, hi32]`, zero-padding short tails.
  fn take_word8_p(input: Bytes::Stream) -> WordPRead {
      match *(input) {
        Lists::Node::Nil => { WordPRead::Short([0, 0], 0) } ,
        Lists::Node::Cons(b0, l1) => {
          let f0 = UInt8::to_field(b0);
          match *(l1) {
            Lists::Node::Nil => { WordPRead::Short([f0, 0], 1) } ,
            Lists::Node::Cons(b1, l2) => {
              let lo1 = f0 + 256 * UInt8::to_field(b1);
              match *(l2) {
                Lists::Node::Nil => { WordPRead::Short([lo1, 0], 2) } ,
                Lists::Node::Cons(b2, l3) => {
                  let lo2 = lo1 + 65536 * UInt8::to_field(b2);
                  match *(l3) {
                    Lists::Node::Nil => { WordPRead::Short([lo2, 0], 3) } ,
                    Lists::Node::Cons(b3, l4) => {
                      let lo = lo2 + 16777216 * UInt8::to_field(b3);
                      match *(l4) {
                        Lists::Node::Nil => { WordPRead::Short([lo, 0], 4) } ,
                        Lists::Node::Cons(b4, l5) => {
                          let f4 = UInt8::to_field(b4);
                          match *(l5) {
                            Lists::Node::Nil => { WordPRead::Short([lo, f4], 5) } ,
                            Lists::Node::Cons(b5, l6) => {
                              let hi1 = f4 + 256 * UInt8::to_field(b5);
                              match *(l6) {
                                Lists::Node::Nil => { WordPRead::Short([lo, hi1], 6) } ,
                                Lists::Node::Cons(b6, l7) => {
                                  let hi2 = hi1 + 65536 * UInt8::to_field(b6);
                                  match *(l7) {
                                    Lists::Node::Nil => { WordPRead::Short([lo, hi2], 7) } ,
                                    Lists::Node::Cons(b7, l8) => {
                                      let hi = hi2 + 16777216 * UInt8::to_field(b7);
                                      WordPRead::Full([lo, hi], l8) } ,
                                  } } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Read up to 32 bytes (4 packed `WordP`s), zero-padding any short tail.
  fn take_words4_p(input: Bytes::Stream) -> Words4PRead {
      let z: WordP = [0, 0];
      match take_word8_p(input) {
        WordPRead::Short(w0, n0) => { Words4PRead::Short([w0, z, z, z], n0) } ,
        WordPRead::Full(w0, s1) => {
          match take_word8_p(s1) {
            WordPRead::Short(w1, n1) => { Words4PRead::Short([w0, w1, z, z], 8 + n1) } ,
            WordPRead::Full(w1, s2) => {
              match take_word8_p(s2) {
                WordPRead::Short(w2, n2) => { Words4PRead::Short([w0, w1, w2, z], 16 + n2) } ,
                WordPRead::Full(w2, s3) => {
                  match take_word8_p(s3) {
                    WordPRead::Short(w3, n3) => { Words4PRead::Short([w0, w1, w2, w3], 24 + n3) } ,
                    WordPRead::Full(w3, s4) => { Words4PRead::Full([w0, w1, w2, w3], s4) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Read up to 128 bytes into one packed `&Block128P` (`<ROM:32>`), zero-padding short tails.
  fn take_block128_p(input: Bytes::Stream) -> Block128PRead {
      let z: WordP = [0, 0];
      match take_words4_p(input) {
        Words4PRead::Short(q0, n0) => {
          Block128PRead::Short(&([q0[0], q0[1], q0[2], q0[3], z, z, z, z, z, z, z, z, z, z, z, z]), n0) } ,
        Words4PRead::Full(q0, s1) => {
          match take_words4_p(s1) {
            Words4PRead::Short(q1, n1) => {
              Block128PRead::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], z, z, z, z, z, z, z, z]), 32 + n1) } ,
            Words4PRead::Full(q1, s2) => {
              match take_words4_p(s2) {
                Words4PRead::Short(q2, n2) => {
                  Block128PRead::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], z, z, z, z]), 64 + n2) } ,
                Words4PRead::Full(q2, s3) => {
                  match take_words4_p(s3) {
                    Words4PRead::Short(q3, n3) => {
                      Block128PRead::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), 96 + n3) } ,
                    Words4PRead::Full(q3, s4) => {
                      Block128PRead::Full(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), s4) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Packed `B2M16` 16 KiB streaming Merkle tree over `MmcsV7::b2_compress_p` & `b2_compress_pair`.
  fn b2m16_take_chunk_blocks(input: Bytes::Stream, block_no: Field)
        -> (Lists::List<Block128PRef>, Field, Bytes::Stream) {
      match Fields::is_zero(block_no - 128) {
        1 => { (&(Lists::Node::Nil), 0, input) } ,
        _ => {
          match *(input) {
            Lists::Node::Nil => {
              match block_no {
                0 => {
                  let z: Block128P = [[0, 0]; 16];
                  (&(Lists::Node::Cons(&(z), &(Lists::Node::Nil))), 0, input) } ,
                _ => { (&(Lists::Node::Nil), 0, input) } ,
              } } ,
            _ => {
              match take_block128_p(input) {
                Block128PRead::Full(blk, rest) => {
                  let (tail, tail_len, rem) = b2m16_take_chunk_blocks(rest, block_no + 1);
                  (&(Lists::Node::Cons(blk, tail)), 128 + tail_len, rem) } ,
                Block128PRead::Short(blk, count) => {
                  (&(Lists::Node::Cons(blk, &(Lists::Node::Nil))), count, &(Lists::Node::Nil)) } ,
              } } ,
          } } ,
      }
    }

  fn b2m16_compress_chunk_blocks(h: Digest64, blocks: Lists::List<Block128PRef>,
        t_prev: Field, chunk_len: Field) -> Digest64 {
      let Lists::Node::Cons(blk_ref, tail) = *(blocks);
      match *(tail) {
        Lists::Node::Nil => {
          MmcsV7::b2_compress_p(h, *(blk_ref), chunk_len, 1) } ,
        _ => {
          let t_next = t_prev + 128;
          let h1 = MmcsV7::b2_compress_p(h, *(blk_ref), t_next, 0);
          b2m16_compress_chunk_blocks(h1, tail, t_next, chunk_len) } ,
      }
    }

  fn b2m16_merge_stack(stack: B2M16::CvStack, height: Field, cv: Digest64P) -> B2M16::CvStack {
      match *(stack) {
        B2M16::CvStackNode::Nil => { &(B2M16::CvStackNode::Push(height, cv, stack)) } ,
        B2M16::CvStackNode::Push(top_h, top_cv, rest) => {
          match Fields::is_zero(top_h - height) {
            1 => {
              let merged = MmcsV7::b2_compress_pair(B2M16::node_init_nonroot(), *(top_cv), *(cv));
              b2m16_merge_stack(rest, height + 1, &(merged)) } ,
            _ => { &(B2M16::CvStackNode::Push(height, cv, stack)) } ,
          } } ,
      }
    }

  fn b2m16_fold_stack(stack: B2M16::CvStack, acc: Digest64P) -> Digest64 {
      match *(stack) {
        B2M16::CvStackNode::Nil => { *(acc) } ,
        B2M16::CvStackNode::Push(_h, left_cv, rest) => {
          match *(rest) {
            B2M16::CvStackNode::Nil => {
              MmcsV7::b2_compress_pair(B2M16::node_init_root(), *(left_cv), *(acc)) } ,
            _ => {
              let merged = MmcsV7::b2_compress_pair(B2M16::node_init_nonroot(), *(left_cv), *(acc));
              b2m16_fold_stack(rest, &(merged)) } ,
          } } ,
      }
    }

  fn b2m16_hash_chunks(input: Bytes::Stream, chunk_idx: U64, stack: B2M16::CvStack) -> Digest64 {
      let (blocks, chunk_len, rest) = b2m16_take_chunk_blocks(input, 0);
      let has_more = match *(rest) {
        Lists::Node::Nil => { 0 } ,
        _ => { 1 } ,
      };
      let is_first = UInt64::is_zero(chunk_idx);
      let is_root = is_first * (1 - has_more);
      let len_u64 = UInt64::from_field(chunk_len);
      let h0 = B2M16::leaf_init(chunk_idx, len_u64, is_root);
      let cv = b2m16_compress_chunk_blocks(h0, blocks, 0, chunk_len);
      match has_more {
        0 => {
          match is_first {
            1 => { cv } ,
            _ => { b2m16_fold_stack(stack, &(cv)) } ,
          } } ,
        _ => {
          let stack2 = b2m16_merge_stack(stack, 0, &(cv));
          b2m16_hash_chunks(rest, MmcsV7::u64_wrapping_succ(chunk_idx), stack2) } ,
      }
    }

  fn b2m16_hash_v7(input: Bytes::Stream) -> Digest64 {
      b2m16_hash_chunks(input, UInt64::ZERO, &(B2M16::CvStackNode::Nil))
    }

  fn b2m16_bytes_to_addr_v7(input: Bytes::Stream) -> B2M16::Address64Ref {
      B2M16::digest64_to_addr(b2m16_hash_v7(input))
    }

  -- Stream `input` in 128-byte packed blocks through RFC 7693 `BLAKE2b-512` compression
  -- starting from chaining value `h` and cumulative byte offset `t_prev` (`< 2^32`).
  fn hash_stream_loop(h: Digest64, input: Bytes::Stream, t_prev: Field) -> Digest64 {
      match take_block128_p(input) {
        Block128PRead::Short(blk_ref, cnt) => {
          MmcsV7::b2_compress_p(h, *(blk_ref), t_prev + cnt, 1) } ,
        Block128PRead::Full(blk_ref, rest) => {
          let t_next = t_prev + 128;
          match *(rest) {
            Lists::Node::Nil => {
              MmcsV7::b2_compress_p(h, *(blk_ref), t_next, 1) } ,
            _ => {
              let h1 = MmcsV7::b2_compress_p(h, *(blk_ref), t_next, 0);
              hash_stream_loop(h1, rest, t_next) } ,
          } } ,
      }
    }

  -- Hash an arbitrary `Bytes::Stream` under RFC 7693 `BLAKE2b-512` initial state `init_h`.
  fn hash_stream(init_h: Digest64, input: Bytes::Stream) -> Digest64 {
      match *(input) {
        Lists::Node::Nil => {
          let z: Block128P = [[0, 0]; 16];
          MmcsV7::b2_compress_p(init_h, z, 0, 1) } ,
        _ => {
          hash_stream_loop(init_h, input, 0) } ,
      }
    }

  inline fn zero_digest64() -> Digest64 {
      [UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
       UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO]
    }

  -- Direct packed `WordP` OOD / pinned-round absorption into `V7Ch`, eliminating the
  -- byte-by-byte `round_onto -> b8_onto -> take_word8_p` round-trip while staying 100%
  -- bit-exact with RFC 7693 `BLAKE2b-512` over `next_round || state || flattened_ext5_le`.
  fn ext5_to_wordp5(e: Ext5) -> [WordP; 5] {
      [MmcsV7::u64_to_wordp(Goldilocks::gl_to_bytes(e[0])),
       MmcsV7::u64_to_wordp(Goldilocks::gl_to_bytes(e[1])),
       MmcsV7::u64_to_wordp(Goldilocks::gl_to_bytes(e[2])),
       MmcsV7::u64_to_wordp(Goldilocks::gl_to_bytes(e[3])),
       MmcsV7::u64_to_wordp(Goldilocks::gl_to_bytes(e[4]))]
    }

  fn collect_mat_rows(mat: Lists::List<Lists::List<Ext5>>,
        tail: Lists::List<Lists::List<Ext5>>) -> Lists::List<Lists::List<Ext5>> {
      match (*(mat)) {
        Lists::Node::Nil => { tail } ,
        Lists::Node::Cons(row, rest) => {
          (&(Lists::Node::Cons(row, collect_mat_rows(rest, tail)))) } ,
      }
    }

  fn collect_round_rows(round: ProofDeserializeV7::OpenedRound5,
        tail: Lists::List<Lists::List<Ext5>>) -> Lists::List<Lists::List<Ext5>> {
      match (*(round)) {
        Lists::Node::Nil => { tail } ,
        Lists::Node::Cons(mat, rest) => {
          collect_mat_rows(mat, collect_round_rows(rest, tail)) } ,
      }
    }

  fn ext5_rows_has_more(cur: Lists::List<Ext5>, rows: Lists::List<Lists::List<Ext5>>) -> Field {
      match (*(cur)) {
        Lists::Node::Cons(_e, _rest) => { 1 } ,
        Lists::Node::Nil => {
          match (*(rows)) {
            Lists::Node::Nil => { 0 } ,
            Lists::Node::Cons(r, rrest) => { ext5_rows_has_more(r, rrest) } ,
          } } ,
      }
    }

  fn pop_ext5_p(cur: Lists::List<Ext5>, rows: Lists::List<Lists::List<Ext5>>)
        -> ([WordP; 5], Lists::List<Ext5>, Lists::List<Lists::List<Ext5>>, Field) {
      let z: WordP = [0, 0];
      match (*(cur)) {
        Lists::Node::Cons(e, rest) => {
          (ext5_to_wordp5(e), rest, rows, 1) } ,
        Lists::Node::Nil => {
          match (*(rows)) {
            Lists::Node::Nil => { ([z, z, z, z, z], cur, rows, 0) } ,
            Lists::Node::Cons(r, rrest) => { pop_ext5_p(r, rrest) } ,
          } } ,
      }
    }

  inline fn pop_wordp(ws: Lists::List<WordP>) -> (WordP, Lists::List<WordP>, Field) {
      match (*(ws)) {
        Lists::Node::Nil => { ([0, 0], ws, 0) } ,
        Lists::Node::Cons(w, rest) => { (w, rest, 1) } ,
      }
    }

  fn hash_ext5_tail(h: Digest64, rem: [WordP; 4], rem_len: Field,
        a: [WordP; 5], ok1: Field, b: [WordP; 5], ok2: Field, t_prev: Field) -> Digest64 {
      let tail2 = match ok2 {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          (&(Lists::Node::Cons(b[0], (&(Lists::Node::Cons(b[1], (&(Lists::Node::Cons(b[2],
          (&(Lists::Node::Cons(b[3], (&(Lists::Node::Cons(b[4], (&(Lists::Node::Nil))))))))))))))))) } ,
      };
      let tail1 = match ok1 {
        0 => { tail2 } ,
        _ => {
          (&(Lists::Node::Cons(a[0], (&(Lists::Node::Cons(a[1], (&(Lists::Node::Cons(a[2],
          (&(Lists::Node::Cons(a[3], (&(Lists::Node::Cons(a[4], tail2))))))))))))))) } ,
      };
      let ws = match rem_len {
        0 => { tail1 } ,
        1 => { (&(Lists::Node::Cons(rem[0], tail1))) } ,
        2 => { (&(Lists::Node::Cons(rem[0], (&(Lists::Node::Cons(rem[1], tail1)))))) } ,
        3 => { (&(Lists::Node::Cons(rem[0], (&(Lists::Node::Cons(rem[1], (&(Lists::Node::Cons(rem[2], tail1))))))))) } ,
        _ => { (&(Lists::Node::Cons(rem[0], (&(Lists::Node::Cons(rem[1], (&(Lists::Node::Cons(rem[2], (&(Lists::Node::Cons(rem[3], tail1)))))))))))) } ,
      };
      let (w0, s1, c0) = pop_wordp(ws);
      let (w1, s2, c1) = pop_wordp(s1);
      let (w2, s3, c2) = pop_wordp(s2);
      let (w3, s4, c3) = pop_wordp(s3);
      let (w4, s5, c4) = pop_wordp(s4);
      let (w5, s6, c5) = pop_wordp(s5);
      let (w6, s7, c6) = pop_wordp(s6);
      let (w7, s8, c7) = pop_wordp(s7);
      let (w8, s9, c8) = pop_wordp(s8);
      let (w9, s10, c9) = pop_wordp(s9);
      let (w10, s11, c10) = pop_wordp(s10);
      let (w11, s12, c11) = pop_wordp(s11);
      let (w12, s13, c12) = pop_wordp(s12);
      let (w13, s14, c13) = pop_wordp(s13);
      let (w14, s15, c14) = pop_wordp(s14);
      let (w15, s16, c15) = pop_wordp(s15);
      let Lists::Node::Nil = (*(s16));
      let cnt = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7
              + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15;
      MmcsV7::b2_compress_p(h, [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15],
        t_prev + 8 * cnt, 1)
    }

  fn hash_ext5_loop(h: Digest64, cur: Lists::List<Ext5>, rows: Lists::List<Lists::List<Ext5>>,
        rem: [WordP; 4], rem_len: Field, t_prev: Field) -> Digest64 {
      let z: WordP = [0, 0];
      let z5: [WordP; 5] = [z, z, z, z, z];
      let (a, cur1, rows1, ok1) = pop_ext5_p(cur, rows);
      match ok1 {
        0 => { hash_ext5_tail(h, rem, rem_len, z5, 0, z5, 0, t_prev) } ,
        _ => {
          let (b, cur2, rows2, ok2) = pop_ext5_p(cur1, rows1);
          match ok2 {
            0 => { hash_ext5_tail(h, rem, rem_len, a, 1, z5, 0, t_prev) } ,
            _ => {
              let (c, cur3, rows3, ok3) = pop_ext5_p(cur2, rows2);
              match ok3 {
                0 => { hash_ext5_tail(h, rem, rem_len, a, 1, b, 1, t_prev) } ,
                _ => {
                  let (blk, next_rem, next_rem_len, is_last, t_end, cur_n, rows_n) = match rem_len {
                    0 => {
                      let (d, cur4, rows4, ok4) = pop_ext5_p(cur3, rows3);
                      match ok4 {
                        0 => {
                          ([a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                            c[0], c[1], c[2], c[3], c[4], z],
                           [z, z, z, z], 0, 1, t_prev + 120, cur4, rows4) } ,
                        _ => {
                          ([a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                            c[0], c[1], c[2], c[3], c[4], d[0]],
                           [d[1], d[2], d[3], d[4]], 4, 0, t_prev + 128, cur4, rows4) } ,
                      } } ,
                    1 => {
                      let more = ext5_rows_has_more(cur3, rows3);
                      ([rem[0], a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                        c[0], c[1], c[2], c[3], c[4]],
                       [z, z, z, z], 0, 1 - more, t_prev + 128, cur3, rows3) } ,
                    2 => {
                      ([rem[0], rem[1], a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                        c[0], c[1], c[2], c[3]],
                       [c[4], z, z, z], 1, 0, t_prev + 128, cur3, rows3) } ,
                    3 => {
                      ([rem[0], rem[1], rem[2], a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                        c[0], c[1], c[2]],
                       [c[3], c[4], z, z], 2, 0, t_prev + 128, cur3, rows3) } ,
                    _ => {
                      ([rem[0], rem[1], rem[2], rem[3], a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4],
                        c[0], c[1]],
                       [c[2], c[3], c[4], z], 3, 0, t_prev + 128, cur3, rows3) } ,
                  };
                  let h1 = MmcsV7::b2_compress_p(h, blk, t_end, is_last);
                  match is_last {
                    1 => { h1 } ,
                    _ => { hash_ext5_loop(h1, cur_n, rows_n, next_rem, next_rem_len, t_end) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Observe a list of `Ext5` rows directly into a clean (`dirty == 0`) `V7Ch` and flush.
  -- If the rows contain zero `Ext5` elements, returns `ch` unchanged (matching `ch_observe_stream(ch, Nil)`).
  fn ch_observe_ext5_rows_and_flush(ch: V7Ch, rows: Lists::List<Lists::List<Ext5>>) -> V7Ch {
      let V7Ch::Mk(round, state, pending, dirty, _sqz_ctr, sqz_buf, _sqz_pos) = ch;
      assert_eq!(dirty, 0, "v7 ch_observe_ext5_rows_and_flush requires clean challenger");
      let Lists::Node::Nil = (*(pending));
      let nil_e: Lists::List<Ext5> = (&(Lists::Node::Nil));
      let (a, cur1, rows1, ok1) = pop_ext5_p(nil_e, rows);
      match ok1 {
        0 => { ch } ,
        _ => {
          let next_round = MmcsV7::u64_wrapping_succ(round);
          let st = *(state);
          let nr = MmcsV7::u64_to_wordp(next_round);
          let s0 = MmcsV7::u64_to_wordp(st[0]);
          let s1 = MmcsV7::u64_to_wordp(st[1]);
          let s2 = MmcsV7::u64_to_wordp(st[2]);
          let s3 = MmcsV7::u64_to_wordp(st[3]);
          let s4 = MmcsV7::u64_to_wordp(st[4]);
          let s5 = MmcsV7::u64_to_wordp(st[5]);
          let s6 = MmcsV7::u64_to_wordp(st[6]);
          let s7 = MmcsV7::u64_to_wordp(st[7]);
          let z: WordP = [0, 0];
          let (b, cur2, rows2, ok2) = pop_ext5_p(cur1, rows1);
          let next_state = match ok2 {
            0 => {
              let blk0: Block128P = [nr, s0, s1, s2, s3, s4, s5, s6, s7,
                                     a[0], a[1], a[2], a[3], a[4], z, z];
              MmcsV7::b2_compress_p(TranscriptV7::init_v7_abs_batch(), blk0, 112, 1) } ,
            _ => {
              let blk0: Block128P = [nr, s0, s1, s2, s3, s4, s5, s6, s7,
                                     a[0], a[1], a[2], a[3], a[4], b[0], b[1]];
              let h1 = MmcsV7::b2_compress_p(TranscriptV7::init_v7_abs_batch(), blk0, 128, 0);
              hash_ext5_loop(h1, cur2, rows2, [b[2], b[3], b[4], z], 3, 128) } ,
          };
          V7Ch::Mk(next_round, (&(next_state)), (&(Lists::Node::Nil)), 0, UInt64::ZERO, sqz_buf, 8) } ,
      }
    }

  -- Direct packed absorption of all OOD evaluation rounds in `PcsV7::pcs_fri_verify_v7`.
  fn ch_observe_ood_v7(ch: V7Ch,
        stage1: ProofDeserializeV7::OpenedRound5,
        stage2: ProofDeserializeV7::OpenedRound5,
        q_opened: ProofDeserializeV7::OpenedRound5,
        prep_opt: ProofDeserializeV7::PreprocessedOptV7) -> V7Ch {
      let rows_p = match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => { (&(Lists::Node::Nil)) } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(pr) => {
          collect_round_rows(pr, (&(Lists::Node::Nil))) } ,
      };
      let rows = collect_round_rows(stage1,
        collect_round_rows(stage2,
          collect_round_rows(q_opened, rows_p)));
      ch_observe_ext5_rows_and_flush(ch, rows)
    }

  -- `state_0 = H_abs_bt(0_u64_le || 0^64 || seed)`.
  fn ch_init(seed: Bytes::Stream) -> V7Ch {
      let z = zero_digest64();
      let msg = BatchVerifierV7::b8_onto(UInt64::ZERO, BatchVerifierV7::digest64_onto(z, seed));
      let st0 = hash_stream(TranscriptV7::init_v7_abs_batch(), msg);
      V7Ch::Mk(UInt64::ZERO, (&(st0)), (&(Lists::Node::Nil)), 0, UInt64::ZERO, (&(z)), 8)
    }

  -- Observe a non-empty `Bytes::Stream` into `pending`, clearing any buffered squeeze words.
  fn ch_observe_stream(ch: V7Ch, bytes: Bytes::Stream) -> V7Ch {
      match *(bytes) {
        Lists::Node::Nil => { ch } ,
        _ => {
          let V7Ch::Mk(round, state, pending, _dirty, _sqz_ctr, sqz_buf, _sqz_pos) = ch;
          let next_pending = match *(pending) {
            Lists::Node::Nil => { bytes } ,
            _ => { Lists::concat(pending, bytes) } ,
          };
          V7Ch::Mk(round, state, next_pending, 1, UInt64::ZERO, sqz_buf, 8) } ,
      }
    }

  -- Flush pending observed bytes into the chained state if `dirty == 1`.
  fn ch_flush(ch: V7Ch) -> V7Ch {
      let V7Ch::Mk(round, state, pending, dirty, _sqz_ctr, sqz_buf, _sqz_pos) = ch;
      match dirty {
        0 => { ch } ,
        _ => {
          let next_round = MmcsV7::u64_wrapping_succ(round);
          let msg = BatchVerifierV7::b8_onto(next_round,
            BatchVerifierV7::digest64_onto(*(state), pending));
          let next_state = hash_stream(TranscriptV7::init_v7_abs_batch(), msg);
          V7Ch::Mk(next_round, (&(next_state)), (&(Lists::Node::Nil)), 0, UInt64::ZERO, sqz_buf, 8) } ,
      }
    }

  -- Sample one raw 64-bit word from the counter-mode squeeze stream.
  fn ch_sample_u64(ch: V7Ch) -> (U64, V7Ch) {
      let V7Ch::Mk(round, state, pending, dirty, sqz_ctr, sqz_buf, sqz_pos) = ch_flush(ch);
      match sqz_pos {
        8 => {
          let buf = MmcsV7::b2_squeeze_block(
            TranscriptV7::init_v7_sqz_batch(), round, *(state), sqz_ctr);
          let next_ctr = MmcsV7::u64_wrapping_succ(sqz_ctr);
          (buf[0], V7Ch::Mk(round, state, pending, 0, next_ctr, (&(buf)), 1)) } ,
        _ => {
          let b = *(sqz_buf);
          let w = match sqz_pos {
            0 => { b[0] } ,
            1 => { b[1] } ,
            2 => { b[2] } ,
            3 => { b[3] } ,
            4 => { b[4] } ,
            5 => { b[5] } ,
            6 => { b[6] } ,
            _ => { b[7] } ,
          };
          (w, V7Ch::Mk(round, state, pending, 0, sqz_ctr, sqz_buf, sqz_pos + 1)) } ,
      }
    }

  -- Sample one canonical Goldilocks element (`< p`) by exact rejection sampling.
  fn ch_sample_field(ch: V7Ch) -> (U64, V7Ch) {
      let (raw, ch1) = ch_sample_u64(ch);
      match Goldilocks::gl_lt_p(raw) {
        1 => { (raw, ch1) } ,
        _ => { ch_sample_field(ch1) } ,
      }
    }

  -- Sample one `GoldilocksExt5` challenge, returning both `Ext5` and its 5 raw `U64` limbs.
  fn ch_sample_ext5(ch: V7Ch) -> (Ext5, [U64; 5], V7Ch) {
      let (w0, ch0) = ch_sample_field(ch);
      let (w1, ch1) = ch_sample_field(ch0);
      let (w2, ch2) = ch_sample_field(ch1);
      let (w3, ch3) = ch_sample_field(ch2);
      let (w4, ch4) = ch_sample_field(ch3);
      ([Goldilocks::gl_val(w0), Goldilocks::gl_val(w1), Goldilocks::gl_val(w2),
        Goldilocks::gl_val(w3), Goldilocks::gl_val(w4)],
       [w0, w1, w2, w3, w4], ch4)
    }

  -- Sample the low `n` bits (`n <= 32`) of the next squeezed `U64` word.
  fn ch_sample_bits(ch: V7Ch, n: Field) -> (Lists::List<Field>, V7Ch) {
      let (bytes, ch1) = ch_sample_u64(ch);
      let bits =
        BatchVerifierV7::cons8(MmcsV7::u8_bits(bytes[0]),
        BatchVerifierV7::cons8(MmcsV7::u8_bits(bytes[1]),
        BatchVerifierV7::cons8(MmcsV7::u8_bits(bytes[2]),
        BatchVerifierV7::cons8(MmcsV7::u8_bits(bytes[3]), (&(Lists::Node::Nil))))));
      (BatchVerifierV7::take_bits(bits, n), ch1)
    }

  -- Exact `GrindingChallenger::check_witness` + `pow_witnesses_admissible`:
  -- at `bits == 0`, requires `witness == 0` and leaves `ch` untouched;
  -- at `bits > 0`, observes `witness` and checks low `bits` of `sample_bits(bits)` are zero.
  fn ch_check_witness(ch: V7Ch, witness: U64, bits: Field) -> V7Ch {
      assert_eq!(Goldilocks::gl_lt_p(witness), 1);
      match bits {
        0 => {
          assert_eq!(UInt64::is_zero(witness), 1, "v7 fri: nonzero PoW witness at bits == 0");
          ch } ,
        _ => {
          let ch1 = ch_observe_stream(ch, BatchVerifierV7::b8_onto(witness, (&(Lists::Node::Nil))));
          let (pbits, ch2) = ch_sample_bits(ch1, bits);
          assert_eq!(MmcsMultiV7::bits_to_num(pbits), 0, "v7 fri: invalid PoW witness");
          ch2 } ,
      }
    }

  inline fn ext5_words_onto(ws: [U64; 5], tail: Bytes::Stream) -> Bytes::Stream {
      BatchVerifierV7::b8_onto(ws[0],
        BatchVerifierV7::b8_onto(ws[1],
          BatchVerifierV7::b8_onto(ws[2],
            BatchVerifierV7::b8_onto(ws[3],
              BatchVerifierV7::b8_onto(ws[4], tail)))))
    }

  -- Protocol `v7` pinned batch Fiat-Shamir:
  -- 1. Init challenger from 89-byte `seed_bytes`
  -- 2. Observe shape limbs, prep cap, headers count + headers, messages count + messages
  -- 3. Sample `z0 : Ext5` (NOT absorbed back!)
  -- 4. Observe `pinned` values (if any)
  -- 5. Sample `beta : Ext5`, observe `beta` back; sample `gamma : Ext5`, observe `gamma` back.
  fn pinned_fiat_shamir_v7(
        seed_bytes: Bytes::Stream,
        shape_limbs: Lists::List<U64>,
        prep: ProofDeserializeV7::MerkleCap64,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        messages: Lists::List<ProofDeserializeV7::BatchMessageV7>,
        pinned: ProofDeserializeV7::OpenedRound5) -> (Ext5, Ext5, Ext5, V7Ch) {
      let ch = ch_init(seed_bytes);
      let preamble = BatchVerifierV7::messages_onto(messages, (&(Lists::Node::Nil)));
      let preamble = BatchVerifierV7::headers_onto(headers, preamble);
      let preamble = BatchVerifierV7::count_onto(Lists::length(headers), preamble);
      let preamble = BatchVerifierV7::cap64_onto(prep, preamble);
      let preamble = BatchVerifierV7::limbs_onto(shape_limbs, preamble);
      let ch = ch_observe_stream(ch, preamble);
      let (z0, _z0_ws, ch) = ch_sample_ext5(ch);
      let ch = ch_observe_ext5_rows_and_flush(ch, collect_round_rows(pinned, (&(Lists::Node::Nil))));
      let (beta, beta_ws, ch) = ch_sample_ext5(ch);
      let ch = ch_observe_stream(ch, ext5_words_onto(beta_ws, (&(Lists::Node::Nil))));
      let (gamma, gamma_ws, ch) = ch_sample_ext5(ch);
      let ch = ch_observe_stream(ch, ext5_words_onto(gamma_ws, (&(Lists::Node::Nil))));
      (z0, beta, gamma, ch)
    }

  -- Per-shard Fiat-Shamir forking from the post-gamma batch challenger:
  -- observe `shard_u64 || s2c || accs`, sample `alpha`, observe `qc`, sample `zeta`.
  fn shard_fiat_shamir_v7(
        ch: V7Ch,
        shard: Field,
        s2: ProofDeserializeV7::MerkleCap64,
        q: ProofDeserializeV7::MerkleCap64,
        accs: Lists::List<Ext5>) -> (Ext5, Ext5, V7Ch) {
      let obs1 = BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(shard),
        BatchVerifierV7::cap64_onto(s2, BatchVerifierV7::accs5_onto(accs, (&(Lists::Node::Nil)))));
      let ch1 = ch_observe_stream(ch, obs1);
      let (alpha, _a_ws, ch2) = ch_sample_ext5(ch1);
      let ch3 = ch_observe_stream(ch2, BatchVerifierV7::cap64_onto(q, (&(Lists::Node::Nil))));
      let (zeta, _z_ws, ch4) = ch_sample_ext5(ch3);
      (alpha, zeta, ch4)
    }
}
⟧

end MultiStark.V7

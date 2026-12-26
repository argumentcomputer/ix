import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Full Chained-Absorb / Counter-Squeeze Challenger (`ChallengerV7`)

Exact bit-for-bit Aiur mirror of `multi_stark::p3_adapter::domain_blake2b::Blake2b512V7Challenger`
(batch mode: `V7TranscriptAbsorbBatch` / `V7TranscriptSqueezeBatch`):
- Streaming RFC 7693 `BLAKE2b-512` over arbitrary `Bytes::Stream` (`hash_stream`), handling
  empty, partial, and exact 128-byte-multiple streams identically to `blake2b_simd`.
- Full stateful `V7Ch` (`round, state, pending, dirty, sqz_ctr, sqz_buf, sqz_pos`).
- Canonical Goldilocks (`< p = 2^64 - 2^32 + 1`) rejection sampling for `Ext5`.
- Exact `GrindingChallenger::check_witness` semantics: at `bits == 0` enforces `witness == 0`
  without absorbing or squeezing; at `bits > 0` observes `witness` and checks low `bits` of
  the next squeezed `u64` are zero, leaving `sqz_pos = 1` for subsequent `sample_bits` calls.
- Exact `pinned_fiat_shamir_v7` and `shard_fiat_shamir_v7` matching `System::pinned_batch_challenger`
  and `System::verify_after_challenges_pinned`. -/

namespace MultiStark.V7

def challengerV7 : Aiur.Modules.Program Nat := aiur⟦
module ChallengerV7 {
  type U64 = UInt64::U64;
  type Digest64 = ProofDeserializeV7::Digest64;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type Ext5 = ProofDeserializeV7::Ext5;

  -- `(round, state, pending, dirty, sqz_ctr, sqz_buf, sqz_pos)`
  enum V7Ch {
      Mk(U64, Digest64P, Bytes::Stream, Field, U64, Digest64P, Field)
    }

  -- Stream `input` in 128-byte blocks through RFC 7693 `BLAKE2b-512` compression
  -- starting from chaining value `h` and cumulative byte offset `t_prev` (`< 2^32`).
  fn hash_stream_loop(h: Digest64, input: Bytes::Stream, t_prev: Field) -> Digest64 {
      match B2M16::take_block128(input) {
        B2M16::Block128Read::Short(blk_ref, cnt) => {
          Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_prev + cnt), UInt64::ZERO, 1) } ,
        B2M16::Block128Read::Full(blk_ref, rest) => {
          let t_next = t_prev + 128;
          match *(rest) {
            Lists::Node::Nil => {
              Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_next), UInt64::ZERO, 1) } ,
            _ => {
              let h1 = Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_next), UInt64::ZERO, 0);
              hash_stream_loop(h1, rest, t_next) } ,
          } } ,
      }
    }

  -- Hash an arbitrary `Bytes::Stream` under RFC 7693 `BLAKE2b-512` initial state `init_h`.
  fn hash_stream(init_h: Digest64, input: Bytes::Stream) -> Digest64 {
      match *(input) {
        Lists::Node::Nil => {
          let z: [U64; 16] = [UInt64::ZERO; 16];
          Blake2b512::compress(init_h, z, UInt64::ZERO, UInt64::ZERO, 1) } ,
        _ => {
          hash_stream_loop(init_h, input, 0) } ,
      }
    }

  inline fn zero_digest64() -> Digest64 {
      [UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
       UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO]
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
          let next_round = UInt64::wrapping_succ(round);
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
          let buf = Blake2b512::v7_squeeze_block(
            TranscriptV7::init_v7_sqz_batch(), round, *(state), sqz_ctr);
          let next_ctr = UInt64::wrapping_succ(sqz_ctr);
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
        BatchVerifierV7::cons8(UInt8::bit_decomposition(bytes[0]),
        BatchVerifierV7::cons8(UInt8::bit_decomposition(bytes[1]),
        BatchVerifierV7::cons8(UInt8::bit_decomposition(bytes[2]),
        BatchVerifierV7::cons8(UInt8::bit_decomposition(bytes[3]), (&(Lists::Node::Nil))))));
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
      let pins_bytes = PcsV7::round_onto(pinned, (&(Lists::Node::Nil)));
      let ch = ch_observe_stream(ch, pins_bytes);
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

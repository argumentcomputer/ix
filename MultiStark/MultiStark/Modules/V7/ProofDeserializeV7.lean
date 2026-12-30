import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Proof Deserializer (`ProofDeserializeV7`)

Canonical bincode fixed-int little-endian deserializer for
`BatchProof<GoldilocksBlake2b512V7Config>` (`F9 00` body) from IO channel 0:
- Quintic extension elements `Ext5 = [Field; 5]` (`Fp[X] / (X^5 - 3)`), 40 bytes each,
  checking strict `< p` canonical bounds on every coordinate.
- 64-byte `BLAKE2b-512` digests `Digest64 = [UInt64::U64; 8]` (pointer-boxed `Digest64P`).
- Strict `read_count_bounded_v10` (`b4..b7 == 0`, `< 2^32`) on every count field.
- Mandatory Stage-1 pinning (`pinned : OpenedRound5` always read after shard proofs). -/

namespace MultiStark.V7

def proofDeserializeV7 : Aiur.Modules.Program Nat := aiur⟦
module ProofDeserializeV7 {
  type Ext5 = [Field; 5];

  -- Canonical packed Goldilocks word `[lo32, hi32]` (`0 <= lo32, hi32 < 2^32`, `< p`).
  type U64P = [Field; 2];

  type Digest64 = [UInt64::U64; 8];

  type Digest64P = &Digest64;

  type MerkleCap64 = Lists::List<Digest64P>;

  type OpenedRound5 = Lists::List<Lists::List<Lists::List<Ext5>>>;

  enum CommitmentsV7 {
      Mk(MerkleCap64, MerkleCap64, MerkleCap64)
    }

  enum BatchMultiOpeningV7 {
      Mk(Lists::List<Lists::List<Lists::List<U64P>>>, Lists::List<Digest64P>)
    }

  enum CommitPhaseMultiStepV7 {
      Mk(UInt8::U8, Lists::List<Lists::List<Ext5>>, Lists::List<Digest64P>)
    }

  enum FriProofV7 {
      Mk(Lists::List<MerkleCap64>, Lists::List<UInt64::U64>, Lists::List<BatchMultiOpeningV7>,
         Lists::List<CommitPhaseMultiStepV7>, Lists::List<Ext5>, UInt64::U64)
    }

  enum PreprocessedOptV7 {
      NoPreprocessed,
      SomePreprocessed(OpenedRound5)
    }

  enum ProofV7 {
      Mk(
        Lists::List<Field>,
        CommitmentsV7,
        Lists::List<Ext5>,
        Lists::List<UInt8::U8>,
        FriProofV7,
        OpenedRound5,
        PreprocessedOptV7,
        OpenedRound5,
        OpenedRound5
      )
    }

  enum ShardHeaderV7 {
      Mk(Lists::List<Field>, MerkleCap64, Lists::List<UInt8::U8>, Lists::List<Lists::List<UInt64::U64>>)
    }

  enum BatchMessageV7 {
      Mk(Lists::List<UInt64::U64>, UInt64::U64)
    }

  -- Protocol `v7` always pins stage 1: headers, messages, shard proofs, and `pinned` at `z0`.
  enum BatchV7 {
      Mk(Lists::List<ShardHeaderV7>, Lists::List<BatchMessageV7>, Lists::List<ProofV7>, OpenedRound5)
    }

  fn read_u8(stream: Bytes::Stream) -> (UInt8::U8, Bytes::Stream) {
      match (*(stream)) {
        Lists::Node::Cons(byte, rest) => {  (byte, rest) } ,
      }
    }

  fn read_u64(stream: Bytes::Stream) -> (UInt64::U64, Bytes::Stream) {
      let (b0, s0) = read_u8(stream);
      let (b1, s1) = read_u8(s0);
      let (b2, s2) = read_u8(s1);
      let (b3, s3) = read_u8(s2);
      let (b4, s4) = read_u8(s3);
      let (b5, s5) = read_u8(s4);
      let (b6, s6) = read_u8(s5);
      let (b7, s7) = read_u8(s6);
      ([b0, b1, b2, b3, b4, b5, b6, b7], s7)
    }

  -- Strict `read_count_bounded_v10`: requires high 4 bytes strictly zero (`count < 2^32`).
  fn read_count(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (w, s) = read_u64(stream);
      assert_eq!(UInt8::to_field(w[4]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[5]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[6]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[7]), 0, "v7: count exceeds 2^32 - 1");
      (UInt8::to_field(w[0]) + 256 * UInt8::to_field(w[1])
        + 65536 * UInt8::to_field(w[2]) + 16777216 * UInt8::to_field(w[3]), s)
    }

  inline fn limb_to_field(b: UInt64::U64) -> Goldilocks::Goldilocks {
      Goldilocks::gl_val(b)
    }

  inline fn gl_lt_p_packed(lo: Field, hi: Field) -> Field {
      1 - Fields::is_zero(hi - 4294967295) * (1 - Fields::is_zero(lo))
    }

  inline fn u64p_to_field(w: U64P) -> Goldilocks::Goldilocks {
      w[0] + 4294967296 * w[1]
    }

  fn read_u8_at(i: Field) -> (UInt8::U8, Field) {
      let [b] = hint::<[Field; 1]>("stark.io.read1", (0, i));
      (MmcsV7::u8_from_field(b), i + 1)
    }

  inline fn read_u64_at(i: Field) -> (UInt64::U64, Field) {
      let [b0, b1, b2, b3, b4, b5, b6, b7] = hint::<[Field; 8]>("stark.io.read8", (0, i));
      let (c0, c1) = UInt8::from_fields(b0, b1);
      let (c2, c3) = UInt8::from_fields(b2, b3);
      let (c4, c5) = UInt8::from_fields(b4, b5);
      let (c6, c7) = UInt8::from_fields(b6, b7);
      ([c0, c1, c2, c3, c4, c5, c6, c7], i + 8)
    }

  inline fn read_u64p_at(i: Field) -> (U64P, Field) {
      let [b0, b1, b2, b3, b4, b5, b6, b7] = hint::<[Field; 8]>("stark.io.read8", (0, i));
      let (c0, c1) = UInt8::from_fields(b0, b1);
      let (c2, c3) = UInt8::from_fields(b2, b3);
      let (c4, c5) = UInt8::from_fields(b4, b5);
      let (c6, c7) = UInt8::from_fields(b6, b7);
      let lo = UInt8::to_field(c0) + 256 * UInt8::to_field(c1)
        + 65536 * UInt8::to_field(c2) + 16777216 * UInt8::to_field(c3);
      let hi = UInt8::to_field(c4) + 256 * UInt8::to_field(c5)
        + 65536 * UInt8::to_field(c6) + 16777216 * UInt8::to_field(c7);
      assert_eq!(gl_lt_p_packed(lo, hi), 1);
      ([lo, hi], i + 8)
    }

  -- Strict `read_count_bounded_v10` at IO channel 0 offset `i`.
  fn read_count_at(i: Field) -> (Field, Field) {
      let (w, j) = read_u64_at(i);
      assert_eq!(UInt8::to_field(w[4]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[5]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[6]), 0, "v7: count exceeds 2^32 - 1");
      assert_eq!(UInt8::to_field(w[7]), 0, "v7: count exceeds 2^32 - 1");
      (UInt8::to_field(w[0]) + 256 * UInt8::to_field(w[1])
        + 65536 * UInt8::to_field(w[2]) + 16777216 * UInt8::to_field(w[3]), j)
    }

  inline fn read_ext5_at(i: Field) -> (Ext5, Field) {
      let (a0, j0) = read_u64_at(i);
      let (a1, j1) = read_u64_at(j0);
      let (a2, j2) = read_u64_at(j1);
      let (a3, j3) = read_u64_at(j2);
      let (a4, j4) = read_u64_at(j3);
      assert_eq!(Goldilocks::gl_lt_p(a0), 1);
      assert_eq!(Goldilocks::gl_lt_p(a1), 1);
      assert_eq!(Goldilocks::gl_lt_p(a2), 1);
      assert_eq!(Goldilocks::gl_lt_p(a3), 1);
      assert_eq!(Goldilocks::gl_lt_p(a4), 1);
      ([Goldilocks::gl_val(a0), Goldilocks::gl_val(a1), Goldilocks::gl_val(a2),
        Goldilocks::gl_val(a3), Goldilocks::gl_val(a4)], j4)
    }

  inline fn read_digest64_at(i: Field) -> (Digest64, Field) {
      let (w0, j0) = read_u64_at(i);
      let (w1, j1) = read_u64_at(j0);
      let (w2, j2) = read_u64_at(j1);
      let (w3, j3) = read_u64_at(j2);
      let (w4, j4) = read_u64_at(j3);
      let (w5, j5) = read_u64_at(j4);
      let (w6, j6) = read_u64_at(j5);
      let (w7, j7) = read_u64_at(j6);
      ([w0, w1, w2, w3, w4, w5, w6, w7], j7)
    }

  inline fn read_u8_vec(i: Field) -> (Lists::List<UInt8::U8>, Field) {
      let (n, j) = read_count_at(i);
      read_u8_vec_n(j, n)
    }

  fn read_u8_vec_n(i: Field, n: Field) -> (Lists::List<UInt8::U8>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_u8_at(i);
          let (rest, j2) = read_u8_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_u64_vec(i: Field) -> (Lists::List<UInt64::U64>, Field) {
      let (n, j) = read_count_at(i);
      read_u64_vec_n(j, n)
    }

  fn read_u64_vec_n(i: Field, n: Field) -> (Lists::List<UInt64::U64>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        1 => {
          let (x0, j0) = read_u64_at(i);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Nil))))), j0) } ,
        2 => {
          let (x0, j0) = read_u64_at(i);
          let (x1, j1) = read_u64_at(j0);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Nil)))))))), j1) } ,
        3 => {
          let (x0, j0) = read_u64_at(i);
          let (x1, j1) = read_u64_at(j0);
          let (x2, j2) = read_u64_at(j1);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Cons(x2, (&(Lists::Node::Nil))))))))))), j2) } ,
        _ => {
          let (x0, j0) = read_u64_at(i);
          let (x1, j1) = read_u64_at(j0);
          let (x2, j2) = read_u64_at(j1);
          let (x3, j3) = read_u64_at(j2);
          let (rest, j4) = read_u64_vec_n(j3, n - 4);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Cons(x2, (&(Lists::Node::Cons(x3, rest)))))))))))), j4) } ,
      }
    }

  fn read_ext5_vec(i: Field) -> (Lists::List<Ext5>, Field) {
      let (n, j) = read_count_at(i);
      read_ext5_vec_n(j, n)
    }

  fn read_ext5_vec_n(i: Field, n: Field) -> (Lists::List<Ext5>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext5_at(i);
          let (rest, j2) = read_ext5_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_digest64_vec_at(i: Field) -> (Lists::List<Digest64P>, Field) {
      let (n, j) = read_count_at(i);
      read_digest64_vec_at_n(j, n)
    }

  fn read_digest64_vec_at_n(i: Field, n: Field) -> (Lists::List<Digest64P>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_digest64_at(i);
          let (rest, j2) = read_digest64_vec_at_n(j, n - 1);
          ((&(Lists::Node::Cons((&(x)), rest))), j2) } ,
      }
    }

  inline fn read_u64_vec_vec(i: Field) -> (Lists::List<Lists::List<UInt64::U64>>, Field) {
      let (n, j) = read_count_at(i);
      read_u64_vec_vec_n(j, n)
    }

  fn read_u64_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<UInt64::U64>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_u64_vec(i);
          let (rest, j2) = read_u64_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_u64_vec_vec_vec(i: Field) -> (Lists::List<Lists::List<Lists::List<UInt64::U64>>>, Field) {
      let (n, j) = read_count_at(i);
      read_u64_vec_vec_vec_n(j, n)
    }

  fn read_u64_vec_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<Lists::List<UInt64::U64>>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_u64_vec_vec(i);
          let (rest, j2) = read_u64_vec_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_ext5_vec_vec(i: Field) -> (Lists::List<Lists::List<Ext5>>, Field) {
      let (n, j) = read_count_at(i);
      read_ext5_vec_vec_n(j, n)
    }

  fn read_ext5_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<Ext5>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext5_vec(i);
          let (rest, j2) = read_ext5_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_opened_round(i: Field) -> (OpenedRound5, Field) {
      let (n, j) = read_count_at(i);
      read_opened_round_n(j, n)
    }

  fn read_opened_round_n(i: Field, n: Field) -> (OpenedRound5, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext5_vec_vec(i);
          let (rest, j2) = read_opened_round_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_merkle_cap_at(i: Field) -> (MerkleCap64, Field) {
      let (n, j0) = read_count_at(i);
      assert_eq!(n, 1);
      let (x, j1) = read_digest64_at(j0);
      ((&(Lists::Node::Cons((&(x)), (&(Lists::Node::Nil))))), j1)
    }

  inline fn read_merkle_cap_vec(i: Field) -> (Lists::List<MerkleCap64>, Field) {
      let (n, j) = read_count_at(i);
      read_merkle_cap_vec_n(j, n)
    }

  fn read_merkle_cap_vec_n(i: Field, n: Field) -> (Lists::List<MerkleCap64>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_merkle_cap_at(i);
          let (rest, j2) = read_merkle_cap_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_commitments(i: Field) -> (CommitmentsV7, Field) {
      let (stage_1_trace, j0) = read_merkle_cap_at(i);
      let (stage_2_trace, j1) = read_merkle_cap_at(j0);
      let (quotient_chunks, j2) = read_merkle_cap_at(j1);
      (CommitmentsV7::Mk(stage_1_trace, stage_2_trace, quotient_chunks), j2)
    }

  fn read_u64p_vec(i: Field) -> (Lists::List<U64P>, Field) {
      let (n, j) = read_count_at(i);
      read_u64p_vec_n(j, n)
    }

  fn read_u64p_vec_n(i: Field, n: Field) -> (Lists::List<U64P>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        1 => {
          let (x0, j0) = read_u64p_at(i);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Nil))))), j0) } ,
        2 => {
          let (x0, j0) = read_u64p_at(i);
          let (x1, j1) = read_u64p_at(j0);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Nil)))))))), j1) } ,
        3 => {
          let (x0, j0) = read_u64p_at(i);
          let (x1, j1) = read_u64p_at(j0);
          let (x2, j2) = read_u64p_at(j1);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Cons(x2, (&(Lists::Node::Nil))))))))))), j2) } ,
        _ => {
          let (x0, j0) = read_u64p_at(i);
          let (x1, j1) = read_u64p_at(j0);
          let (x2, j2) = read_u64p_at(j1);
          let (x3, j3) = read_u64p_at(j2);
          let (rest, j4) = read_u64p_vec_n(j3, n - 4);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, (&(Lists::Node::Cons(x2, (&(Lists::Node::Cons(x3, rest)))))))))))), j4) } ,
      }
    }

  inline fn read_u64p_vec_vec(i: Field) -> (Lists::List<Lists::List<U64P>>, Field) {
      let (n, j) = read_count_at(i);
      read_u64p_vec_vec_n(j, n)
    }

  fn read_u64p_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<U64P>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_u64p_vec(i);
          let (rest, j2) = read_u64p_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_u64p_vec_vec_vec(i: Field) -> (Lists::List<Lists::List<Lists::List<U64P>>>, Field) {
      let (n, j) = read_count_at(i);
      read_u64p_vec_vec_vec_n(j, n)
    }

  fn read_u64p_vec_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<Lists::List<U64P>>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_u64p_vec_vec(i);
          let (rest, j2) = read_u64p_vec_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_batch_opening(i: Field) -> (BatchMultiOpeningV7, Field) {
      let (opened_values, j0) = read_u64p_vec_vec_vec(i);
      let (opening_proof, j1) = read_digest64_vec_at(j0);
      (BatchMultiOpeningV7::Mk(opened_values, opening_proof), j1)
    }

  inline fn read_batch_opening_vec(i: Field) -> (Lists::List<BatchMultiOpeningV7>, Field) {
      let (n, j) = read_count_at(i);
      read_batch_opening_vec_n(j, n)
    }

  fn read_batch_opening_vec_n(i: Field, n: Field) -> (Lists::List<BatchMultiOpeningV7>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_batch_opening(i);
          let (rest, j2) = read_batch_opening_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_commit_phase_step(i: Field) -> (CommitPhaseMultiStepV7, Field) {
      let (log_arity, j0) = read_u8_at(i);
      let (sibling_values, j1) = read_ext5_vec_vec(j0);
      let (opening_proof, j2) = read_digest64_vec_at(j1);
      (CommitPhaseMultiStepV7::Mk(log_arity, sibling_values, opening_proof), j2)
    }

  inline fn read_commit_phase_step_vec(i: Field) -> (Lists::List<CommitPhaseMultiStepV7>, Field) {
      let (n, j) = read_count_at(i);
      read_commit_phase_step_vec_n(j, n)
    }

  fn read_commit_phase_step_vec_n(i: Field, n: Field) -> (Lists::List<CommitPhaseMultiStepV7>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_commit_phase_step(i);
          let (rest, j2) = read_commit_phase_step_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_fri_proof(i: Field) -> (FriProofV7, Field) {
      let (commit_phase_commits, j0) = read_merkle_cap_vec(i);
      let (commit_pow_witnesses, j1) = read_u64_vec(j0);
      let (input_openings, j2) = read_batch_opening_vec(j1);
      let (commit_phase_openings, j3) = read_commit_phase_step_vec(j2);
      let (final_poly, j4) = read_ext5_vec(j3);
      let (query_pow_witness, j5) = read_u64_at(j4);
      (FriProofV7::Mk(commit_phase_commits, commit_pow_witnesses, input_openings,
                      commit_phase_openings, final_poly, query_pow_witness), j5)
    }

  inline fn read_active(i: Field) -> (Lists::List<Field>, Field) {
      let (n, j) = read_count_at(i);
      read_active_n(j, n)
    }

  fn read_active_n(i: Field, n: Field) -> (Lists::List<Field>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (b, j) = read_u8_at(i);
          let (rest, j2) = read_active_n(j, n - 1);
          ((&(Lists::Node::Cons(UInt8::to_field(b), rest))), j2) } ,
      }
    }

  fn read_preprocessed(i: Field) -> (PreprocessedOptV7, Field) {
      let (tag, j) = read_u8_at(i);
      match UInt8::to_field(tag) {
        0 => {  (PreprocessedOptV7::NoPreprocessed, j) } ,
        1 => {
          let (r, j2) = read_opened_round(j);
          (PreprocessedOptV7::SomePreprocessed(r), j2) } ,
      }
    }

  fn read_proof(i: Field) -> (ProofV7, Field) {
      let (active, ja) = read_active(i);
      let (commitments, j0) = read_commitments(ja);
      let (intermediate_accumulators, j1) = read_ext5_vec(j0);
      let (log_degrees, j2) = read_u8_vec(j1);
      let (opening_proof, j3) = read_fri_proof(j2);
      let (quotient_opened_values, j4) = read_opened_round(j3);
      let (preprocessed_opened_values, j5) = read_preprocessed(j4);
      let (stage_1_opened_values, j6) = read_opened_round(j5);
      let (stage_2_opened_values, j7) = read_opened_round(j6);
      (ProofV7::Mk(active, commitments, intermediate_accumulators, log_degrees,
                   opening_proof, quotient_opened_values, preprocessed_opened_values,
                   stage_1_opened_values, stage_2_opened_values), j7)
    }

  fn assert_u64_list_lt_p(xs: Lists::List<UInt64::U64>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(x, rest) => {
          assert_eq!(Goldilocks::gl_lt_p(x), 1);
          assert_u64_list_lt_p(rest) } ,
      }
    }

  fn assert_u64_list_list_lt_p(xss: Lists::List<Lists::List<UInt64::U64>>) -> Field {
      match (*(xss)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(xs, rest) => {
          assert_eq!(assert_u64_list_lt_p(xs), 1);
          assert_u64_list_list_lt_p(rest) } ,
      }
    }

  inline fn read_header(i: Field) -> (ShardHeaderV7, Field) {
      let (active, j0) = read_active(i);
      let (stage_1, j1) = read_merkle_cap_at(j0);
      let (log_degrees, j2) = read_u8_vec(j1);
      let (claims, j3) = read_u64_vec_vec(j2);
      assert_eq!(assert_u64_list_list_lt_p(claims), 1);
      (ShardHeaderV7::Mk(active, stage_1, log_degrees, claims), j3)
    }

  inline fn read_header_vec(i: Field) -> (Lists::List<ShardHeaderV7>, Field) {
      let (n, j) = read_count_at(i);
      read_header_vec_n(j, n)
    }

  fn read_header_vec_n(i: Field, n: Field) -> (Lists::List<ShardHeaderV7>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_header(i);
          let (rest, j2) = read_header_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_message(i: Field) -> (BatchMessageV7, Field) {
      let (args, j0) = read_u64_vec(i);
      assert_eq!(assert_u64_list_lt_p(args), 1);
      let (multiplicity, j1) = read_u64_at(j0);
      assert_eq!(Goldilocks::gl_lt_p(multiplicity), 1);
      (BatchMessageV7::Mk(args, multiplicity), j1)
    }

  inline fn read_message_vec(i: Field) -> (Lists::List<BatchMessageV7>, Field) {
      let (n, j) = read_count_at(i);
      read_message_vec_n(j, n)
    }

  fn read_message_vec_n(i: Field, n: Field) -> (Lists::List<BatchMessageV7>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_message(i);
          let (rest, j2) = read_message_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_proof_vec(i: Field) -> (Lists::List<ProofV7>, Field) {
      let (n, j) = read_count_at(i);
      read_proof_vec_n(j, n)
    }

  fn read_proof_vec_n(i: Field, n: Field) -> (Lists::List<ProofV7>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_proof(i);
          let (rest, j2) = read_proof_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  -- Protocol `v7` always requires stage-1 pinning (`pinned` follows `proofs`).
  inline fn read_batch(i: Field) -> (BatchV7, Field) {
      let (headers, j0) = read_header_vec(i);
      let (messages, j1) = read_message_vec(j0);
      let (proofs, j2) = read_proof_vec(j1);
      let (pinned, j3) = read_opened_round(j2);
      (BatchV7::Mk(headers, messages, proofs, pinned), j3)
    }
}
⟧

end MultiStark.V7

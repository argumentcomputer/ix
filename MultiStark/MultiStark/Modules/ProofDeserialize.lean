import Aiur.Modules.Frontend

/-! # MultiStark module `ProofDeserialize`

Reading multi-stark proofs.

Formal Aiur source, written as Lean syntax (`aiur⟦ … ⟧`). `MultiStark.recursionSource`
and `MultiStark.aggregateSource` (`MultiStark/MultiStark/Program.lean`) compose the modules. -/

namespace MultiStark.Source

def proofDeserialize : Aiur.Modules.Program Nat := aiur⟦
module ProofDeserialize {
  type Ext = Goldilocks::ExtGoldilocks;

  type Digest = [UInt64::U64; 4];

  type DigestP = &Digest;

  type MerkleCap = Lists::List<DigestP>;

  type OpenedRound = Lists::List<Lists::List<Lists::List<Ext>>>;

  enum Commitments {
      Mk(MerkleCap, MerkleCap, MerkleCap)
    }

  enum BatchMultiOpening {
      Mk(Lists::List<Lists::List<Lists::List<UInt64::U64>>>, Lists::List<DigestP>)
    }

  enum CommitPhaseMultiStep {
      Mk(UInt8::U8, Lists::List<Lists::List<Ext>>, Lists::List<DigestP>)
    }

  enum BatchOpening { Mk(Lists::List<Lists::List<UInt64::U64>>) }

  enum CommitPhaseProofStep { Mk(UInt8::U8, Lists::List<Ext>) }

  enum QueryProof { Mk(Lists::List<BatchOpening>, Lists::List<CommitPhaseProofStep>) }

  enum FriProof {
      Mk(Lists::List<MerkleCap>, Lists::List<UInt64::U64>, Lists::List<BatchMultiOpening>,
         Lists::List<CommitPhaseMultiStep>, Lists::List<Ext>, UInt64::U64)
    }

  enum PreprocessedOpt {
      NoPreprocessed,
      SomePreprocessed(OpenedRound)
    }

  enum Proof {
      Mk(
        Lists::List<Field>,
        Commitments,
        Lists::List<Ext>,
        Lists::List<UInt8::U8>,
        FriProof,
        OpenedRound,
        PreprocessedOpt,
        OpenedRound,
        OpenedRound
      )
    }

  enum ShardHeader {
      Mk(Lists::List<Field>, MerkleCap, Lists::List<UInt8::U8>, Lists::List<Lists::List<UInt64::U64>>)
    }

  enum BatchMessage {
      Mk(Lists::List<UInt64::U64>, UInt64::U64)
    }

  -- The headers, the messages, the shard proofs and, under stage-1 pinning,
  -- the claimed values at `z₀` (by shard, active circuit and column: fixed
  -- columns, if any, then main columns; empty without pinning).
  enum Batch {
      Mk(Lists::List<ShardHeader>, Lists::List<BatchMessage>, Lists::List<Proof>, OpenedRound)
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

  fn read_count(stream: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (val, s) = read_u64(stream);
      (UInt64::to_field(val), s)
    }

  inline fn limb_to_field(b: UInt64::U64) -> Goldilocks::Goldilocks {
      Goldilocks::gl_val(b)
    }

  fn read_u8_at(i: Field) -> (UInt8::U8, Field) {
      let [b] = hint::<[Field; 1]>("stark.io.read1", (0, i));
      (UInt8::from_field(b), i + 1)
    }

  inline fn read_u64_at(i: Field) -> (UInt64::U64, Field) {
      let [b0, b1, b2, b3, b4, b5, b6, b7] = hint::<[Field; 8]>("stark.io.read8", (0, i));
      let (c0, c1) = UInt8::from_fields(b0, b1);
      let (c2, c3) = UInt8::from_fields(b2, b3);
      let (c4, c5) = UInt8::from_fields(b4, b5);
      let (c6, c7) = UInt8::from_fields(b6, b7);
      ([c0, c1, c2, c3, c4, c5, c6, c7], i + 8)
    }

  fn read_count_at(i: Field) -> (Field, Field) {
      let (val, j) = read_u64_at(i);
      (UInt64::to_field(val), j)
    }

  inline fn read_ext_at(i: Field) -> (Ext, Field) {
      let (a, j0) = read_u64_at(i);
      let (b, j1) = read_u64_at(j0);
      let (c, j2) = read_u64_at(j1);
      assert_eq!(Goldilocks::gl_lt_p(a), 1);
      assert_eq!(Goldilocks::gl_lt_p(b), 1);
      assert_eq!(Goldilocks::gl_lt_p(c), 1);
      ([Goldilocks::gl_val(a), Goldilocks::gl_val(b), Goldilocks::gl_val(c)], j2)
    }

  inline fn read_digest_at(i: Field) -> (Digest, Field) {
      let (a, j0) = read_u64_at(i);
      let (b, j1) = read_u64_at(j0);
      let (c, j2) = read_u64_at(j1);
      let (d, j3) = read_u64_at(j2);
      ([a, b, c, d], j3)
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
          let (x, j) = read_u64_at(i);
          ((&(Lists::Node::Cons(x, (&(Lists::Node::Nil))))), j) } ,
        _ => {
          let (x0, j0) = read_u64_at(i);
          let (x1, j1) = read_u64_at(j0);
          let (rest, j2) = read_u64_vec_n(j1, n - 2);
          ((&(Lists::Node::Cons(x0, (&(Lists::Node::Cons(x1, rest)))))), j2) } ,
      }
    }

  fn read_ext_vec(i: Field) -> (Lists::List<Ext>, Field) {
      let (n, j) = read_count_at(i);
      read_ext_vec_n(j, n)
    }

  fn read_ext_vec_n(i: Field, n: Field) -> (Lists::List<Ext>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext_at(i);
          let (rest, j2) = read_ext_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_digest_vec_at(i: Field) -> (Lists::List<DigestP>, Field) {
      let (n, j) = read_count_at(i);
      read_digest_vec_at_n(j, n)
    }

  fn read_digest_vec_at_n(i: Field, n: Field) -> (Lists::List<DigestP>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_digest_at(i);
          let (rest, j2) = read_digest_vec_at_n(j, n - 1);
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

  fn read_ext_vec_vec(i: Field) -> (Lists::List<Lists::List<Ext>>, Field) {
      let (n, j) = read_count_at(i);
      read_ext_vec_vec_n(j, n)
    }

  fn read_ext_vec_vec_n(i: Field, n: Field) -> (Lists::List<Lists::List<Ext>>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext_vec(i);
          let (rest, j2) = read_ext_vec_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn read_opened_round(i: Field) -> (OpenedRound, Field) {
      let (n, j) = read_count_at(i);
      read_opened_round_n(j, n)
    }

  fn read_opened_round_n(i: Field, n: Field) -> (OpenedRound, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_ext_vec_vec(i);
          let (rest, j2) = read_opened_round_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_merkle_cap_at(i: Field) -> (MerkleCap, Field) {
      let (n, j0) = read_count_at(i);
      assert_eq!(n, 1);
      let (x, j1) = read_digest_at(j0);
      ((&(Lists::Node::Cons((&(x)), (&(Lists::Node::Nil))))), j1)
    }

  inline fn read_merkle_cap_vec(i: Field) -> (Lists::List<MerkleCap>, Field) {
      let (n, j) = read_count_at(i);
      read_merkle_cap_vec_n(j, n)
    }

  fn read_merkle_cap_vec_n(i: Field, n: Field) -> (Lists::List<MerkleCap>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_merkle_cap_at(i);
          let (rest, j2) = read_merkle_cap_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_commitments(i: Field) -> (Commitments, Field) {
      let (stage_1_trace, j0) = read_merkle_cap_at(i);
      let (stage_2_trace, j1) = read_merkle_cap_at(j0);
      let (quotient_chunks, j2) = read_merkle_cap_at(j1);
      (Commitments::Mk(stage_1_trace, stage_2_trace, quotient_chunks), j2)
    }

  inline fn read_batch_opening(i: Field) -> (BatchMultiOpening, Field) {
      let (opened_values, j0) = read_u64_vec_vec_vec(i);
      let (opening_proof, j1) = read_digest_vec_at(j0);
      (BatchMultiOpening::Mk(opened_values, opening_proof), j1)
    }

  inline fn read_batch_opening_vec(i: Field) -> (Lists::List<BatchMultiOpening>, Field) {
      let (n, j) = read_count_at(i);
      read_batch_opening_vec_n(j, n)
    }

  fn read_batch_opening_vec_n(i: Field, n: Field) -> (Lists::List<BatchMultiOpening>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_batch_opening(i);
          let (rest, j2) = read_batch_opening_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_commit_phase_step(i: Field) -> (CommitPhaseMultiStep, Field) {
      let (log_arity, j0) = read_u8_at(i);
      let (sibling_values, j1) = read_ext_vec_vec(j0);
      let (opening_proof, j2) = read_digest_vec_at(j1);
      (CommitPhaseMultiStep::Mk(log_arity, sibling_values, opening_proof), j2)
    }

  inline fn read_commit_phase_step_vec(i: Field) -> (Lists::List<CommitPhaseMultiStep>, Field) {
      let (n, j) = read_count_at(i);
      read_commit_phase_step_vec_n(j, n)
    }

  fn read_commit_phase_step_vec_n(i: Field, n: Field) -> (Lists::List<CommitPhaseMultiStep>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_commit_phase_step(i);
          let (rest, j2) = read_commit_phase_step_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_fri_proof(i: Field) -> (FriProof, Field) {
      let (commit_phase_commits, j0) = read_merkle_cap_vec(i);
      let (commit_pow_witnesses, j1) = read_u64_vec(j0);
      let (input_openings, j2) = read_batch_opening_vec(j1);
      let (commit_phase_openings, j3) = read_commit_phase_step_vec(j2);
      let (final_poly, j4) = read_ext_vec(j3);
      let (query_pow_witness, j5) = read_u64_at(j4);
      (FriProof::Mk(commit_phase_commits, commit_pow_witnesses, input_openings,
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

  fn read_preprocessed(i: Field) -> (PreprocessedOpt, Field) {
      let (tag, j) = read_u8_at(i);
      match UInt8::to_field(tag) {
        0 => {  (PreprocessedOpt::NoPreprocessed, j) } ,
        1 => {
          let (r, j2) = read_opened_round(j);
          (PreprocessedOpt::SomePreprocessed(r), j2) } ,
      }
    }

  fn read_proof(i: Field) -> (Proof, Field) {
      let (active, ja) = read_active(i);
      let (commitments, j0) = read_commitments(ja);
      let (intermediate_accumulators, j1) = read_ext_vec(j0);
      let (log_degrees, j2) = read_u8_vec(j1);
      let (opening_proof, j3) = read_fri_proof(j2);
      let (quotient_opened_values, j4) = read_opened_round(j3);
      let (preprocessed_opened_values, j5) = read_preprocessed(j4);
      let (stage_1_opened_values, j6) = read_opened_round(j5);
      let (stage_2_opened_values, j7) = read_opened_round(j6);
      (Proof::Mk(active, commitments, intermediate_accumulators, log_degrees,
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

  inline fn read_header(i: Field) -> (ShardHeader, Field) {
      let (active, j0) = read_active(i);
      let (stage_1, j1) = read_merkle_cap_at(j0);
      let (log_degrees, j2) = read_u8_vec(j1);
      let (claims, j3) = read_u64_vec_vec(j2);
      assert_eq!(assert_u64_list_list_lt_p(claims), 1);
      (ShardHeader::Mk(active, stage_1, log_degrees, claims), j3)
    }

  inline fn read_header_vec(i: Field) -> (Lists::List<ShardHeader>, Field) {
      let (n, j) = read_count_at(i);
      read_header_vec_n(j, n)
    }

  fn read_header_vec_n(i: Field, n: Field) -> (Lists::List<ShardHeader>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_header(i);
          let (rest, j2) = read_header_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_message(i: Field) -> (BatchMessage, Field) {
      let (args, j0) = read_u64_vec(i);
      assert_eq!(assert_u64_list_lt_p(args), 1);
      let (multiplicity, j1) = read_u64_at(j0);
      assert_eq!(Goldilocks::gl_lt_p(multiplicity), 1);
      (BatchMessage::Mk(args, multiplicity), j1)
    }

  inline fn read_message_vec(i: Field) -> (Lists::List<BatchMessage>, Field) {
      let (n, j) = read_count_at(i);
      read_message_vec_n(j, n)
    }

  fn read_message_vec_n(i: Field, n: Field) -> (Lists::List<BatchMessage>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_message(i);
          let (rest, j2) = read_message_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  inline fn read_proof_vec(i: Field) -> (Lists::List<Proof>, Field) {
      let (n, j) = read_count_at(i);
      read_proof_vec_n(j, n)
    }

  fn read_proof_vec_n(i: Field, n: Field) -> (Lists::List<Proof>, Field) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_proof(i);
          let (rest, j2) = read_proof_vec_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  -- `pinning` is the key's stage-1 pinning flag: under pinning the claimed
  -- values at `z₀` follow the shard proofs.
  inline fn read_batch(i: Field, pinning: Field) -> (Batch, Field) {
      let (headers, j0) = read_header_vec(i);
      let (messages, j1) = read_message_vec(j0);
      let (proofs, j2) = read_proof_vec(j1);
      let (pinned, j3) = match pinning {
        0 => {  ((&(Lists::Node::Nil)), j2) } ,
        1 => {  read_opened_round(j2) } ,
      };
      (Batch::Mk(headers, messages, proofs, pinned), j3)
    }
}
⟧

end MultiStark.Source

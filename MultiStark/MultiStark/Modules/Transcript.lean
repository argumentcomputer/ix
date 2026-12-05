import Aiur.Modules.Frontend

/-! # MultiStark module `Transcript`

The Protocol `v6` domain-separated BLAKE3 Fiat-Shamir transcript over $\mathbb{F}_{p^3}$.

Formal Aiur source, written as Lean syntax (`aiur⟦ … ⟧`). `MultiStark.recursionSource`
and `MultiStark.aggregateSource` (`MultiStark/MultiStark/Program.lean`) compose the modules. -/

namespace MultiStark.Source

def transcript : Aiur.Modules.Program Nat := aiur⟦
module Transcript {
  fn ch_sample8(input: Bytes::Stream, output: Bytes::Stream) -> ([UInt8::U8; 8], Bytes::Stream, Bytes::Stream) {
      match (*(output)) {
        Lists::Node::Nil => {
          let batch_cv = StarkHash::v6_transcript_batch_cv();
          let h = StarkHash::b3_dk_hash((&(batch_cv)), input);
          let fwd = StarkHash::b3_flatten_onto(h, (&(Lists::Node::Nil)));
          let rev = StarkVerifier::rev_onto(fwd, (&(Lists::Node::Nil)));
          let &Lists::Node::Cons(b0, r1) = rev;
          let &Lists::Node::Cons(b1, r2) = r1;
          let &Lists::Node::Cons(b2, r3) = r2;
          let &Lists::Node::Cons(b3, r4) = r3;
          let &Lists::Node::Cons(b4, r5) = r4;
          let &Lists::Node::Cons(b5, r6) = r5;
          let &Lists::Node::Cons(b6, r7) = r6;
          let &Lists::Node::Cons(b7, r8) = r7;
          ([b0, b1, b2, b3, b4, b5, b6, b7], fwd, r8) } ,
        Lists::Node::Cons(b0, r1) => {
          let &Lists::Node::Cons(b1, r2) = r1;
          let &Lists::Node::Cons(b2, r3) = r2;
          let &Lists::Node::Cons(b3, r4) = r3;
          let &Lists::Node::Cons(b4, r5) = r4;
          let &Lists::Node::Cons(b5, r6) = r5;
          let &Lists::Node::Cons(b6, r7) = r6;
          let &Lists::Node::Cons(b7, r8) = r7;
          ([b0, b1, b2, b3, b4, b5, b6, b7], input, r8) } ,
      }
    }

  fn ch_sample_field(input: Bytes::Stream, output: Bytes::Stream) -> ([UInt8::U8; 8], Bytes::Stream, Bytes::Stream) {
      let (raw, i1, o1) = ch_sample8(input, output);
      match Goldilocks::gl_lt_p(raw) {
        1 => {  (raw, i1, o1) } ,
        _ => {  ch_sample_field(i1, o1) } ,
      }
    }

  fn ch_sample_ext(input: Bytes::Stream, output: Bytes::Stream) -> ([UInt8::U8; 8], [UInt8::U8; 8], [UInt8::U8; 8], Bytes::Stream, Bytes::Stream) {
      let (c0, i0, o0) = ch_sample_field(input, output);
      let (c1, i1, o1) = ch_sample_field(i0, o0);
      let (c2, i2, o2) = ch_sample_field(i1, o1);
      (c0, c1, c2, i2, o2)
    }

  fn ch_sample_bits(input: Bytes::Stream, output: Bytes::Stream, n: Field)
        -> (Lists::List<Field>, Bytes::Stream, Bytes::Stream) {
      let (bytes, i1, o1) = ch_sample8(input, output);
      let bits =
        StarkVerifier::cons8(UInt8::bit_decomposition(bytes[0]),
        StarkVerifier::cons8(UInt8::bit_decomposition(bytes[1]),
        StarkVerifier::cons8(UInt8::bit_decomposition(bytes[2]),
        StarkVerifier::cons8(UInt8::bit_decomposition(bytes[3]), (&(Lists::Node::Nil))))));
      (StarkVerifier::take_bits(bits, n), i1, o1)
    }

  fn batch_fiat_shamir(tlimbs: Lists::List<UInt64::U64>, prep: ProofDeserialize::MerkleCap, headers: Lists::List<ProofDeserialize::ShardHeader>,
        messages: Lists::List<ProofDeserialize::BatchMessage>, pinned: ProofDeserialize::OpenedRound)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, Bytes::Stream) {
      let input = StarkVerifier::messages_onto(messages, (&(Lists::Node::Nil)));
      let input = StarkVerifier::headers_onto(headers, input);
      let input = StarkVerifier::count_onto(Lists::length(headers), input);
      let input = StarkVerifier::cap_onto(prep, input);
      let input = StarkVerifier::limbs_onto(tlimbs, input);
      let input = StarkVerifier::seed_tag_onto(input);
      let (z0_0, z0_1, z0_2, input, _oz0) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let input = Lists::concat(input, Pcs::round_onto(pinned, (&(Lists::Node::Nil))));
      let (l0, l1, l2, input, _ol) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let input = Lists::concat(input, StarkVerifier::b8_onto(l0, StarkVerifier::b8_onto(l1, StarkVerifier::b8_onto(l2, (&(Lists::Node::Nil))))));
      let (f0, f1, f2, input, _of) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let input = Lists::concat(input, StarkVerifier::b8_onto(f0, StarkVerifier::b8_onto(f1, StarkVerifier::b8_onto(f2, (&(Lists::Node::Nil))))));
      ([Goldilocks::gl_val(z0_0), Goldilocks::gl_val(z0_1), Goldilocks::gl_val(z0_2)],
       [Goldilocks::gl_val(l0), Goldilocks::gl_val(l1), Goldilocks::gl_val(l2)],
       [Goldilocks::gl_val(f0), Goldilocks::gl_val(f1), Goldilocks::gl_val(f2)], input)
    }

  -- The claimed values at `z₀`, as extension elements in the order shard,
  -- active circuit, column.
  fn pins_onto(pinned: ProofDeserialize::OpenedRound, tail: Bytes::Stream) -> Bytes::Stream {
      Pcs::round_onto(pinned, tail)
    }

  -- The batch transcript under stage-1 pinning: the preamble as in
  -- `batch_fiat_shamir`, then `z₀` is squeezed and not absorbed back, then
  -- every claimed value at `z₀` is absorbed, then `β` and `γ`. With nothing
  -- to absorb, `β` continues the squeeze that drew `z₀`.
  fn pinned_fiat_shamir(tlimbs: Lists::List<UInt64::U64>, prep: ProofDeserialize::MerkleCap, headers: Lists::List<ProofDeserialize::ShardHeader>,
        messages: Lists::List<ProofDeserialize::BatchMessage>, pinned: ProofDeserialize::OpenedRound)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, Bytes::Stream) {
      let input = StarkVerifier::messages_onto(messages, (&(Lists::Node::Nil)));
      let input = StarkVerifier::headers_onto(headers, input);
      let input = StarkVerifier::count_onto(Lists::length(headers), input);
      let input = StarkVerifier::cap_onto(prep, input);
      let input = StarkVerifier::limbs_onto(tlimbs, input);
      let input = StarkVerifier::seed_tag_onto(input);
      let (z0, z1, z2, input, oz) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let pins = pins_onto(pinned, (&(Lists::Node::Nil)));
      let (input, output) = match (*(pins)) {
        Lists::Node::Nil => {  (input, oz) } ,
        Lists::Node::Cons(_b, _rest) => {  (Lists::concat(input, pins), (&(Lists::Node::Nil))) } ,
      };
      let (l0, l1, l2, input, _ol) = ch_sample_ext(input, output);
      let input = Lists::concat(input, StarkVerifier::b8_onto(l0, StarkVerifier::b8_onto(l1, StarkVerifier::b8_onto(l2, (&(Lists::Node::Nil))))));
      let (f0, f1, f2, input, _of) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let input = Lists::concat(input, StarkVerifier::b8_onto(f0, StarkVerifier::b8_onto(f1, StarkVerifier::b8_onto(f2, (&(Lists::Node::Nil))))));
      ([Goldilocks::gl_val(z0), Goldilocks::gl_val(z1), Goldilocks::gl_val(z2)],
       [Goldilocks::gl_val(l0), Goldilocks::gl_val(l1), Goldilocks::gl_val(l2)],
       [Goldilocks::gl_val(f0), Goldilocks::gl_val(f1), Goldilocks::gl_val(f2)], input)
    }

  fn shard_fiat_shamir(input: Bytes::Stream, shard: Field, s2: ProofDeserialize::MerkleCap, q: ProofDeserialize::MerkleCap,
        accs: Lists::List<ProofDeserialize::Ext>) -> (ProofDeserialize::Ext, ProofDeserialize::Ext, Bytes::Stream) {
      let input = StarkVerifier::snoc_b8(input, Goldilocks::gl_to_bytes(shard));
      let input = StarkVerifier::snoc_cap(input, s2);
      let input = Lists::concat(input, StarkVerifier::accs_onto(accs, (&(Lists::Node::Nil))));
      let (a0, a1, a2, input, _oa) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      let input = StarkVerifier::snoc_cap(input, q);
      let (z0, z1, z2, zinput, _oz) = ch_sample_ext(input, (&(Lists::Node::Nil)));
      ([Goldilocks::gl_val(a0), Goldilocks::gl_val(a1), Goldilocks::gl_val(a2)],
       [Goldilocks::gl_val(z0), Goldilocks::gl_val(z1), Goldilocks::gl_val(z2)], zinput)
    }
}
⟧

end MultiStark.Source

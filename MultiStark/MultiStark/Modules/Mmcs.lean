import Aiur.Modules.Frontend

/-! # MultiStark module `Mmcs`

Batched Merkle (MMCS) opening verification.

Formal Aiur source, written as Lean syntax (`aiur⟦ … ⟧`). `MultiStark.recursionSource`
and `MultiStark.aggregateSource` (`MultiStark/MultiStark/Program.lean`) compose the modules. -/

namespace MultiStark.Source

def mmcs : Aiur.Modules.Program Nat := aiur⟦
module Mmcs {
  fn mmcs_compress(ap: &[UInt32::U32; 8], bp: &[UInt32::U32; 8]) -> &[UInt32::U32; 8] {
      let key_cv = StarkHash::v6_merkle_compress_cv();
      let a = (*(ap));
      let b = (*(bp));
      let block = [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
      (&(Blake3::compress_init(key_cv, block, [UInt8::BYTE_0; 8], 64, 75)))
    }

  fn mmcs_compress_sib_r(ap: &[UInt32::U32; 8], bp: ProofDeserialize::DigestP) -> &[UInt32::U32; 8] {
      let key_cv = StarkHash::v6_merkle_compress_cv();
      let a = (*(ap));
      let b = StarkHash::digest_to_b3((*(bp)));
      let block = [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
      (&(Blake3::compress_init(key_cv, block, [UInt8::BYTE_0; 8], 64, 75)))
    }

  fn mmcs_compress_sib_l(ap: ProofDeserialize::DigestP, bp: &[UInt32::U32; 8]) -> &[UInt32::U32; 8] {
      let key_cv = StarkHash::v6_merkle_compress_cv();
      let a = StarkHash::digest_to_b3((*(ap)));
      let b = (*(bp));
      let block = [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
      (&(Blake3::compress_init(key_cv, block, [UInt8::BYTE_0; 8], 64, 75)))
    }

  fn frontier_merge(xs: Lists::List<Pcs::FrontierNode>, ys: Lists::List<Pcs::FrontierNode>) -> Lists::List<Pcs::FrontierNode> {
      match (*(xs)) {
        Lists::Node::Nil => {  ys } ,
        Lists::Node::Cons(x, xrest) => {  match (*(ys)) {
          Lists::Node::Nil => {  xs } ,
          Lists::Node::Cons(y, yrest) => {
            let Pcs::FrontierNode::Mk(xi, _xb, xr, xd) = x;
            let Pcs::FrontierNode::Mk(yi, _yb, yr, yd) = y;
            match UInt32::less_than_fields(xi, yi) {
              1 => {  (&(Lists::Node::Cons(x, frontier_merge(xrest, ys)))) } ,
              _ => {  match Fields::is_zero(xi - yi) {
                1 => {

                  assert_eq!(StarkHash::digest_eq(xd, yd), 1);
                  assert_eq!(StarkVerifier::assert_same_claims(xr, yr), 1);
                  (&(Lists::Node::Cons(x, frontier_merge(xrest, yrest)))) } ,
                _ => {  (&(Lists::Node::Cons(y, frontier_merge(xs, yrest)))) } ,
              } } ,
            } } ,
        } } ,
      }
    }

  fn frontier_split(xs: Lists::List<Pcs::FrontierNode>) -> (Lists::List<Pcs::FrontierNode>, Lists::List<Pcs::FrontierNode>) {
      match (*(xs)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(x, rest) => {  match (*(rest)) {
          Lists::Node::Nil => {  ((&(Lists::Node::Cons(x, (&(Lists::Node::Nil))))), (&(Lists::Node::Nil))) } ,
          Lists::Node::Cons(y, tail) => {
            let (left, right) = frontier_split(tail);
            ((&(Lists::Node::Cons(x, left))), (&(Lists::Node::Cons(y, right)))) } ,
        } } ,
      }
    }

  fn frontier_sort(xs: Lists::List<Pcs::FrontierNode>) -> Lists::List<Pcs::FrontierNode> {
      match (*(xs)) {
        Lists::Node::Nil => {  xs } ,
        Lists::Node::Cons(_x, rest) => {  match (*(rest)) {
          Lists::Node::Nil => {  xs } ,
          Lists::Node::Cons(_y, _tail) => {
            let (left, right) = frontier_split(xs);
            frontier_merge(frontier_sort(left), frontier_sort(right)) } ,
        } } ,
      }
    }

  fn frontier_leaves(indices: Lists::List<Lists::List<Field>>, rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        lhs: Lists::List<Field>, log_max: Field) -> Lists::List<Pcs::FrontierNode> {
      match (*(indices)) {
        Lists::Node::Nil => {
          assert_eq!(Lists::length(rows), 0);
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(bits, irest) => {
          let &Lists::Node::Cons(r, rrest) = rows;
          let d = Pcs::leaf_hash_at(r, lhs, log_max);
          (&(Lists::Node::Cons(Pcs::FrontierNode::Mk(Pcs::bits_to_num(bits), bits, r, d),
            frontier_leaves(irest, rrest, lhs, log_max)))) } ,
      }
    }

  fn frontier_level(nodes: Lists::List<Pcs::FrontierNode>, proof: Lists::List<ProofDeserialize::DigestP>,
        lhs: Lists::List<Field>, next_lh: Field, has_next: Field) -> (Lists::List<Pcs::FrontierNode>, Lists::List<ProofDeserialize::DigestP>) {
      match (*(nodes)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), proof) } ,
        Lists::Node::Cons(a, rest) => {
          let Pcs::FrontierNode::Mk(ai, abits, ar, ad) = a;
          let &Lists::Node::Cons(abit, aparent_bits) = abits;
          let aparent = Goldilocks::gl_mul(ai - abit, 9223372034707292161);
          match (*(rest)) {
            Lists::Node::Cons(b, brest) => {
              let Pcs::FrontierNode::Mk(bi, bbits, br, bd) = b;
              let &Lists::Node::Cons(bbit, _bparent_bits) = bbits;
              match Fields::is_zero((ai - abit) - (bi - bbit)) {
                1 => {

                  assert_eq!(StarkVerifier::assert_same_claims(Pcs::select_rows_le(ar, lhs, next_lh), Pcs::select_rows_le(br, lhs, next_lh)), 1);
                  let parent = Pcs::inject_maybe(ar, lhs, next_lh, has_next, mmcs_compress(ad, bd));
                  let (tail, p2) = frontier_level(brest, proof, lhs, next_lh, has_next);
                  ((&(Lists::Node::Cons(Pcs::FrontierNode::Mk(aparent, aparent_bits, ar, parent), tail))), p2) } ,
                _ => {
                  let &Lists::Node::Cons(sib, prest) = proof;
                  let parent = Pcs::inject_maybe(ar, lhs, next_lh, has_next, Pcs::compress_ordered(abit, ad, sib));
                  let (tail, p2) = frontier_level(rest, prest, lhs, next_lh, has_next);
                  ((&(Lists::Node::Cons(Pcs::FrontierNode::Mk(aparent, aparent_bits, ar, parent), tail))), p2) } ,
              } } ,
            Lists::Node::Nil => {
              let &Lists::Node::Cons(sib, prest) = proof;
              let parent = Pcs::inject_maybe(ar, lhs, next_lh, has_next, Pcs::compress_ordered(abit, ad, sib));
              ((&(Lists::Node::Cons(Pcs::FrontierNode::Mk(aparent, aparent_bits, ar, parent), (&(Lists::Node::Nil))))), prest) } ,
          } } ,
      }
    }

  fn frontier_fold(nodes: Lists::List<Pcs::FrontierNode>, proof: Lists::List<ProofDeserialize::DigestP>,
        lhs: Lists::List<Field>, distinct_hs: Lists::List<Field>, levels: Field) -> (Lists::List<Pcs::FrontierNode>, Lists::List<ProofDeserialize::DigestP>) {
      match levels {
        0 => {  (nodes, proof) } ,
        _ => {
          let next_lh = levels - 1;
          let has_next = Pcs::has_height(distinct_hs, next_lh);
          let (next, p2) = frontier_level(nodes, proof, lhs, next_lh, has_next);
          frontier_fold(next, p2, lhs, distinct_hs, next_lh) } ,
      }
    }

  fn mmcs_verify_multi(cap: ProofDeserialize::MerkleCap, rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        lhs: Lists::List<Field>, distinct_hs: Lists::List<Field>,
        indices: Lists::List<Lists::List<Field>>, proof: Lists::List<ProofDeserialize::DigestP>, log_max: Field) -> Field {
      assert_eq!(Fields::is_zero(Lists::length(rows) - Lists::length(indices)), 1);
      let leaves = frontier_sort(frontier_leaves(indices, rows, lhs, log_max));
      let (roots, rest) = frontier_fold(leaves, proof, lhs, distinct_hs, log_max);
      assert_eq!(Lists::length(rest), 0);
      let &Lists::Node::Cons(root, no_more) = roots;
      assert_eq!(Lists::length(no_more), 0);
      let Pcs::FrontierNode::Mk(capidx, _bits, _rows, digest) = root;
      assert_eq!(capidx, 0);
      let &Lists::Node::Cons(expected, cap_rest) = cap;
      let Lists::Node::Nil = (*(cap_rest));
      StarkHash::digest_eq_cap(expected, digest)
    }
}
⟧

end MultiStark.Source

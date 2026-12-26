import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Pruned Multi-Proof MMCS Verifier (`MmcsMultiV7`)

Full pruned multi-opening verifier for `V7FieldMmcs` and `V7ChallengeMmcs<ExtVal5>`:
- Direct 16-word (128-byte) block streaming `BLAKE2b-512` leaf row hashing under
  `TranscriptV7::init_v7_merkle_leaf()`, enforcing canonical `< p` on every opened base word.
- Single-block 128-byte 2-to-1 internal node compression under `TranscriptV7::init_v7_merkle_compress()`.
- Frontier sort/merge/dedup/fold/height-injection matching `p3_merkle_tree` and `Mmcs.lean` bit-for-bit. -/

namespace MultiStark.V7

def mmcsMultiV7 : Aiur.Modules.Program Nat := aiur⟦
module MmcsMultiV7 {
  type U64 = UInt64::U64;
  type Digest64 = ProofDeserializeV7::Digest64;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type Block128 = [U64; 16];

  enum FrontierNodeV7 {
      Mk(Field, Lists::List<Field>, Lists::List<Lists::List<U64>>, Digest64P)
    }

  enum RowsQuadRead {
      Full([U64; 4], Lists::List<U64>, Lists::List<Lists::List<U64>>),
      Short([U64; 4], Field)
    }

  enum RowsBlock16Read {
      Full(&Block128, Lists::List<U64>, Lists::List<Lists::List<U64>>),
      Short(&Block128, Field)
    }

  fn mmcs_compress_p(ap: Digest64P, bp: Digest64P) -> Digest64P {
      (&(MmcsV7::mmcs_compress(*(ap), *(bp), 0)))
    }

  fn compress_ordered(bit: Field, d: Digest64P, s: Digest64P) -> Digest64P {
      match bit {
        0 => {  mmcs_compress_p(d, s) } ,
        _ => {  mmcs_compress_p(s, d) } ,
      }
    }

  fn has_height(lhs: Lists::List<Field>, target: Field) -> Field {
      match (*(lhs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(h, rest) => {
          match Fields::is_zero(h - target) {
            1 => {  1 } ,
            _ => {  has_height(rest, target) } ,
          } } ,
      }
    }

  fn select_rows(rows: Lists::List<Lists::List<U64>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64>> {
      match (*(rows)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r, rrest) => {
          let &Lists::Node::Cons(lh, lrest) = lhs;
          match Fields::is_zero(lh - target) {
            0 => {  select_rows(rrest, lrest, target) } ,
            _ => {  match (*(r)) {
              Lists::Node::Nil => {  select_rows(rrest, lrest, target) } ,
              _ => {  (&(Lists::Node::Cons(r, select_rows(rrest, lrest, target)))) } ,
            } } ,
          } } ,
      }
    }

  fn select_rows_le(rows: Lists::List<Lists::List<U64>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64>> {
      match (*(rows)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r, rrest) => {
          let &Lists::Node::Cons(lh, lrest) = lhs;
          match UInt32::less_than_fields(target, lh) {
            1 => {  select_rows_le(rrest, lrest, target) } ,
            _ => {  match (*(r)) {
              Lists::Node::Nil => {  select_rows_le(rrest, lrest, target) } ,
              _ => {  (&(Lists::Node::Cons(r, select_rows_le(rrest, lrest, target)))) } ,
            } } ,
          } } ,
      }
    }

  fn rows_pop(cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>)
        -> (U64, Lists::List<U64>, Lists::List<Lists::List<U64>>, Field) {
      match (*(cur)) {
        Lists::Node::Cons(x, rest) => {
          assert_eq!(Goldilocks::gl_lt_p(x), 1);
          (x, rest, rows, 1) } ,
        Lists::Node::Nil => {  match (*(rows)) {
          Lists::Node::Nil => {  (UInt64::ZERO, cur, rows, 0) } ,
          Lists::Node::Cons(r, rrest) => {  rows_pop(r, rrest) } ,
        } } ,
      }
    }

  fn rows_has_more(cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>) -> Field {
      match (*(cur)) {
        Lists::Node::Cons(_x, _rest) => {  1 } ,
        Lists::Node::Nil => {  match (*(rows)) {
          Lists::Node::Nil => {  0 } ,
          Lists::Node::Cons(r, rrest) => {  rows_has_more(r, rrest) } ,
        } } ,
      }
    }

  fn take_rows_quad_slow(cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>) -> RowsQuadRead {
      let z = UInt64::ZERO;
      let (w0, c0, r0, ok0) = rows_pop(cur, rows);
      match ok0 {
        0 => { RowsQuadRead::Short([z, z, z, z], 0) } ,
        _ => {
          let (w1, c1, r1, ok1) = rows_pop(c0, r0);
          match ok1 {
            0 => { RowsQuadRead::Short([w0, z, z, z], 8) } ,
            _ => {
              let (w2, c2, r2, ok2) = rows_pop(c1, r1);
              match ok2 {
                0 => { RowsQuadRead::Short([w0, w1, z, z], 16) } ,
                _ => {
                  let (w3, c3, r3, ok3) = rows_pop(c2, r2);
                  match ok3 {
                    0 => { RowsQuadRead::Short([w0, w1, w2, z], 24) } ,
                    _ => { RowsQuadRead::Full([w0, w1, w2, w3], c3, r3) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Fast-path 4-word unrolled read directly off `cur` (~96% of calls skip `rows_pop`),
  -- preserving exact canonical `< p` checks on every word and falling back at row boundaries.
  fn take_rows_quad(cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>) -> RowsQuadRead {
      match (*(cur)) {
        Lists::Node::Cons(w0, r0) => {
          match (*(r0)) {
            Lists::Node::Cons(w1, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(w2, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(w3, r3) => {
                      assert_eq!(Goldilocks::gl_lt_p(w0), 1);
                      assert_eq!(Goldilocks::gl_lt_p(w1), 1);
                      assert_eq!(Goldilocks::gl_lt_p(w2), 1);
                      assert_eq!(Goldilocks::gl_lt_p(w3), 1);
                      RowsQuadRead::Full([w0, w1, w2, w3], r3, rows) } ,
                    _ => { take_rows_quad_slow(cur, rows) } ,
                  } } ,
                _ => { take_rows_quad_slow(cur, rows) } ,
              } } ,
            _ => { take_rows_quad_slow(cur, rows) } ,
          } } ,
        Lists::Node::Nil => { take_rows_quad_slow(cur, rows) } ,
      }
    }

  fn take_rows_block16(cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>) -> RowsBlock16Read {
      let z = UInt64::ZERO;
      match take_rows_quad(cur, rows) {
        RowsQuadRead::Short(q0, n0) => {
          RowsBlock16Read::Short(&([q0[0], q0[1], q0[2], q0[3], z, z, z, z, z, z, z, z, z, z, z, z]), n0) } ,
        RowsQuadRead::Full(q0, c1, r1) => {
          match take_rows_quad(c1, r1) {
            RowsQuadRead::Short(q1, n1) => {
              RowsBlock16Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], z, z, z, z, z, z, z, z]), 32 + n1) } ,
            RowsQuadRead::Full(q1, c2, r2) => {
              match take_rows_quad(c2, r2) {
                RowsQuadRead::Short(q2, n2) => {
                  RowsBlock16Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], z, z, z, z]), 64 + n2) } ,
                RowsQuadRead::Full(q2, c3, r3) => {
                  match take_rows_quad(c3, r3) {
                    RowsQuadRead::Short(q3, n3) => {
                      RowsBlock16Read::Short(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), 96 + n3) } ,
                    RowsQuadRead::Full(q3, c4, r4) => {
                      RowsBlock16Read::Full(&([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]]), c4, r4) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn v7_rows_hash_loop(h: Digest64, cur: Lists::List<U64>, rows: Lists::List<Lists::List<U64>>, t_prev: Field) -> Digest64 {
      match take_rows_block16(cur, rows) {
        RowsBlock16Read::Short(blk_ref, cnt) => {
          Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_prev + cnt), UInt64::ZERO, 1) } ,
        RowsBlock16Read::Full(blk_ref, c_next, r_next) => {
          let t_next = t_prev + 128;
          let more = match (*(c_next)) {
            Lists::Node::Cons(_x, _r) => { 1 } ,
            Lists::Node::Nil => { rows_has_more(c_next, r_next) } ,
          };
          match more {
            0 => {
              Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_next), UInt64::ZERO, 1) } ,
            _ => {
              let h1 = Blake2b512::compress(h, *(blk_ref), UInt64::from_field(t_next), UInt64::ZERO, 0);
              v7_rows_hash_loop(h1, c_next, r_next, t_next) } ,
          } } ,
      }
    }

  -- Hash selected rows directly in 16-word (128B) BLAKE2b blocks under `init_v7_merkle_leaf()`.
  fn v7_rows_hash(rows: Lists::List<Lists::List<U64>>) -> Digest64P {
      let nil_u64: Lists::List<U64> = (&(Lists::Node::Nil));
      match rows_has_more(nil_u64, rows) {
        0 => {
          let z: Block128 = [UInt64::ZERO; 16];
          (&(Blake2b512::compress(TranscriptV7::init_v7_merkle_leaf(), z, UInt64::ZERO, UInt64::ZERO, 1))) } ,
        _ => {
          (&(v7_rows_hash_loop(TranscriptV7::init_v7_merkle_leaf(), nil_u64, rows, 0))) } ,
      }
    }

  fn leaf_hash_at_rows(rows: Lists::List<Lists::List<U64>>, lhs: Lists::List<Field>, target: Field) -> Digest64P {
      v7_rows_hash(select_rows(rows, lhs, target))
    }

  fn inject_maybe(rows: Lists::List<Lists::List<U64>>, lhs: Lists::List<Field>, lh: Field, d: Digest64P) -> Digest64P {
      match has_height(lhs, lh) {
        0 => {  d } ,
        _ => {  mmcs_compress_p(d, leaf_hash_at_rows(rows, lhs, lh)) } ,
      }
    }

  fn bits_to_num(bits: Lists::List<Field>) -> Field {
      match (*(bits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(b, rest) => {  b + 2 * bits_to_num(rest) } ,
      }
    }

  fn frontier_merge(xs: Lists::List<FrontierNodeV7>, ys: Lists::List<FrontierNodeV7>)
        -> Lists::List<FrontierNodeV7> {
      match (*(xs)) {
        Lists::Node::Nil => {  ys } ,
        Lists::Node::Cons(x, xrest) => {  match (*(ys)) {
          Lists::Node::Nil => {  xs } ,
          Lists::Node::Cons(y, yrest) => {
            let FrontierNodeV7::Mk(xi, _xb, xr, xd) = x;
            let FrontierNodeV7::Mk(yi, _yb, yr, yd) = y;
            match UInt32::less_than_fields(xi, yi) {
              1 => {  (&(Lists::Node::Cons(x, frontier_merge(xrest, ys)))) } ,
              _ => {  match Fields::is_zero(xi - yi) {
                1 => {
                  assert_eq!(V7Primitives::digest64_eq(*(xd), *(yd)), 1);
                  assert_eq!(BatchVerifierV7::assert_same_claims(xr, yr), 1);
                  (&(Lists::Node::Cons(x, frontier_merge(xrest, yrest)))) } ,
                _ => {  (&(Lists::Node::Cons(y, frontier_merge(xs, yrest)))) } ,
              } } ,
            } } ,
        } } ,
      }
    }

  fn frontier_split(xs: Lists::List<FrontierNodeV7>)
        -> (Lists::List<FrontierNodeV7>, Lists::List<FrontierNodeV7>) {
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

  fn frontier_sort(xs: Lists::List<FrontierNodeV7>) -> Lists::List<FrontierNodeV7> {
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

  fn frontier_leaves(indices: Lists::List<Lists::List<Field>>, rows: Lists::List<Lists::List<Lists::List<U64>>>,
        lhs: Lists::List<Field>, log_max: Field) -> Lists::List<FrontierNodeV7> {
      match (*(indices)) {
        Lists::Node::Nil => {
          assert_eq!(Lists::length(rows), 0);
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(bits, irest) => {
          let &Lists::Node::Cons(r, rrest) = rows;
          let d = leaf_hash_at_rows(r, lhs, log_max);
          (&(Lists::Node::Cons(FrontierNodeV7::Mk(bits_to_num(bits), bits, r, d),
            frontier_leaves(irest, rrest, lhs, log_max)))) } ,
      }
    }

  fn frontier_level(nodes: Lists::List<FrontierNodeV7>, proof: Lists::List<Digest64P>,
        lhs: Lists::List<Field>, next_lh: Field) -> (Lists::List<FrontierNodeV7>, Lists::List<Digest64P>) {
      match (*(nodes)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), proof) } ,
        Lists::Node::Cons(a, rest) => {
          let FrontierNodeV7::Mk(_ai, abits, ar, ad) = a;
          let &Lists::Node::Cons(abit, aparent_bits) = abits;
          let aparent = bits_to_num(aparent_bits);
          match (*(rest)) {
            Lists::Node::Cons(b, brest) => {
              let FrontierNodeV7::Mk(_bi, bbits, br, bd) = b;
              let &Lists::Node::Cons(_bbit, bparent_bits) = bbits;
              match Fields::is_zero(aparent - bits_to_num(bparent_bits)) {
                1 => {
                  assert_eq!(BatchVerifierV7::assert_same_claims(
                    select_rows_le(ar, lhs, next_lh), select_rows_le(br, lhs, next_lh)), 1);
                  let parent = inject_maybe(ar, lhs, next_lh, mmcs_compress_p(ad, bd));
                  let (tail, p2) = frontier_level(brest, proof, lhs, next_lh);
                  ((&(Lists::Node::Cons(FrontierNodeV7::Mk(aparent, aparent_bits, ar, parent), tail))), p2) } ,
                _ => {
                  let &Lists::Node::Cons(sib, prest) = proof;
                  let parent = inject_maybe(ar, lhs, next_lh, compress_ordered(abit, ad, sib));
                  let (tail, p2) = frontier_level(rest, prest, lhs, next_lh);
                  ((&(Lists::Node::Cons(FrontierNodeV7::Mk(aparent, aparent_bits, ar, parent), tail))), p2) } ,
              } } ,
            Lists::Node::Nil => {
              let &Lists::Node::Cons(sib, prest) = proof;
              let parent = inject_maybe(ar, lhs, next_lh, compress_ordered(abit, ad, sib));
              ((&(Lists::Node::Cons(FrontierNodeV7::Mk(aparent, aparent_bits, ar, parent), (&(Lists::Node::Nil))))), prest) } ,
          } } ,
      }
    }

  fn frontier_fold(nodes: Lists::List<FrontierNodeV7>, proof: Lists::List<Digest64P>,
        lhs: Lists::List<Field>, levels: Field) -> (Lists::List<FrontierNodeV7>, Lists::List<Digest64P>) {
      match levels {
        0 => {  (nodes, proof) } ,
        _ => {
          let (next, p2) = frontier_level(nodes, proof, lhs, levels - 1);
          frontier_fold(next, p2, lhs, levels - 1) } ,
      }
    }

  fn mmcs_verify_multi_v7(cap: ProofDeserializeV7::MerkleCap64, rows: Lists::List<Lists::List<Lists::List<U64>>>,
        lhs: Lists::List<Field>, indices: Lists::List<Lists::List<Field>>,
        proof: Lists::List<Digest64P>, log_max: Field) -> Field {
      assert_eq!(Fields::is_zero(Lists::length(rows) - Lists::length(indices)), 1);
      let leaves = frontier_sort(frontier_leaves(indices, rows, lhs, log_max));
      let (roots, rest) = frontier_fold(leaves, proof, lhs, log_max);
      assert_eq!(Lists::length(rest), 0);
      let &Lists::Node::Cons(root, no_more) = roots;
      assert_eq!(Lists::length(no_more), 0);
      let FrontierNodeV7::Mk(capidx, _bits, _rows, digest) = root;
      assert_eq!(capidx, 0);
      let &Lists::Node::Cons(expected, cap_rest) = cap;
      let Lists::Node::Nil = (*(cap_rest));
      V7Primitives::digest64_eq(*(expected), *(digest))
    }
}
⟧

end MultiStark.V7

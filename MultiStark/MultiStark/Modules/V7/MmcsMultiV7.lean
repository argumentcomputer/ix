import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Pruned Multi-Proof MMCS Verifier (`MmcsMultiV7`)

Full pruned multi-opening verifier for `V7FieldMmcs` and `V7ChallengeMmcs<ExtVal5>`:
- Packed `(lo32, hi32)` word lists (`U64P` = `<ROM:3>`) and packed 16-word blocks
  (`&Block128P` = `<ROM:32>`) streamed directly into `MmcsV7::b2_compress_p` under
  `TranscriptV7::init_v7_merkle_leaf()`.
- Single-block 128-byte 2-to-1 internal node compression under `TranscriptV7::init_v7_merkle_compress()`.
- Frontier sort/merge/dedup/fold/height-injection matching `p3_merkle_tree` bit-for-bit. -/

namespace MultiStark.V7

def mmcsMultiV7 : Aiur.Modules.Program Nat := aiur⟦
module MmcsMultiV7 {
  type U64P = ProofDeserializeV7::U64P;
  type Digest64 = ProofDeserializeV7::Digest64;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type Block128P = MmcsV7::Block128P;

  enum FrontierNodeV7 {
      Mk(Field, Lists::List<Field>, Lists::List<Lists::List<U64P>>, Digest64P)
    }

  enum RowsQuadRead {
      Full([U64P; 4], Lists::List<U64P>, Lists::List<Lists::List<U64P>>),
      Short([U64P; 4], Field)
    }

  enum RowsBlock16Read {
      Full(Block128P, Lists::List<U64P>, Lists::List<Lists::List<U64P>>),
      Short(Block128P, Field)
    }

  fn assert_same_row_p(a: Lists::List<U64P>, b: Lists::List<U64P>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, xr) => {
          let &Lists::Node::Cons(y, yr) = b;
          assert_eq!(x[0], y[0]);
          assert_eq!(x[1], y[1]);
          assert_same_row_p(xr, yr) } ,
      }
    }

  fn assert_same_rows_p(a: Lists::List<Lists::List<U64P>>, b: Lists::List<Lists::List<U64P>>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, xr) => {
          let &Lists::Node::Cons(y, yr) = b;
          assert_eq!(assert_same_row_p(x, y), 1);
          assert_same_rows_p(xr, yr) } ,
      }
    }

  fn mmcs_compress_p(ap: Digest64P, bp: Digest64P) -> Digest64P {
      (&(MmcsV7::b2_compress_pair(TranscriptV7::init_v7_merkle_compress(), *(ap), *(bp))))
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

  inline fn maybe_cons_eq(r: Lists::List<U64P>, lh: Field, target: Field,
        tail: Lists::List<Lists::List<U64P>>) -> Lists::List<Lists::List<U64P>> {
      match lh - target {
        0 => { match (*(r)) {
          Lists::Node::Nil => { tail } ,
          _ => { (&(Lists::Node::Cons(r, tail))) } ,
        } } ,
        _ => { tail } ,
      }
    }

  fn select_rows_1(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64P>> {
      match (*(rows)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r, rrest) => {
          let &Lists::Node::Cons(lh, lrest) = lhs;
          maybe_cons_eq(r, lh, target, select_rows_1(rrest, lrest, target)) } ,
      }
    }

  -- 4-way unrolled `select_rows` with inline `lh - target == 0` check (eliminating
  -- `Fields::is_zero` calls and cutting rows 4x across ~250-circuit shards).
  fn select_rows(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64P>> {
      match (*(rows)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r0, rr0) => {
          match (*(rr0)) {
            Lists::Node::Cons(r1, rr1) => {
              match (*(rr1)) {
                Lists::Node::Cons(r2, rr2) => {
                  match (*(rr2)) {
                    Lists::Node::Cons(r3, rr3) => {
                      let &Lists::Node::Cons(lh0, lr0) = lhs;
                      let &Lists::Node::Cons(lh1, lr1) = lr0;
                      let &Lists::Node::Cons(lh2, lr2) = lr1;
                      let &Lists::Node::Cons(lh3, lr3) = lr2;
                      let t = select_rows(rr3, lr3, target);
                      maybe_cons_eq(r0, lh0, target,
                        maybe_cons_eq(r1, lh1, target,
                          maybe_cons_eq(r2, lh2, target,
                            maybe_cons_eq(r3, lh3, target, t)))) } ,
                    _ => { select_rows_1(rows, lhs, target) } ,
                  } } ,
                _ => { select_rows_1(rows, lhs, target) } ,
              } } ,
            _ => { select_rows_1(rows, lhs, target) } ,
          } } ,
      }
    }

  inline fn maybe_cons_le(r: Lists::List<U64P>, lh: Field, target: Field,
        tail: Lists::List<Lists::List<U64P>>) -> Lists::List<Lists::List<U64P>> {
      match UInt32::less_than_fields(target, lh) {
        1 => { tail } ,
        _ => { match (*(r)) {
          Lists::Node::Nil => { tail } ,
          _ => { (&(Lists::Node::Cons(r, tail))) } ,
        } } ,
      }
    }

  fn select_rows_le_1(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64P>> {
      match (*(rows)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r, rrest) => {
          let &Lists::Node::Cons(lh, lrest) = lhs;
          maybe_cons_le(r, lh, target, select_rows_le_1(rrest, lrest, target)) } ,
      }
    }

  fn select_rows_le(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, target: Field)
        -> Lists::List<Lists::List<U64P>> {
      match (*(rows)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(r0, rr0) => {
          match (*(rr0)) {
            Lists::Node::Cons(r1, rr1) => {
              match (*(rr1)) {
                Lists::Node::Cons(r2, rr2) => {
                  match (*(rr2)) {
                    Lists::Node::Cons(r3, rr3) => {
                      let &Lists::Node::Cons(lh0, lr0) = lhs;
                      let &Lists::Node::Cons(lh1, lr1) = lr0;
                      let &Lists::Node::Cons(lh2, lr2) = lr1;
                      let &Lists::Node::Cons(lh3, lr3) = lr2;
                      let t = select_rows_le(rr3, lr3, target);
                      maybe_cons_le(r0, lh0, target,
                        maybe_cons_le(r1, lh1, target,
                          maybe_cons_le(r2, lh2, target,
                            maybe_cons_le(r3, lh3, target, t)))) } ,
                    _ => { select_rows_le_1(rows, lhs, target) } ,
                  } } ,
                _ => { select_rows_le_1(rows, lhs, target) } ,
              } } ,
            _ => { select_rows_le_1(rows, lhs, target) } ,
          } } ,
      }
    }

  fn rows_pop(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>)
        -> (U64P, Lists::List<U64P>, Lists::List<Lists::List<U64P>>, Field) {
      match (*(cur)) {
        Lists::Node::Cons(x, rest) => {
          (x, rest, rows, 1) } ,
        Lists::Node::Nil => {  match (*(rows)) {
          Lists::Node::Nil => {  ([0, 0], cur, rows, 0) } ,
          Lists::Node::Cons(r, rrest) => {  rows_pop(r, rrest) } ,
        } } ,
      }
    }

  fn rows_has_more(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>) -> Field {
      match (*(cur)) {
        Lists::Node::Cons(_x, _rest) => {  1 } ,
        Lists::Node::Nil => {  match (*(rows)) {
          Lists::Node::Nil => {  0 } ,
          Lists::Node::Cons(r, rrest) => {  rows_has_more(r, rrest) } ,
        } } ,
      }
    }

  fn take_rows_quad_slow(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>) -> RowsQuadRead {
      let z: U64P = [0, 0];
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

  fn rows_skip_empty(rows: Lists::List<Lists::List<U64P>>)
        -> (Lists::List<U64P>, Lists::List<Lists::List<U64P>>, Field) {
      match (*(rows)) {
        Lists::Node::Nil => { ((&(Lists::Node::Nil)), rows, 0) } ,
        Lists::Node::Cons(r, rrest) => {
          match (*(r)) {
            Lists::Node::Nil => { rows_skip_empty(rrest) } ,
            _ => { (r, rrest, 1) } ,
          } } ,
      }
    }

  -- Fast-path 4-word unrolled read of canonical packed `U64P` words directly off `cur`,
  -- advancing directly to the next row when `cur == Nil` to avoid `rows_pop` fallbacks.
  fn take_rows_quad(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>) -> RowsQuadRead {
      match (*(cur)) {
        Lists::Node::Cons(w0, r0) => {
          match (*(r0)) {
            Lists::Node::Cons(w1, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(w2, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(w3, r3) => {
                      RowsQuadRead::Full([w0, w1, w2, w3], r3, rows) } ,
                    _ => { take_rows_quad_slow(cur, rows) } ,
                  } } ,
                _ => { take_rows_quad_slow(cur, rows) } ,
              } } ,
            _ => { take_rows_quad_slow(cur, rows) } ,
          } } ,
        Lists::Node::Nil => {
          match (*(rows)) {
            Lists::Node::Nil => {
              let z: U64P = [0, 0];
              RowsQuadRead::Short([z, z, z, z], 0) } ,
            Lists::Node::Cons(r, rrest) => { take_rows_quad(r, rrest) } ,
          } } ,
      }
    }

  fn take_rows_block16_slow(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>) -> RowsBlock16Read {
      let z: U64P = [0, 0];
      match take_rows_quad(cur, rows) {
        RowsQuadRead::Short(q0, n0) => {
          RowsBlock16Read::Short([q0[0], q0[1], q0[2], q0[3], z, z, z, z, z, z, z, z, z, z, z, z], n0) } ,
        RowsQuadRead::Full(q0, c1, r1) => {
          match take_rows_quad(c1, r1) {
            RowsQuadRead::Short(q1, n1) => {
              RowsBlock16Read::Short([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], z, z, z, z, z, z, z, z], 32 + n1) } ,
            RowsQuadRead::Full(q1, c2, r2) => {
              match take_rows_quad(c2, r2) {
                RowsQuadRead::Short(q2, n2) => {
                  RowsBlock16Read::Short([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], z, z, z, z], 64 + n2) } ,
                RowsQuadRead::Full(q2, c3, r3) => {
                  match take_rows_quad(c3, r3) {
                    RowsQuadRead::Short(q3, n3) => {
                      RowsBlock16Read::Short([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]], 96 + n3) } ,
                    RowsQuadRead::Full(q3, c4, r4) => {
                      RowsBlock16Read::Full([q0[0], q0[1], q0[2], q0[3], q1[0], q1[1], q1[2], q1[3], q2[0], q2[1], q2[2], q2[3], q3[0], q3[1], q3[2], q3[3]], c4, r4) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Fast-path 16-word direct read off `cur` (by-value `Block128P`, zero `<ROM:32>` round-trip;
  -- advances directly across `cur == Nil` boundaries before falling back to `take_rows_block16_slow`).
  fn take_rows_block16(cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>) -> RowsBlock16Read {
      match (*(cur)) {
        Lists::Node::Cons(w0, r0) => { match (*(r0)) {
        Lists::Node::Cons(w1, r1) => { match (*(r1)) {
        Lists::Node::Cons(w2, r2) => { match (*(r2)) {
        Lists::Node::Cons(w3, r3) => { match (*(r3)) {
        Lists::Node::Cons(w4, r4) => { match (*(r4)) {
        Lists::Node::Cons(w5, r5) => { match (*(r5)) {
        Lists::Node::Cons(w6, r6) => { match (*(r6)) {
        Lists::Node::Cons(w7, r7) => { match (*(r7)) {
        Lists::Node::Cons(w8, r8) => { match (*(r8)) {
        Lists::Node::Cons(w9, r9) => { match (*(r9)) {
        Lists::Node::Cons(w10, r10) => { match (*(r10)) {
        Lists::Node::Cons(w11, r11) => { match (*(r11)) {
        Lists::Node::Cons(w12, r12) => { match (*(r12)) {
        Lists::Node::Cons(w13, r13) => { match (*(r13)) {
        Lists::Node::Cons(w14, r14) => { match (*(r14)) {
        Lists::Node::Cons(w15, r15) => {
          RowsBlock16Read::Full([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], r15, rows) } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        _ => { take_rows_block16_slow(cur, rows) } , } } ,
        Lists::Node::Nil => {
          match (*(rows)) {
            Lists::Node::Nil => {
              let z: Block128P = [[0, 0]; 16];
              RowsBlock16Read::Short(z, 0) } ,
            Lists::Node::Cons(r, rrest) => { take_rows_block16(r, rrest) } ,
          } } ,
      }
    }

  fn v7_rows_hash_loop(h: Digest64, cur: Lists::List<U64P>, rows: Lists::List<Lists::List<U64P>>, t_prev: Field) -> Digest64 {
      match take_rows_block16(cur, rows) {
        RowsBlock16Read::Short(blk, cnt) => {
          MmcsV7::b2_compress_p(h, blk, t_prev + cnt, 1) } ,
        RowsBlock16Read::Full(blk, c_next, r_next) => {
          let t_next = t_prev + 128;
          let (c2, r2, more) = match (*(c_next)) {
            Lists::Node::Cons(_x, _r) => { (c_next, r_next, 1) } ,
            Lists::Node::Nil => { rows_skip_empty(r_next) } ,
          };
          match more {
            0 => {
              MmcsV7::b2_compress_p(h, blk, t_next, 1) } ,
            _ => {
              let h1 = MmcsV7::b2_compress_p(h, blk, t_next, 0);
              v7_rows_hash_loop(h1, c2, r2, t_next) } ,
          } } ,
      }
    }

  -- Hash selected packed rows directly in 16-word (128B) BLAKE2b blocks under `init_v7_merkle_leaf()`.
  -- Starts directly at the first non-empty row so block 0 hits `take_rows_block16`'s fast path.
  fn v7_rows_hash(rows: Lists::List<Lists::List<U64P>>) -> Digest64P {
      let (cur0, rows0, more) = rows_skip_empty(rows);
      match more {
        0 => {
          let z: Block128P = [[0, 0]; 16];
          (&(MmcsV7::b2_compress_p(TranscriptV7::init_v7_merkle_leaf(), z, 0, 1))) } ,
        _ => {
          (&(v7_rows_hash_loop(TranscriptV7::init_v7_merkle_leaf(), cur0, rows0, 0))) } ,
      }
    }

  fn leaf_hash_at_rows(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, target: Field) -> Digest64P {
      v7_rows_hash(select_rows(rows, lhs, target))
    }

  fn inject_maybe(rows: Lists::List<Lists::List<U64P>>, lhs: Lists::List<Field>, lh: Field, d: Digest64P) -> Digest64P {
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
                  assert_eq!(assert_same_rows_p(xr, yr), 1);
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

  fn frontier_leaves(indices: Lists::List<Lists::List<Field>>, rows: Lists::List<Lists::List<Lists::List<U64P>>>,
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
                  assert_eq!(assert_same_rows_p(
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

  fn mmcs_verify_multi_v7(cap: ProofDeserializeV7::MerkleCap64, rows: Lists::List<Lists::List<Lists::List<U64P>>>,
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

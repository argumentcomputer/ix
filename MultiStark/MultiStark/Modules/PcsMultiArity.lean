import Aiur.Modules.Frontend

/-! # MultiStark multi-arity outer-hop module `Pcs` (`PcsMultiArity`)

Dedicated multi-arity Protocol `v6` FRI polynomial commitment verifier over
$\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$ with multilinear tensor
FRI batching (`FriBatching::Tensor`), supporting:
* per-round folding arity `max_log_arity ∈ {1, 2, 3}` (2-ary, 4-ary, and 8-ary
  via iterated binary `fri_fold2` / `fri_fold4_list` / `fri_fold8_list`),
* non-constant final polynomials (`log_final_poly_len ∈ {0, 8}` — up to 256
  coefficients evaluated by Horner's rule at the bit-reversed final domain point),
* exact `beta^(2^la)` roll-in weights and per-round `log_arity` transcript
  absorption matching `multi-stark/src/p3_adapter/fri_batching.rs` and
  `CertiFri/MultiArity.lean`,
* existing `Mmcs::mmcs_verify_multi` without modifying `Mmcs.lean` or `Pcs.lean`.

This module defines `module Pcs { ... }` as a drop-in substitute for
`MultiStark.Source.pcs` when composing outer-hop shrinker programs
(`MultiStark.StarkShrinkNarrow`), leaving `Pcs.lean` and pinned `ixvm` /
`aggregation` keys 100% untouched. -/

namespace MultiStark.Source

def pcsMultiArity : Aiur.Modules.Program Nat := aiur⟦
module Pcs {
  inline fn eg3_add(a: ProofDeserialize::Ext, b: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Goldilocks::eg_add(a, b)
    }

  inline fn eg3_sub(a: ProofDeserialize::Ext, b: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Goldilocks::eg_sub(a, b)
    }

  inline fn eg3_neg(a: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Goldilocks::eg_neg(a)
    }

  inline fn eg3_mul(a: ProofDeserialize::Ext, b: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Goldilocks::eg_mul(a, b)
    }

  fn eg3_inv_nonzero(a: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Goldilocks::eg_inv_nonzero(a)
    }

  inline fn eg3_div_nonzero(a: ProofDeserialize::Ext, b: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      eg3_mul(a, eg3_inv_nonzero(b))
    }

  inline fn eg3_eq(a: ProofDeserialize::Ext, b: ProofDeserialize::Ext) -> Field {
      Goldilocks::eg_eq(a, b)
    }

  enum FrontierNode { Mk(Field, Lists::List<Field>, Lists::List<Lists::List<UInt64::U64>>, ProofDeserialize::DigestP) }

  -- A height, its remaining opening weights, and the reduced openings at
  -- `ζ`, at `ζ·g` and, under stage-1 pinning, at `z₀`.
  enum Bucket { Mk(Field, Lists::List<ProofDeserialize::Ext>, ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext) }

  enum RollBucket { Mk(Field, ProofDeserialize::Ext) }

  enum HeightInfo { Mk(Field, ProofDeserialize::Ext, Goldilocks::Goldilocks) }

  fn compress_ordered(bit: Field, d: ProofDeserialize::DigestP, s: ProofDeserialize::DigestP) -> ProofDeserialize::DigestP {
      match bit {
        0 => {  Mmcs::mmcs_compress(d, s) } ,
        _ => {  Mmcs::mmcs_compress(s, d) } ,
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

  fn select_rows(rows: Lists::List<Lists::List<UInt64::U64>>, lhs: Lists::List<Field>, target: Field) -> Lists::List<Lists::List<UInt64::U64>> {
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

  fn select_rows_le(rows: Lists::List<Lists::List<UInt64::U64>>, lhs: Lists::List<Field>, target: Field) -> Lists::List<Lists::List<UInt64::U64>> {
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

  fn rows_pop(cur: Lists::List<UInt64::U64>, rows: Lists::List<Lists::List<UInt64::U64>>) -> (UInt64::U64, Lists::List<UInt64::U64>, Lists::List<Lists::List<UInt64::U64>>, Field) {
      match (*(cur)) {
        Lists::Node::Cons(x, rest) => {
          assert_eq!(Goldilocks::gl_lt_p(x), 1);
          (x, rest, rows, 1) } ,
        Lists::Node::Nil => {  match (*(rows)) {
          Lists::Node::Nil => {  ([UInt8::BYTE_0; 8], cur, rows, 0) } ,
          Lists::Node::Cons(r, rrest) => {  rows_pop(r, rrest) } ,
        } } ,
      }
    }

  fn leaf_hash_at(rows: Lists::List<Lists::List<UInt64::U64>>, lhs: Lists::List<Field>, target: Field) -> ProofDeserialize::DigestP {
      (&(StarkHash::b3_to_digest(StarkHash::b3_rows(select_rows(rows, lhs, target)))))
    }

  fn inject_maybe(rows: Lists::List<Lists::List<UInt64::U64>>, lhs: Lists::List<Field>, lh: Field, d: ProofDeserialize::DigestP) -> ProofDeserialize::DigestP {
      match has_height(lhs, lh) {
        0 => {  d } ,
        _ => {  Mmcs::mmcs_compress(d, leaf_hash_at(rows, lhs, lh)) } ,
      }
    }

  fn bits_to_num(bits: Lists::List<Field>) -> Field {
      match (*(bits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(b, rest) => {  b + 2 * bits_to_num(rest) } ,
      }
    }

  fn glist_rev(l: Lists::List<Field>, acc: Lists::List<Field>) -> Lists::List<Field> {
      match (*(l)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(b, rest) => {  glist_rev(rest, (&(Lists::Node::Cons(b, acc)))) } ,
      }
    }

  fn exp_by_bits(base: Goldilocks::Goldilocks, bits: Lists::List<Field>) -> Goldilocks::Goldilocks {
      match (*(bits)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(b, rest) => {
          let half = exp_by_bits(Goldilocks::gl_mul(base, base), rest);
          match b {
            0 => {  half } ,
            _ => {  Goldilocks::gl_mul(base, half) } ,
          } } ,
      }
    }

  fn fri_fold2(index_bits: Lists::List<Field>, log_height: Field, beta: ProofDeserialize::Ext, e0: ProofDeserialize::Ext, e1: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      let g = StarkVerifier::two_adic_gen(log_height + 1);
      let s = exp_by_bits(g, glist_rev(index_bits, (&(Lists::Node::Nil))));
      let inv_2s = Goldilocks::gl_inv_nonzero(Goldilocks::gl_add(s, s));
      let t1 = [Goldilocks::gl_mul(Goldilocks::gl_add(e0[0], e1[0]), 9223372034707292161),
                Goldilocks::gl_mul(Goldilocks::gl_add(e0[1], e1[1]), 9223372034707292161),
                Goldilocks::gl_mul(Goldilocks::gl_add(e0[2], e1[2]), 9223372034707292161)];
      let diff_div = [Goldilocks::gl_mul(Goldilocks::gl_sub(e0[0], e1[0]), inv_2s),
                      Goldilocks::gl_mul(Goldilocks::gl_sub(e0[1], e1[1]), inv_2s),
                      Goldilocks::gl_mul(Goldilocks::gl_sub(e0[2], e1[2]), inv_2s)];
      eg3_add(t1, eg3_mul(beta, diff_div))
    }

  -- 2-ary fold over an exact 2-element coset row.
  fn fri_fold2_list(idrest: Lists::List<Field>, log_folded: Field, beta: ProofDeserialize::Ext,
        evals: Lists::List<ProofDeserialize::Ext>) -> ProofDeserialize::Ext {
      let &Lists::Node::Cons(e0, r1) = evals;
      let &Lists::Node::Cons(e1, r2) = r1;
      let Lists::Node::Nil = (*(r2));
      fri_fold2(idrest, log_folded, beta, e0, e1)
    }

  -- 4-ary fold over an exact 4-element coset row (`CertiFri/MultiArity.lean:foldRowMulti`).
  fn fri_fold4_list(idrest: Lists::List<Field>, log_folded: Field, beta: ProofDeserialize::Ext,
        evals: Lists::List<ProofDeserialize::Ext>) -> ProofDeserialize::Ext {
      let &Lists::Node::Cons(e0, r1) = evals;
      let &Lists::Node::Cons(e1, r2) = r1;
      let &Lists::Node::Cons(e2, r3) = r2;
      let &Lists::Node::Cons(e3, r4) = r3;
      let Lists::Node::Nil = (*(r4));
      let f0 = fri_fold2((&(Lists::Node::Cons(0, idrest))), log_folded + 1, beta, e0, e1);
      let f1 = fri_fold2((&(Lists::Node::Cons(1, idrest))), log_folded + 1, beta, e2, e3);
      fri_fold2(idrest, log_folded, eg3_mul(beta, beta), f0, f1)
    }

  -- 8-ary fold over an exact 8-element coset row (`CertiFri/MultiArity.lean:foldRowMulti`).
  fn fri_fold8(idrest: Lists::List<Field>, log_folded: Field, beta: ProofDeserialize::Ext,
        evals: Lists::List<ProofDeserialize::Ext>) -> ProofDeserialize::Ext {
      let &Lists::Node::Cons(e0, r1) = evals;
      let &Lists::Node::Cons(e1, r2) = r1;
      let &Lists::Node::Cons(e2, r3) = r2;
      let &Lists::Node::Cons(e3, r4) = r3;
      let &Lists::Node::Cons(e4, r5) = r4;
      let &Lists::Node::Cons(e5, r6) = r5;
      let &Lists::Node::Cons(e6, r7) = r6;
      let &Lists::Node::Cons(e7, r8) = r7;
      let Lists::Node::Nil = (*(r8));
      let id0 = (&(Lists::Node::Cons(0, idrest)));
      let id1 = (&(Lists::Node::Cons(1, idrest)));
      let f0 = fri_fold2((&(Lists::Node::Cons(0, id0))), log_folded + 2, beta, e0, e1);
      let f1 = fri_fold2((&(Lists::Node::Cons(1, id0))), log_folded + 2, beta, e2, e3);
      let f2 = fri_fold2((&(Lists::Node::Cons(0, id1))), log_folded + 2, beta, e4, e5);
      let f3 = fri_fold2((&(Lists::Node::Cons(1, id1))), log_folded + 2, beta, e6, e7);
      let beta2 = eg3_mul(beta, beta);
      let g0 = fri_fold2(id0, log_folded + 1, beta2, f0, f1);
      let g1 = fri_fold2(id1, log_folded + 1, beta2, f2, f3);
      fri_fold2(idrest, log_folded, eg3_mul(beta2, beta2), g0, g1)
    }

  -- Insert `val` at 0-based position `idx` into the `2^la - 1` siblings (`placeRowMulti`).
  fn insert_at(idx: Field, val: ProofDeserialize::Ext, sibs: Lists::List<ProofDeserialize::Ext>)
        -> Lists::List<ProofDeserialize::Ext> {
      match idx {
        0 => {  (&(Lists::Node::Cons(val, sibs))) } ,
        _ => {
          let &Lists::Node::Cons(s, srest) = sibs;
          (&(Lists::Node::Cons(s, insert_at(idx - 1, val, srest)))) } ,
      }
    }

  -- Flatten `2^la` extension elements into `3 * 2^la` little-endian `U64` limbs for MMCS.
  fn flatten_ext_list(es: Lists::List<ProofDeserialize::Ext>) -> Lists::List<UInt64::U64> {
      match (*(es)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(e, rest) => {
          (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e[0]),
            (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e[1]),
            (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e[2]),
              flatten_ext_list(rest)))))))))) } ,
      }
    }

  -- Evaluate lowest-degree-first `final_poly` coefficients at base-field point `x`
  -- by Horner's rule (`CertiFri/Poly.lean:horner`, `p3_field::HornerIter::horner`).
  fn eval_final_poly(coeffs: Lists::List<ProofDeserialize::Ext>, x: Goldilocks::Goldilocks)
        -> ProofDeserialize::Ext {
      match (*(coeffs)) {
        Lists::Node::Nil => {  [0, 0, 0] } ,
        Lists::Node::Cons(c, rest) => {
          let acc = eval_final_poly(rest, x);
          [Goldilocks::gl_add(Goldilocks::gl_mul(acc[0], x), c[0]),
           Goldilocks::gl_add(Goldilocks::gl_mul(acc[1], x), c[1]),
           Goldilocks::gl_add(Goldilocks::gl_mul(acc[2], x), c[2])] } ,
      }
    }

  -- Validate every round's `log_arity` (`1 <= la <= max_log_arity`) and return
  -- `(arities, sum(arities))`.
  fn extract_log_arities(steps: Lists::List<ProofDeserialize::CommitPhaseMultiStep>, max_log_arity: Field)
        -> (Lists::List<Field>, Field) {
      match (*(steps)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), 0) } ,
        Lists::Node::Cons(s, rest) => {
          let ProofDeserialize::CommitPhaseMultiStep::Mk(la_u8, _sibs, _proof) = s;
          let la = UInt8::to_field(la_u8);
          assert_eq!(UInt32::less_than_fields(0, la), 1,
            "fri: round log_arity must be >= 1");
          assert_eq!(UInt32::less_than_fields(la, max_log_arity + 1), 1,
            "fri: round log_arity exceeds max_log_arity");
          let (tail, sum_rest) = extract_log_arities(rest, max_log_arity);
          ((&(Lists::Node::Cons(la, tail))), la + sum_rest) } ,
      }
    }

  -- Minimum of two `< 2^32` field values.
  fn min2(a: Field, b: Field) -> Field {
      match UInt32::less_than_fields(a, b) {
        1 => { a } ,
        _ => { b } ,
      }
    }

  -- Exact element-wise equality of two `Lists::List<Field>` values (`1` iff equal, else `0`).
  fn nat_list_eq(xs: Lists::List<Field>, ys: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {
          match (*(ys)) {
            Lists::Node::Nil => { 1 } ,
            _ => { 0 } ,
          } } ,
        Lists::Node::Cons(x, xr) => {
          match (*(ys)) {
            Lists::Node::Nil => { 0 } ,
            Lists::Node::Cons(y, yr) => {
              Fields::is_zero(x - y) * nat_list_eq(xr, yr) } ,
          } } ,
      }
    }

  -- Canonical FRI fold schedule loop (`Cryptix.CertiFRI.foldScheduleFrom`): folds strictly descending
  -- pending heights from `h` down to `lfh` under per-round cap `mla`.
  fn fold_schedule_from(lfh: Field, mla: Field, h: Field, pending: Lists::List<Field>)
        -> Lists::List<Field> {
      match UInt32::less_than_fields(lfh, h) {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let to_target = h - lfh;
          match (*(pending)) {
            Lists::Node::Nil => {
              let la = min2(to_target, mla);
              (&(Lists::Node::Cons(la, fold_schedule_from(lfh, mla, h - la, pending)))) } ,
            Lists::Node::Cons(next, ptail) => {
              assert_eq!(UInt32::less_than_fields(next, h), 1,
                "fri: fold_schedule heights must be strictly descending");
              let la = min2(min2(h - next, to_target), mla);
              let folded = h - la;
              let pending2 = match Fields::is_zero(next - folded) {
                1 => { ptail } ,
                _ => { pending } ,
              };
              (&(Lists::Node::Cons(la, fold_schedule_from(lfh, mla, folded, pending2)))) } ,
          } } ,
      }
    }

  -- Canonical FRI fold schedule (`Cryptix.CertiFRI.foldSchedule`): derives the unique per-round
  -- log-arity list from strictly descending `hs`, final height `lfh`, and cap `mla`.
  fn fold_schedule(hs: Lists::List<Field>, lfh: Field, mla: Field) -> Lists::List<Field> {
      match (*(hs)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(tallest, rest) => {
          fold_schedule_from(lfh, mla, tallest, rest) } ,
      }
    }

  -- Multilinear tensor FRI batching helpers (`FriBatching::Tensor`).
  inline fn max2(a: Field, b: Field) -> Field {
      match UInt32::less_than_fields(a, b) {
        1 => { b } ,
        _ => { a } ,
      }
    }

  fn round_max_width(round: ProofDeserialize::OpenedRound, acc: Field) -> Field {
      match (*(round)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(row0, _mrest) = mat;
          round_max_width(rest, max2(acc, Lists::length(row0))) } ,
      }
    }

  fn openings_at_height(target_h: Field, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_opt: ProofDeserialize::PreprocessedOpt,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>, pinning: Field) -> Field {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          0 } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          let rest = openings_at_height(target_h, log_blowup, ld_rest, prep_opt, pi_rest, pinning);
          match Fields::is_zero(UInt8::to_field(ld) + log_blowup - target_h) {
            1 => {
              let p_add = match prep_opt {
                ProofDeserialize::PreprocessedOpt::NoPreprocessed => { 0 } ,
                ProofDeserialize::PreprocessedOpt::SomePreprocessed(_r) => {
                  match pi {
                    SystemDeserialize::OptIdx::NoIdx => { 0 } ,
                    SystemDeserialize::OptIdx::SomeIdx(_j) => { 2 + pinning } ,
                  } } ,
              };
              5 + pinning + p_add + rest } ,
            _ => { rest } ,
          } } ,
      }
    }

  fn max_openings_across_heights(hs: Lists::List<Field>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_opt: ProofDeserialize::PreprocessedOpt,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>, pinning: Field, acc: Field) -> Field {
      match (*(hs)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(h, rest) => {
          let c = openings_at_height(h, log_blowup, log_degrees, prep_opt, prep_indices, pinning);
          max_openings_across_heights(rest, log_blowup, log_degrees, prep_opt, prep_indices, pinning, max2(acc, c)) } ,
      }
    }

  fn tensor_num_challenges_loop(n: Field, pow: Field, k: Field) -> Field {
      match UInt32::less_than_fields(pow, n) {
        1 => { tensor_num_challenges_loop(n, pow + pow, k + 1) } ,
        _ => { k } ,
      }
    }

  inline fn tensor_num_challenges(n: Field) -> Field {
      tensor_num_challenges_loop(n, 1, 0)
    }

  fn sample_ext_n(input: Bytes::Stream, output: Bytes::Stream, n: Field)
        -> (Lists::List<ProofDeserialize::Ext>, Bytes::Stream, Bytes::Stream) {
      match n {
        0 => { ((&(Lists::Node::Nil)), input, output) } ,
        _ => {
          let (c0, c1, c2, i1, o1) = Transcript::ch_sample_ext(input, output);
          let (rest, i2, o2) = sample_ext_n(i1, o1, n - 1);
          ((&(Lists::Node::Cons([Goldilocks::gl_val(c0), Goldilocks::gl_val(c1), Goldilocks::gl_val(c2)], rest))), i2, o2) } ,
      }
    }

  fn scale_ext_list(ws: Lists::List<ProofDeserialize::Ext>, r: ProofDeserialize::Ext) -> Lists::List<ProofDeserialize::Ext> {
      match (*(ws)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(w, rest) => {
          (&(Lists::Node::Cons(eg3_mul(w, r), scale_ext_list(rest, r)))) } ,
      }
    }

  fn take_ext_list(ws: Lists::List<ProofDeserialize::Ext>, n: Field) -> Lists::List<ProofDeserialize::Ext> {
      match n {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let &Lists::Node::Cons(w, rest) = ws;
          (&(Lists::Node::Cons(w, take_ext_list(rest, n - 1)))) } ,
      }
    }

  fn tensor_weights_loop(chals: Lists::List<ProofDeserialize::Ext>, ws: Lists::List<ProofDeserialize::Ext>, cur_len: Field, target: Field) -> Lists::List<ProofDeserialize::Ext> {
      match (*(chals)) {
        Lists::Node::Nil => { ws } ,
        Lists::Node::Cons(r, rest) => {
          let rem = target - cur_len;
          match UInt32::less_than_fields(cur_len, rem) {
            1 => {
              let scaled = scale_ext_list(ws, r);
              tensor_weights_loop(rest, Lists::concat(ws, scaled), cur_len + cur_len, target) } ,
            _ => {
              let scaled = scale_ext_list(take_ext_list(ws, rem), r);
              Lists::concat(ws, scaled) } ,
          } } ,
      }
    }

  inline fn tensor_weights(chals: Lists::List<ProofDeserialize::Ext>, len: Field) -> Lists::List<ProofDeserialize::Ext> {
      match len {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => { tensor_weights_loop(chals, (&(Lists::Node::Cons([1, 0, 0], (&(Lists::Node::Nil))))), 1, len) } ,
      }
    }

  fn ro_fold_1pt(p_x: Lists::List<UInt64::U64>, p_z: Lists::List<ProofDeserialize::Ext>,
        col_ws: Lists::List<ProofDeserialize::Ext>) -> ProofDeserialize::Ext {
      match (*(p_x)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(p_z));
          [0, 0, 0] } ,
        Lists::Node::Cons(lane, pxr) => {
          let &Lists::Node::Cons(pz, pzr) = p_z;
          let &Lists::Node::Cons(w, wr) = col_ws;
          let s = ro_fold_1pt(pxr, pzr, wr);
          let v = ProofDeserialize::limb_to_field(lane);
          eg3_add(eg3_mul(w, [Goldilocks::gl_sub(pz[0], v), pz[1], pz[2]]), s) } ,
      }
    }

  fn ro_fold_2pt(p_x: Lists::List<UInt64::U64>, pz0: Lists::List<ProofDeserialize::Ext>,
        pz1: Lists::List<ProofDeserialize::Ext>, col_ws: Lists::List<ProofDeserialize::Ext>)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext) {
      match (*(p_x)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pz0));
          let Lists::Node::Nil = (*(pz1));
          ([0, 0, 0], [0, 0, 0]) } ,
        Lists::Node::Cons(lane, pxr) => {
          let &Lists::Node::Cons(z0, r0) = pz0;
          let &Lists::Node::Cons(z1, r1) = pz1;
          let &Lists::Node::Cons(w, wr) = col_ws;
          let (s0, s1) = ro_fold_2pt(pxr, r0, r1, wr);
          let v = ProofDeserialize::limb_to_field(lane);
          (eg3_add(eg3_mul(w, [Goldilocks::gl_sub(z0[0], v), z0[1], z0[2]]), s0),
           eg3_add(eg3_mul(w, [Goldilocks::gl_sub(z1[0], v), z1[1], z1[2]]), s1)) } ,
      }
    }

  fn ext_row_onto(row: Lists::List<ProofDeserialize::Ext>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(row)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(e, rest) => {
          StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(e[0]),
            StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(e[1]),
              StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(e[2]), ext_row_onto(rest, tail)))) } ,
      }
    }

  fn points_onto(pts: Lists::List<Lists::List<ProofDeserialize::Ext>>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(pts)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(row, rest) => {  ext_row_onto(row, points_onto(rest, tail)) } ,
      }
    }

  fn round_onto(round: ProofDeserialize::OpenedRound, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(round)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(mat, rest) => {  points_onto(mat, round_onto(rest, tail)) } ,
      }
    }

  inline fn prep_onto(prep_opt: ProofDeserialize::PreprocessedOpt, tail: Bytes::Stream) -> Bytes::Stream {
      match prep_opt {
        ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  tail } ,
        ProofDeserialize::PreprocessedOpt::SomePreprocessed(round) => {  round_onto(round, tail) } ,
      }
    }

  -- Absorb each commit-phase step's actual `log_arity` as a little-endian `u64`
  -- limb (`Val::from_usize(log_arity)` in `fri_batching.rs:522-524`).
  fn obs_log_arities(input: Bytes::Stream, steps: Lists::List<ProofDeserialize::CommitPhaseMultiStep>) -> Bytes::Stream {
      match (*(steps)) {
        Lists::Node::Nil => {  input } ,
        Lists::Node::Cons(s, rest) => {
          let ProofDeserialize::CommitPhaseMultiStep::Mk(la, _sibs, _proof) = s;
          obs_log_arities(StarkVerifier::snoc_b8(input, [la, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]), rest) } ,
      }
    }

  fn pcs_check_witness(input: Bytes::Stream, witness: UInt64::U64, bits: Field) -> (Bytes::Stream, Bytes::Stream) {
      assert_eq!(Goldilocks::gl_lt_p(witness), 1);
      match bits {
        0 => {
          assert_eq!(UInt64::is_zero(witness), 1);
          (input, (&(Lists::Node::Nil))) } ,
        _ => {
          let (pbits, i1, o1) = Transcript::ch_sample_bits(StarkVerifier::snoc_b8(input, witness), (&(Lists::Node::Nil)), bits);
          assert_eq!(bits_to_num(pbits), 0);
          (i1, o1) } ,
      }
    }

  fn pcs_betas(input: Bytes::Stream, comms: Lists::List<ProofDeserialize::MerkleCap>, witnesses: Lists::List<UInt64::U64>, bits: Field)
        -> (Lists::List<ProofDeserialize::Ext>, Bytes::Stream) {
      match (*(comms)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), input) } ,
        Lists::Node::Cons(c, rest) => {
          let &Lists::Node::Cons(w, wrest) = witnesses;
          let (i1, o1) = pcs_check_witness(StarkVerifier::snoc_cap(input, c), w, bits);
          let (b0, b1, b2, i2, _o) = Transcript::ch_sample_ext(i1, o1);
          let (bs, i3) = pcs_betas(i2, rest, wrest, bits);
          ((&(Lists::Node::Cons([Goldilocks::gl_val(b0), Goldilocks::gl_val(b1), Goldilocks::gl_val(b2)], bs))), i3) } ,
      }
    }

  fn heights_fit(log_degrees: Lists::List<UInt8::U8>, log_blowup: Field, log_gmax: Field, rem: Field) -> Field {
      match rem {
        0 => {  1 } ,
        _ => {
          let &Lists::Node::Cons(ld, rest) = log_degrees;
          UInt32::less_than_fields(UInt8::to_field(ld) + log_blowup, log_gmax + 1)
            * heights_fit(rest, log_blowup, log_gmax, rem - 1) } ,
      }
    }

  fn insert_height_desc(hs: Lists::List<Field>, lh: Field) -> Lists::List<Field> {
      match (*(hs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Cons(lh, (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(h, rest) => {
          match Fields::is_zero(h - lh) {
            1 => {  hs } ,
            _ => {
              match UInt32::less_than_fields(h, lh) {
                1 => {  (&(Lists::Node::Cons(lh, hs))) } ,
                _ => {  (&(Lists::Node::Cons(h, insert_height_desc(rest, lh)))) } ,
              } } ,
          } } ,
      }
    }

  fn collect_heights_desc(log_degrees: Lists::List<UInt8::U8>, log_blowup: Field, acc: Lists::List<Field>) -> Lists::List<Field> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(ld, rest) => {
          let lh = UInt8::to_field(ld) + log_blowup;
          collect_heights_desc(rest, log_blowup, insert_height_desc(acc, lh)) } ,
      }
    }

  fn build_init_buckets(hs: Lists::List<Field>, open_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(hs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          (&(Lists::Node::Cons(Bucket::Mk(h, open_ws, [0, 0, 0], [0, 0, 0], [0, 0, 0]), build_init_buckets(rest, open_ws)))) } ,
      }
    }

  fn build_height_infos(hs: Lists::List<Field>, log_blowup: Field, zeta: ProofDeserialize::Ext) -> Lists::List<HeightInfo> {
      match (*(hs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          let zn = eg3_mul(zeta, [StarkVerifier::two_adic_gen(h - log_blowup), 0, 0]);
          let g_h = StarkVerifier::two_adic_gen(h);
          (&(Lists::Node::Cons(HeightInfo::Mk(h, zn, g_h), build_height_infos(rest, log_blowup, zeta)))) } ,
      }
    }

  fn bucket_update_2pt(buckets: Lists::List<Bucket>, lh: Field, p_x: Lists::List<UInt64::U64>,
        pz0: Lists::List<ProofDeserialize::Ext>, pz1: Lists::List<ProofDeserialize::Ext>,
        col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let Bucket::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let &Lists::Node::Cons(w1, ow2) = ow1;
          let (s0, s1) = ro_fold_2pt(p_x, pz0, pz1, col_ws);
          let ro0_2 = eg3_add(ro0, eg3_mul(w0, s0));
          let ro1_2 = eg3_add(ro1, eg3_mul(w1, s1));
          (&(Lists::Node::Cons(Bucket::Mk(h, ow2, ro0_2, ro1_2, ro2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_2pt(rest, lh, p_x, pz0, pz1, col_ws)))) } ,
      }
    }

  fn bucket_update_1pt(buckets: Lists::List<Bucket>, lh: Field, p_x: Lists::List<UInt64::U64>,
        pz0: Lists::List<ProofDeserialize::Ext>, col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let Bucket::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let s0 = ro_fold_1pt(p_x, pz0, col_ws);
          let ro0_2 = eg3_add(ro0, eg3_mul(w0, s0));
          (&(Lists::Node::Cons(Bucket::Mk(h, ow1, ro0_2, ro1, ro2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_1pt(rest, lh, p_x, pz0, col_ws)))) } ,
      }
    }

  fn ro_fold_3pt(p_x: Lists::List<UInt64::U64>, pz0: Lists::List<ProofDeserialize::Ext>,
        pz1: Lists::List<ProofDeserialize::Ext>, pz2: Lists::List<ProofDeserialize::Ext>,
        col_ws: Lists::List<ProofDeserialize::Ext>)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext) {
      match (*(p_x)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pz0));
          let Lists::Node::Nil = (*(pz1));
          let Lists::Node::Nil = (*(pz2));
          ([0, 0, 0], [0, 0, 0], [0, 0, 0]) } ,
        Lists::Node::Cons(lane, pxr) => {
          let &Lists::Node::Cons(z0, r0) = pz0;
          let &Lists::Node::Cons(z1, r1) = pz1;
          let &Lists::Node::Cons(z2, r2) = pz2;
          let &Lists::Node::Cons(w, wr) = col_ws;
          let (s0, s1, s2) = ro_fold_3pt(pxr, r0, r1, r2, wr);
          let v = ProofDeserialize::limb_to_field(lane);
          (eg3_add(eg3_mul(w, [Goldilocks::gl_sub(z0[0], v), z0[1], z0[2]]), s0),
           eg3_add(eg3_mul(w, [Goldilocks::gl_sub(z1[0], v), z1[1], z1[2]]), s1),
           eg3_add(eg3_mul(w, [Goldilocks::gl_sub(z2[0], v), z2[1], z2[2]]), s2)) } ,
      }
    }

  fn bucket_update_3pt(buckets: Lists::List<Bucket>, lh: Field, p_x: Lists::List<UInt64::U64>,
        pz0: Lists::List<ProofDeserialize::Ext>, pz1: Lists::List<ProofDeserialize::Ext>,
        pz2: Lists::List<ProofDeserialize::Ext>, col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let Bucket::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let &Lists::Node::Cons(w1, ow2) = ow1;
          let &Lists::Node::Cons(w2, ow3) = ow2;
          let (s0, s1, s2) = ro_fold_3pt(p_x, pz0, pz1, pz2, col_ws);
          let ro0_2 = eg3_add(ro0, eg3_mul(w0, s0));
          let ro1_2 = eg3_add(ro1, eg3_mul(w1, s1));
          let ro2_2 = eg3_add(ro2, eg3_mul(w2, s2));
          (&(Lists::Node::Cons(Bucket::Mk(h, ow3, ro0_2, ro1_2, ro2_2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_3pt(rest, lh, p_x, pz0, pz1, pz2, col_ws)))) } ,
      }
    }

  fn finalize_buckets(buckets: Lists::List<Bucket>, infos: Lists::List<HeightInfo>,
        cur_bits: Lists::List<Field>, prev_h: Field, log_blowup: Field,
        zeta: ProofDeserialize::Ext, pinning: Field, z0: ProofDeserialize::Ext) -> Lists::List<RollBucket> {
      match (*(buckets)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(infos));
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(b, brest) => {
          let &Lists::Node::Cons(info, irest) = infos;
          let Bucket::Mk(h, _open_ws, ro0, ro1, ro2) = b;
          let HeightInfo::Mk(_hi_h, zn, g_h) = info;
          let bits_h = Lists::drop(cur_bits, prev_h - h);
          let x = Goldilocks::gl_mul(7, exp_by_bits(g_h, glist_rev(bits_h, (&(Lists::Node::Nil)))));
          let d0 = eg3_sub(zeta, [x, 0, 0]);
          let d1 = eg3_sub(zn, [x, 0, 0]);
          let q0 = eg3_inv_nonzero(d0);
          let q1 = eg3_inv_nonzero(d1);
          let ro01 = eg3_add(eg3_mul(q0, ro0), eg3_mul(q1, ro1));
          let ro = match pinning {
            0 => {  ro01 } ,
            1 => {  eg3_add(ro01, eg3_mul(eg3_inv_nonzero(eg3_sub(z0, [x, 0, 0])), ro2)) } ,
          };
          let _z = match Fields::is_zero(h - log_blowup) {
            1 => {  assert_eq!(eg3_eq(ro, [0, 0, 0]), 1); 1 } ,
            _ => {  1 } ,
          };
          (&(Lists::Node::Cons(RollBucket::Mk(h, ro),
            finalize_buckets(brest, irest, bits_h, h, log_blowup, zeta, pinning, z0)))) } ,
      }
    }

  fn prep_count(prep_opt: ProofDeserialize::PreprocessedOpt) -> Field {
      match prep_opt {
        ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  0 } ,
        ProofDeserialize::PreprocessedOpt::SomePreprocessed(_r) => {  1 } ,
      }
    }

  fn open_batch_2pt(buckets: Lists::List<Bucket>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<UInt64::U64>>,
        opened: ProofDeserialize::OpenedRound, col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(opened));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(mat, op_rest) = opened;
          let &Lists::Node::Cons(pz0, mat1) = mat;
          let &Lists::Node::Cons(pz1, mat2) = mat1;
          let Lists::Node::Nil = (*(mat2));
          let b = bucket_update_2pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, pz0, pz1, col_ws);
          open_batch_2pt(b, log_blowup, ld_rest, br_rest, op_rest, col_ws) } ,
      }
    }

  fn open_batch_3pt(buckets: Lists::List<Bucket>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<UInt64::U64>>,
        opened: ProofDeserialize::OpenedRound, col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(opened));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(mat, op_rest) = opened;
          let &Lists::Node::Cons(pz0, mat1) = mat;
          let &Lists::Node::Cons(pz1, mat2) = mat1;
          let &Lists::Node::Cons(pz2, mat3) = mat2;
          let Lists::Node::Nil = (*(mat3));
          let b = bucket_update_3pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, pz0, pz1, pz2, col_ws);
          open_batch_3pt(b, log_blowup, ld_rest, br_rest, op_rest, col_ws) } ,
      }
    }

  fn append_pin_rows(round: ProofDeserialize::OpenedRound, pins: Lists::List<Lists::List<ProofDeserialize::Ext>>)
        -> ProofDeserialize::OpenedRound {
      match (*(round)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pins));
          round } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(pin, pins_rest) = pins;
          let &Lists::Node::Cons(r0, mat1) = mat;
          let &Lists::Node::Cons(r1, mat2) = mat1;
          let Lists::Node::Nil = (*(mat2));
          (&(Lists::Node::Cons(
            (&(Lists::Node::Cons(r0, (&(Lists::Node::Cons(r1, (&(Lists::Node::Cons(pin, (&(Lists::Node::Nil))))))))))),
            append_pin_rows(rest, pins_rest)))) } ,
      }
    }

  fn open_quotient(buckets: Lists::List<Bucket>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<UInt64::U64>>,
        q_opened: ProofDeserialize::OpenedRound, col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(q_opened));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(qmat, qo_rest) = q_opened;
          let &Lists::Node::Cons(pz0, qmat_rest) = qmat;
          let Lists::Node::Nil = (*(qmat_rest));
          let b = bucket_update_1pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, pz0, col_ws);
          open_quotient(b, log_blowup, ld_rest, br_rest, qo_rest, col_ws) } ,
      }
    }

  fn open_prep(buckets: Lists::List<Bucket>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        base_rows: Lists::List<Lists::List<UInt64::U64>>, prep_round: ProofDeserialize::OpenedRound,
        col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(prep_round));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          match pi {
            SystemDeserialize::OptIdx::NoIdx => {
              open_prep(buckets, log_blowup, ld_rest, pi_rest, base_rows, prep_round, col_ws) } ,
            SystemDeserialize::OptIdx::SomeIdx(_j) => {
              let &Lists::Node::Cons(p_x, br_rest) = base_rows;
              let &Lists::Node::Cons(mat, pr_rest) = prep_round;
              let &Lists::Node::Cons(pz0, mat1) = mat;
              let &Lists::Node::Cons(pz1, mat2) = mat1;
              let Lists::Node::Nil = (*(mat2));
              let b = bucket_update_2pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, pz0, pz1, col_ws);
              open_prep(b, log_blowup, ld_rest, pi_rest, br_rest, pr_rest, col_ws) } ,
          } } ,
      }
    }

  fn open_prep_3pt(buckets: Lists::List<Bucket>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        base_rows: Lists::List<Lists::List<UInt64::U64>>, prep_round: ProofDeserialize::OpenedRound,
        col_ws: Lists::List<ProofDeserialize::Ext>) -> Lists::List<Bucket> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(prep_round));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          match pi {
            SystemDeserialize::OptIdx::NoIdx => {
              open_prep_3pt(buckets, log_blowup, ld_rest, pi_rest, base_rows, prep_round, col_ws) } ,
            SystemDeserialize::OptIdx::SomeIdx(_j) => {
              let &Lists::Node::Cons(p_x, br_rest) = base_rows;
              let &Lists::Node::Cons(mat, pr_rest) = prep_round;
              let &Lists::Node::Cons(pz0, mat1) = mat;
              let &Lists::Node::Cons(pz1, mat2) = mat1;
              let &Lists::Node::Cons(pz2, mat3) = mat2;
              let Lists::Node::Nil = (*(mat3));
              let b = bucket_update_3pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, pz0, pz1, pz2, col_ws);
              open_prep_3pt(b, log_blowup, ld_rest, pi_rest, br_rest, pr_rest, col_ws) } ,
          } } ,
      }
    }

  inline fn open_prep_batch(buckets: Lists::List<Bucket>, rows_p: Lists::List<Lists::List<UInt64::U64>>,
        prep_opt: ProofDeserialize::PreprocessedOpt, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        log_degrees: Lists::List<UInt8::U8>, log_blowup: Field, col_ws: Lists::List<ProofDeserialize::Ext>,
        pinning: Field) -> Lists::List<Bucket> {
      match prep_opt {
        ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  buckets } ,
        ProofDeserialize::PreprocessedOpt::SomePreprocessed(prep_round) => {
          match pinning {
            0 => {  open_prep(buckets, log_blowup, log_degrees, prep_indices, rows_p, prep_round, col_ws) } ,
            1 => {  open_prep_3pt(buckets, log_blowup, log_degrees, prep_indices, rows_p, prep_round, col_ws) } ,
          } } ,
      }
    }

  fn heights_all(log_degrees: Lists::List<UInt8::U8>, log_blowup: Field) -> Lists::List<Field> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(ld, rest) => {
          (&(Lists::Node::Cons(UInt8::to_field(ld) + log_blowup, heights_all(rest, log_blowup)))) } ,
      }
    }

  fn heights_max(hs: Lists::List<Field>) -> Field {
      match (*(hs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(h, rest) => {
          let m = heights_max(rest);
          match UInt32::less_than_fields(m, h) {
            0 => {  m } ,
            _ => {  h } ,
          } } ,
      }
    }

  fn heights_prep(log_degrees: Lists::List<UInt8::U8>, log_blowup: Field,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>) -> Lists::List<Field> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          match pi {
            SystemDeserialize::OptIdx::NoIdx => {  heights_prep(ld_rest, log_blowup, pi_rest) } ,
            SystemDeserialize::OptIdx::SomeIdx(_j) => {
              (&(Lists::Node::Cons(UInt8::to_field(ld) + log_blowup, heights_prep(ld_rest, log_blowup, pi_rest)))) } ,
          } } ,
      }
    }

  fn rollin(folded: ProofDeserialize::Ext, log_folded: Field, beta_pow: ProofDeserialize::Ext, ro_rest: Lists::List<RollBucket>) -> (ProofDeserialize::Ext, Lists::List<RollBucket>) {
      match (*(ro_rest)) {
        Lists::Node::Nil => {  (folded, ro_rest) } ,
        Lists::Node::Cons(b, rest) => {
          let RollBucket::Mk(h, ro) = b;
          match Fields::is_zero(h - log_folded) {
            1 => {  (eg3_add(folded, eg3_mul(beta_pow, ro)), rest) } ,
            _ => {  (folded, ro_rest) } ,
          } } ,
      }
    }

  -- Multi-arity query fold chain (`la ∈ {1, 2, 3}`), returning
  -- `(final_folded_eval, remaining_final_domain_bits, per_round_mmcs_rows)`.
  fn verify_query(folded: ProofDeserialize::Ext, betas: Lists::List<ProofDeserialize::Ext>,
        arities: Lists::List<Field>, openings: Lists::List<Lists::List<ProofDeserialize::Ext>>,
        domidx: Lists::List<Field>, log_cur: Field,
        ro_rest: Lists::List<RollBucket>, log_final: Field)
        -> (ProofDeserialize::Ext, Lists::List<Field>, Lists::List<Lists::List<UInt64::U64>>) {
      match (*(openings)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(betas));
          let Lists::Node::Nil = (*(arities));
          assert_eq!(Fields::is_zero(log_cur - log_final), 1);
          let Lists::Node::Nil = (*(ro_rest));
          (folded, domidx, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(sibs, op_rest) => {
          let &Lists::Node::Cons(beta, beta_rest) = betas;
          let &Lists::Node::Cons(la, la_rest) = arities;
          let (evals, folded1, beta_pow, idrest, log_folded) = match la {
            1 => {
              let &Lists::Node::Cons(b0, d1) = domidx;
              let lf = log_cur - 1;
              let ev = insert_at(b0, folded, sibs);
              let f1 = fri_fold2_list(d1, lf, beta, ev);
              let b2 = eg3_mul(beta, beta);
              (ev, f1, b2, d1, lf) } ,
            2 => {
              let &Lists::Node::Cons(b0, d1) = domidx;
              let &Lists::Node::Cons(b1, d2) = d1;
              let lf = log_cur - 2;
              let ev = insert_at(b0 + 2 * b1, folded, sibs);
              let f1 = fri_fold4_list(d2, lf, beta, ev);
              let b2 = eg3_mul(beta, beta);
              let b4 = eg3_mul(b2, b2);
              (ev, f1, b4, d2, lf) } ,
            3 => {
              let &Lists::Node::Cons(b0, d1) = domidx;
              let &Lists::Node::Cons(b1, d2) = d1;
              let &Lists::Node::Cons(b2, d3) = d2;
              let lf = log_cur - 3;
              let ev = insert_at(b0 + 2 * b1 + 4 * b2, folded, sibs);
              let f1 = fri_fold8(d3, lf, beta, ev);
              let b2p = eg3_mul(beta, beta);
              let b4p = eg3_mul(b2p, b2p);
              let b8p = eg3_mul(b4p, b4p);
              (ev, f1, b8p, d3, lf) } ,
          };
          let (folded2, ro_rest2) = rollin(folded1, log_folded, beta_pow, ro_rest);
          let (result, final_bits, rows) = verify_query(folded2, beta_rest, la_rest, op_rest, idrest, log_folded, ro_rest2, log_final);
          (result, final_bits, (&(Lists::Node::Cons(flatten_ext_list(evals), rows)))) } ,
      }
    }

  fn verify_one_query(idxbits: Lists::List<Field>, rows_s1: Lists::List<Lists::List<UInt64::U64>>,
        rows_s2: Lists::List<Lists::List<UInt64::U64>>, rows_q: Lists::List<Lists::List<UInt64::U64>>,
        rows_p: Lists::List<Lists::List<UInt64::U64>>, q_sibs: Lists::List<Lists::List<ProofDeserialize::Ext>>,
        init_buckets: Lists::List<Bucket>, height_infos: Lists::List<HeightInfo>,
        col_ws: Lists::List<ProofDeserialize::Ext>, stage1: ProofDeserialize::OpenedRound, stage2: ProofDeserialize::OpenedRound,
        q_opened: ProofDeserialize::OpenedRound, prep_opt: ProofDeserialize::PreprocessedOpt,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>, log_degrees: Lists::List<UInt8::U8>,
        zeta: ProofDeserialize::Ext, log_blowup: Field, log_gmax: Field, log_final_height: Field,
        betas: Lists::List<ProofDeserialize::Ext>, arities: Lists::List<Field>,
        final_poly: Lists::List<ProofDeserialize::Ext>,
        pinning: Field, z0: ProofDeserialize::Ext) -> Lists::List<Lists::List<UInt64::U64>> {
      let buckets = match pinning {
        0 => {  open_batch_2pt(init_buckets, log_blowup, log_degrees, rows_s1, stage1, col_ws) } ,
        1 => {  open_batch_3pt(init_buckets, log_blowup, log_degrees, rows_s1, stage1, col_ws) } ,
      };
      let buckets = open_batch_2pt(buckets, log_blowup, log_degrees, rows_s2, stage2, col_ws);
      let buckets = open_quotient(buckets, log_blowup, log_degrees, rows_q, q_opened, col_ws);
      let buckets = open_prep_batch(buckets, rows_p, prep_opt, prep_indices, log_degrees, log_blowup, col_ws, pinning);
      let roll_buckets = finalize_buckets(buckets, height_infos, idxbits, log_gmax, log_blowup, zeta, pinning, z0);

      let &Lists::Node::Cons(b0, ro_rest) = roll_buckets;
      let RollBucket::Mk(h0, folded_start) = b0;
      assert_eq!(Fields::is_zero(h0 - log_gmax), 1);
      let (folded, final_bits, fri_rows) = verify_query(
        folded_start, betas, arities, q_sibs, idxbits, log_gmax, ro_rest, log_final_height);

      let x = exp_by_bits(StarkVerifier::two_adic_gen(log_final_height),
        glist_rev(final_bits, (&(Lists::Node::Nil))));
      let final_eval = eval_final_poly(final_poly, x);
      assert_eq!(eg3_eq(final_eval, folded), 1);
      fri_rows
    }

  fn extract_step_sibs(steps: Lists::List<ProofDeserialize::CommitPhaseMultiStep>)
        -> Lists::List<Lists::List<Lists::List<ProofDeserialize::Ext>>> {
      match (*(steps)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(s, rest) => {
          let ProofDeserialize::CommitPhaseMultiStep::Mk(_la, sibs, _proof) = s;
          (&(Lists::Node::Cons(sibs, extract_step_sibs(rest)))) } ,
      }
    }

  fn peel_step_sibs(step_sibs: Lists::List<Lists::List<Lists::List<ProofDeserialize::Ext>>>)
        -> (Lists::List<Lists::List<ProofDeserialize::Ext>>, Lists::List<Lists::List<Lists::List<ProofDeserialize::Ext>>>) {
      match (*(step_sibs)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(sibs, rest) => {
          let &Lists::Node::Cons(q_sib, sibs_rest) = sibs;
          let (q_list, rem_list) = peel_step_sibs(rest);
          ((&(Lists::Node::Cons(q_sib, q_list))), (&(Lists::Node::Cons(sibs_rest, rem_list)))) } ,
      }
    }

  fn query_loop(indices: Lists::List<Lists::List<Field>>,
        s1rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        s2rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        qrows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        prows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>,
        step_sibs: Lists::List<Lists::List<Lists::List<ProofDeserialize::Ext>>>,
        init_buckets: Lists::List<Bucket>, height_infos: Lists::List<HeightInfo>,
        col_ws: Lists::List<ProofDeserialize::Ext>, stage1: ProofDeserialize::OpenedRound, stage2: ProofDeserialize::OpenedRound,
        q_opened: ProofDeserialize::OpenedRound, prep_opt: ProofDeserialize::PreprocessedOpt,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>, log_degrees: Lists::List<UInt8::U8>,
        zeta: ProofDeserialize::Ext, log_blowup: Field, log_gmax: Field, log_final_height: Field,
        betas: Lists::List<ProofDeserialize::Ext>, arities: Lists::List<Field>,
        final_poly: Lists::List<ProofDeserialize::Ext>,
        pinning: Field, z0: ProofDeserialize::Ext)
        -> Lists::List<Lists::List<Lists::List<UInt64::U64>>> {
      match (*(indices)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(s1rows));
          let Lists::Node::Nil = (*(s2rows));
          let Lists::Node::Nil = (*(qrows));
          let Lists::Node::Nil = (*(prows));
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(idxbits, irest) => {
          let &Lists::Node::Cons(rows_s1, s1rest) = s1rows;
          let &Lists::Node::Cons(rows_s2, s2rest) = s2rows;
          let &Lists::Node::Cons(rows_q, qrest) = qrows;
          let (rows_p, prest) = match prep_opt {
            ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  ((&(Lists::Node::Nil)), prows) } ,
            ProofDeserialize::PreprocessedOpt::SomePreprocessed(_r) => {
              let &Lists::Node::Cons(rp, rpr) = prows;
              (rp, rpr) } ,
          };
          let (q_sibs, next_step_sibs) = peel_step_sibs(step_sibs);
          let qrows_out = verify_one_query(idxbits, rows_s1, rows_s2, rows_q, rows_p, q_sibs,
            init_buckets, height_infos, col_ws, stage1, stage2, q_opened, prep_opt,
            prep_indices, log_degrees, zeta, log_blowup, log_gmax, log_final_height,
            betas, arities, final_poly, pinning, z0);
          (&(Lists::Node::Cons(qrows_out, query_loop(irest, s1rest, s2rest, qrest, prest, next_step_sibs,
            init_buckets, height_infos, col_ws, stage1, stage2, q_opened, prep_opt,
            prep_indices, log_degrees, zeta, log_blowup, log_gmax, log_final_height,
            betas, arities, final_poly, pinning, z0)))) } ,
      }
    }

  fn sample_query_indices(input: Bytes::Stream, output: Bytes::Stream, n: Field,
        log_gmax: Field) -> Lists::List<Lists::List<Field>> {
      match n {
        0 => {  (&(Lists::Node::Nil)) } ,
        _ => {
          let (bits, input2, output2) = Transcript::ch_sample_bits(input, output, log_gmax);
          (&(Lists::Node::Cons(bits, sample_query_indices(input2, output2, n - 1, log_gmax)))) } ,
      }
    }

  fn drop_index_bits(indices: Lists::List<Lists::List<Field>>, n: Field) -> Lists::List<Lists::List<Field>> {
      match (*(indices)) {
        Lists::Node::Nil => {  indices } ,
        Lists::Node::Cons(bits, rest) => {
          (&(Lists::Node::Cons(Lists::drop(bits, n), drop_index_bits(rest, n)))) } ,
      }
    }

  fn peel_round_rows(all_rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>)
        -> (Lists::List<Lists::List<Lists::List<UInt64::U64>>>, Lists::List<Lists::List<Lists::List<UInt64::U64>>>) {
      match (*(all_rows)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(qrows, rest) => {
          let &Lists::Node::Cons(r_row, qrest) = qrows;
          let (round_rows, rem_rows) = peel_round_rows(rest);
          ((&(Lists::Node::Cons((&(Lists::Node::Cons(r_row, (&(Lists::Node::Nil))))), round_rows))),
           (&(Lists::Node::Cons(qrest, rem_rows)))) } ,
      }
    }

  fn verify_commit_multi(steps: Lists::List<ProofDeserialize::CommitPhaseMultiStep>, comms: Lists::List<ProofDeserialize::MerkleCap>,
        all_rows: Lists::List<Lists::List<Lists::List<UInt64::U64>>>, indices: Lists::List<Lists::List<Field>>,
        log_cur: Field, max_log_arity: Field) -> Field {
      match (*(steps)) {
        Lists::Node::Nil => {  Fields::is_zero(Lists::length(comms)) } ,
        Lists::Node::Cons(s, srest) => {
          let &Lists::Node::Cons(c, crest) = comms;
          let ProofDeserialize::CommitPhaseMultiStep::Mk(la_u8, sibs, proof) = s;
          let la = UInt8::to_field(la_u8);
          assert_eq!(UInt32::less_than_fields(0, la), 1);
          assert_eq!(UInt32::less_than_fields(la, max_log_arity + 1), 1);
          assert_eq!(Lists::length(sibs), Lists::length(indices));
          let next_indices = drop_index_bits(indices, la);
          let lh = log_cur - la;
          let (round_rows, rem_rows) = peel_round_rows(all_rows);
          assert_eq!(Mmcs::mmcs_verify_multi(c, round_rows,
            (&(Lists::Node::Cons(lh, (&(Lists::Node::Nil))))), next_indices, proof, lh), 1);
          verify_commit_multi(srest, crest, rem_rows, next_indices, lh, max_log_arity) } ,
      }
    }

  inline fn pcs_fri_verify(post_zeta_input: Bytes::Stream, stage1: ProofDeserialize::OpenedRound, stage2: ProofDeserialize::OpenedRound,
        q_opened: ProofDeserialize::OpenedRound, prep_opt: ProofDeserialize::PreprocessedOpt, opening: ProofDeserialize::FriProof,
        s1c: ProofDeserialize::MerkleCap, s2c: ProofDeserialize::MerkleCap, qc: ProofDeserialize::MerkleCap, prep_commit: ProofDeserialize::MerkleCap,
        prep_indices: Lists::List<SystemDeserialize::OptIdx>, log_degrees: Lists::List<UInt8::U8>,
        zeta: ProofDeserialize::Ext, num_circuits: Field, log_blowup: Field, log_final_poly_len: Field,
        max_log_arity: Field, num_queries: Field, commit_pow_bits: Field,
        query_pow_bits: Field, pinning: Field, z0: ProofDeserialize::Ext,
        main_pins: Lists::List<Lists::List<ProofDeserialize::Ext>>,
        fixed_pins: Lists::List<Lists::List<ProofDeserialize::Ext>>) -> Field {
      let ProofDeserialize::FriProof::Mk(commit_phase_commits, pw, input_openings, commit_phase_openings,
        final_poly, qpw) = opening;
      let (stage1, prep_opt) = match pinning {
        0 => {  (stage1, prep_opt) } ,
        1 => {
          let prep_pinned = match prep_opt {
            ProofDeserialize::PreprocessedOpt::NoPreprocessed => {
              let Lists::Node::Nil = (*(fixed_pins));
              prep_opt } ,
            ProofDeserialize::PreprocessedOpt::SomePreprocessed(round) => {
              ProofDeserialize::PreprocessedOpt::SomePreprocessed(append_pin_rows(round, fixed_pins)) } ,
          };
          (append_pin_rows(stage1, main_pins), prep_pinned) } ,
      };
      let num_rounds = Lists::length(commit_phase_commits);

      assert_eq!(Fields::is_zero(Lists::length(pw) - num_rounds), 1);
      assert_eq!(Lists::length(input_openings), 3 + prep_count(prep_opt));
      assert_eq!(Fields::is_zero(Lists::length(commit_phase_openings) - num_rounds), 1);
      assert_eq!(UInt32::less_than_fields(0, max_log_arity), 1);
      assert_eq!(UInt32::less_than_fields(max_log_arity, 4), 1);
      assert_eq!(Lists::length(final_poly), StarkVerifier::pow2(log_final_poly_len));
      let (arities, total_red) = extract_log_arities(commit_phase_openings, max_log_arity);

      let obs = round_onto(stage1, round_onto(stage2, round_onto(q_opened,
        prep_onto(prep_opt, (&(Lists::Node::Nil))))));
      let input = Lists::concat(post_zeta_input, obs);

      let distinct_hs = collect_heights_desc(log_degrees, log_blowup, (&(Lists::Node::Nil)));
      let max_w = round_max_width(stage1, 0);
      let max_w = round_max_width(stage2, max_w);
      let max_w = round_max_width(q_opened, max_w);
      let max_w = match prep_opt {
        ProofDeserialize::PreprocessedOpt::NoPreprocessed => { max_w } ,
        ProofDeserialize::PreprocessedOpt::SomePreprocessed(pr) => { round_max_width(pr, max_w) } ,
      };
      let max_open = max_openings_across_heights(distinct_hs, log_blowup, log_degrees, prep_opt, prep_indices, pinning, 0);
      let k_col = tensor_num_challenges(max_w);
      let k_open = tensor_num_challenges(max_open);
      assert_eq!(UInt32::less_than_fields(k_col + k_open, 33), 1,
        "pcs: tensor challenge count exceeds 32");
      let (col_chals, input, output) = sample_ext_n(input, (&(Lists::Node::Nil)), k_col);
      let (open_chals, input, _output) = sample_ext_n(input, output, k_open);
      let col_weights = tensor_weights(col_chals, max_w);
      let open_weights = tensor_weights(open_chals, max_open);

      let (betas, input) = pcs_betas(input, commit_phase_commits, pw, commit_pow_bits);
      let input = Lists::concat(input, ext_row_onto(final_poly, (&(Lists::Node::Nil))));
      let input = obs_log_arities(input, commit_phase_openings);

      let (input, output) = pcs_check_witness(input, qpw, query_pow_bits);

      let log_final_height = log_blowup + log_final_poly_len;
      let log_gmax = total_red + log_final_height;

      assert_eq!(UInt32::less_than_fields(log_gmax, 33), 1);
      assert_eq!(heights_fit(log_degrees, log_blowup, log_gmax, num_circuits), 1);
      assert_eq!(nat_list_eq(arities, fold_schedule(distinct_hs, log_final_height, max_log_arity)), 1,
        "fri: non-canonical fold schedule");
      let indices = sample_query_indices(input, output, num_queries, log_gmax);
      let &Lists::Node::Cons(bo_s1, io1) = input_openings;
      let &Lists::Node::Cons(bo_s2, io2) = io1;
      let &Lists::Node::Cons(bo_q, io3) = io2;
      let ProofDeserialize::BatchMultiOpening::Mk(s1rows, s1proof) = bo_s1;
      let ProofDeserialize::BatchMultiOpening::Mk(s2rows, s2proof) = bo_s2;
      let ProofDeserialize::BatchMultiOpening::Mk(qrows, qproof) = bo_q;
      let hall = heights_all(log_degrees, log_blowup);
      assert_eq!(Mmcs::mmcs_verify_multi(s1c, s1rows, hall, indices, s1proof, log_gmax), 1);
      assert_eq!(Mmcs::mmcs_verify_multi(s2c, s2rows, hall, indices, s2proof, log_gmax), 1);
      assert_eq!(Mmcs::mmcs_verify_multi(qc, qrows, hall, indices, qproof, log_gmax), 1);
      let prows = match prep_opt {
        ProofDeserialize::PreprocessedOpt::NoPreprocessed => {
          let Lists::Node::Nil = (*(io3));
          (&(Lists::Node::Nil)) } ,
        ProofDeserialize::PreprocessedOpt::SomePreprocessed(_round) => {
          let &Lists::Node::Cons(bo_p, io4) = io3;
          let Lists::Node::Nil = (*(io4));
          let ProofDeserialize::BatchMultiOpening::Mk(pr, pproof) = bo_p;
          let ph = heights_prep(log_degrees, log_blowup, prep_indices);
          let lp = heights_max(ph);
          let pindices = drop_index_bits(indices, log_gmax - lp);
          assert_eq!(Mmcs::mmcs_verify_multi(prep_commit, pr, ph, pindices, pproof, lp), 1);
          pr } ,
      };
      let init_buckets = build_init_buckets(distinct_hs, open_weights);
      let height_infos = build_height_infos(distinct_hs, log_blowup, zeta);
      let step_sibs = extract_step_sibs(commit_phase_openings);
      let fri_rows = query_loop(indices, s1rows, s2rows, qrows, prows, step_sibs,
        init_buckets, height_infos, col_weights, stage1, stage2, q_opened, prep_opt,
        prep_indices, log_degrees, zeta, log_blowup, log_gmax, log_final_height,
        betas, arities, final_poly, pinning, z0);
      verify_commit_multi(commit_phase_openings, commit_phase_commits, fri_rows, indices, log_gmax, max_log_arity)
    }
}
⟧

end MultiStark.Source

import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` PCS / FRI Verifier over `GoldilocksExt5` (`PcsV7`)

Full multilinear tensor FRI (`FriBatching::Tensor`) + Stage-1 pinning (`z0`) verifier
over `GoldilocksExt5 = Fp[X] / (X^5 - 3)` and `BLAKE2b-512` (`ChallengerV7` + `MmcsMultiV7`):
- ZERO `Fp^3`, ZERO `BLAKE3`.
- Binary folding (`max_log_arity = 1`, `log_final_poly_len = 0`), `CDHZ25` query floor,
  `v7_linear_tensor_cap` check (`(k_col + k_open) * 2^log_gmax <= 2^33` for `lb=3` or `2^32` for `lb=4`).
- Exact `V7Ch` state threading across `col_chals`, `open_chals`, `betas`, `qpow`, and `query_indices`. -/

namespace MultiStark.V7

def pcsV7 : Aiur.Modules.Program Nat := aiur⟦
module PcsV7 {
  type U64 = UInt64::U64;
  type Ext5 = ProofDeserializeV7::Ext5;
  type Digest64P = ProofDeserializeV7::Digest64P;
  type MerkleCap64 = ProofDeserializeV7::MerkleCap64;
  type OpenedRound5 = ProofDeserializeV7::OpenedRound5;

  fn eg5_inv_nonzero(a: Ext5) -> Ext5 {
      GoldilocksExt5::eg5_inv_nonzero(a)
    }

  inline fn eg5_div_nonzero(a: Ext5, b: Ext5) -> Ext5 {
      GoldilocksExt5::eg5_mul(a, eg5_inv_nonzero(b))
    }

  -- A height, its remaining opening weights, and reduced openings at `ζ`, `ζ·g`, and `z0`.
  enum BucketV7 { Mk(Field, Lists::List<Ext5>, Ext5, Ext5, Ext5) }

  enum RollBucketV7 { Mk(Field, Ext5) }

  enum HeightInfoV7 { Mk(Field, Ext5, Goldilocks::Goldilocks) }

  -- Precomputed per-matrix OOD dot products `Σ w_j · p_{z_k, j}` and row width,
  -- turning per-query `Σ w_j · (p_{z_k, j} - p_{x, j})` into one base-field dot product
  -- `Σ p_{x, j} · w_j` subtracted from the precomputed OOD totals (100% algebraically identical).
  enum OodDot1 { Mk(Ext5, Field) }
  enum OodDot2 { Mk(Ext5, Ext5, Field) }
  enum OodDot3 { Mk(Ext5, Ext5, Ext5, Field) }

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

  -- Binary FRI fold step in `GoldilocksExt5`:
  -- `next = (e0 + e1) / 2 + beta * (e0 - e1) / (2 * s)`.
  fn fri_fold2_v7(index_bits: Lists::List<Field>, log_height: Field, beta: Ext5, e0: Ext5, e1: Ext5) -> Ext5 {
      let g = BatchVerifierV7::two_adic_gen(log_height + 1);
      let s = exp_by_bits(g, glist_rev(index_bits, (&(Lists::Node::Nil))));
      let inv_2s = Goldilocks::gl_inv_nonzero(Goldilocks::gl_add(s, s));
      let t1 = GoldilocksExt5::eg5_scale(9223372034707292161, GoldilocksExt5::eg5_add(e0, e1));
      let diff_div = GoldilocksExt5::eg5_scale(inv_2s, GoldilocksExt5::eg5_sub(e0, e1));
      GoldilocksExt5::eg5_add(t1, GoldilocksExt5::eg5_mul(beta, diff_div))
    }

  inline fn max2(a: Field, b: Field) -> Field {
      match UInt32::less_than_fields(a, b) {
        1 => { b } ,
        _ => { a } ,
      }
    }

  fn round_max_width(round: OpenedRound5, acc: Field) -> Field {
      match (*(round)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(row0, _mrest) = mat;
          round_max_width(rest, max2(acc, Lists::length(row0))) } ,
      }
    }

  -- Protocol `v7` always pins stage 1: stage 1 at 3 pts (`ζ, ζ·g, z0`), stage 2 at 2 pts (`ζ, ζ·g`),
  -- quotient at 1 pt (`ζ`), fixed trace (if present) at 3 pts (`ζ, ζ·g, z0`).
  fn openings_at_height(target_h: Field, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_opt: ProofDeserializeV7::PreprocessedOptV7,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>) -> Field {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          0 } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          let rest = openings_at_height(target_h, log_blowup, ld_rest, prep_opt, pi_rest);
          match Fields::is_zero(UInt8::to_field(ld) + log_blowup - target_h) {
            1 => {
              let p_add = match prep_opt {
                ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => { 0 } ,
                ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(_r) => {
                  match pi {
                    SystemDeserializeV7::OptIdxV7::NoIdx => { 0 } ,
                    SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => { 3 } ,
                  } } ,
              };
              6 + p_add + rest } ,
            _ => { rest } ,
          } } ,
      }
    }

  fn max_openings_across_heights(hs: Lists::List<Field>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_opt: ProofDeserializeV7::PreprocessedOptV7,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>, acc: Field) -> Field {
      match (*(hs)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(h, rest) => {
          let c = openings_at_height(h, log_blowup, log_degrees, prep_opt, prep_indices);
          max_openings_across_heights(rest, log_blowup, log_degrees, prep_opt, prep_indices, max2(acc, c)) } ,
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

  fn sample_ext5_n(ch: ChallengerV7::V7Ch, n: Field) -> (Lists::List<Ext5>, ChallengerV7::V7Ch) {
      match n {
        0 => { ((&(Lists::Node::Nil)), ch) } ,
        _ => {
          let (e, _ws, ch1) = ChallengerV7::ch_sample_ext5(ch);
          let (rest, ch2) = sample_ext5_n(ch1, n - 1);
          ((&(Lists::Node::Cons(e, rest))), ch2) } ,
      }
    }

  fn scale_ext5_list(ws: Lists::List<Ext5>, r: Ext5) -> Lists::List<Ext5> {
      match (*(ws)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(w, rest) => {
          (&(Lists::Node::Cons(GoldilocksExt5::eg5_mul(w, r), scale_ext5_list(rest, r)))) } ,
      }
    }

  fn take_ext5_list(ws: Lists::List<Ext5>, n: Field) -> Lists::List<Ext5> {
      match n {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let &Lists::Node::Cons(w, rest) = ws;
          (&(Lists::Node::Cons(w, take_ext5_list(rest, n - 1)))) } ,
      }
    }

  fn tensor_weights_loop(chals: Lists::List<Ext5>, ws: Lists::List<Ext5>, cur_len: Field, target: Field) -> Lists::List<Ext5> {
      match (*(chals)) {
        Lists::Node::Nil => { ws } ,
        Lists::Node::Cons(r, rest) => {
          let rem = target - cur_len;
          match UInt32::less_than_fields(cur_len, rem) {
            1 => {
              let scaled = scale_ext5_list(ws, r);
              tensor_weights_loop(rest, Lists::concat(ws, scaled), cur_len + cur_len, target) } ,
            _ => {
              let scaled = scale_ext5_list(take_ext5_list(ws, rem), r);
              Lists::concat(ws, scaled) } ,
          } } ,
      }
    }

  inline fn tensor_weights(chals: Lists::List<Ext5>, len: Field) -> Lists::List<Ext5> {
      match len {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => { tensor_weights_loop(chals, (&(Lists::Node::Cons([1, 0, 0, 0, 0], (&(Lists::Node::Nil))))), 1, len) } ,
      }
    }

  fn dot_ext5_ws(pz: Lists::List<Ext5>, col_ws: Lists::List<Ext5>, acc: Ext5, len: Field) -> (Ext5, Field) {
      match (*(pz)) {
        Lists::Node::Nil => { (acc, len) } ,
        Lists::Node::Cons(z, zr) => {
          let &Lists::Node::Cons(w, wr) = col_ws;
          dot_ext5_ws(zr, wr, GoldilocksExt5::eg5_add(acc, GoldilocksExt5::eg5_mul(w, z)), len + 1) } ,
      }
    }

  fn precompute_dots_1pt(round: OpenedRound5, col_ws: Lists::List<Ext5>) -> Lists::List<OodDot1> {
      match (*(round)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(pz0, m1) = mat;
          let Lists::Node::Nil = (*(m1));
          let (d0, len0) = dot_ext5_ws(pz0, col_ws, [0, 0, 0, 0, 0], 0);
          (&(Lists::Node::Cons(OodDot1::Mk(d0, len0), precompute_dots_1pt(rest, col_ws)))) } ,
      }
    }

  fn precompute_dots_2pt(round: OpenedRound5, col_ws: Lists::List<Ext5>) -> Lists::List<OodDot2> {
      match (*(round)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(pz0, m1) = mat;
          let &Lists::Node::Cons(pz1, m2) = m1;
          let Lists::Node::Nil = (*(m2));
          let (d0, len0) = dot_ext5_ws(pz0, col_ws, [0, 0, 0, 0, 0], 0);
          let (d1, len1) = dot_ext5_ws(pz1, col_ws, [0, 0, 0, 0, 0], 0);
          assert_eq!(len0, len1);
          (&(Lists::Node::Cons(OodDot2::Mk(d0, d1, len0), precompute_dots_2pt(rest, col_ws)))) } ,
      }
    }

  fn precompute_dots_3pt(round: OpenedRound5, col_ws: Lists::List<Ext5>) -> Lists::List<OodDot3> {
      match (*(round)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(mat, rest) => {
          let &Lists::Node::Cons(pz0, m1) = mat;
          let &Lists::Node::Cons(pz1, m2) = m1;
          let &Lists::Node::Cons(pz2, m3) = m2;
          let Lists::Node::Nil = (*(m3));
          let (d0, len0) = dot_ext5_ws(pz0, col_ws, [0, 0, 0, 0, 0], 0);
          let (d1, len1) = dot_ext5_ws(pz1, col_ws, [0, 0, 0, 0, 0], 0);
          let (d2, len2) = dot_ext5_ws(pz2, col_ws, [0, 0, 0, 0, 0], 0);
          assert_eq!(len0, len1);
          assert_eq!(len0, len2);
          (&(Lists::Node::Cons(OodDot3::Mk(d0, d1, d2, len0), precompute_dots_3pt(rest, col_ws)))) } ,
      }
    }

  -- 4-lane unrolled base-field × Ext5 dot product `Σ p_x[j] · col_ws[j]` (only 5 base muls/lane).
  fn ro_dot_base4(p_x: Lists::List<U64>, col_ws: Lists::List<Ext5>, acc: Ext5, len: Field) -> (Ext5, Field) {
      match (*(p_x)) {
        Lists::Node::Nil => { (acc, len) } ,
        Lists::Node::Cons(l0, r0) => {
          let &Lists::Node::Cons(w0, wr0) = col_ws;
          let v0 = ProofDeserializeV7::limb_to_field(l0);
          match (*(r0)) {
            Lists::Node::Nil => {
              ([acc[0] + v0 * w0[0], acc[1] + v0 * w0[1], acc[2] + v0 * w0[2],
                acc[3] + v0 * w0[3], acc[4] + v0 * w0[4]], len + 1) } ,
            Lists::Node::Cons(l1, r1) => {
              let &Lists::Node::Cons(w1, wr1) = wr0;
              let v1 = ProofDeserializeV7::limb_to_field(l1);
              match (*(r1)) {
                Lists::Node::Nil => {
                  ([acc[0] + v0 * w0[0] + v1 * w1[0],
                    acc[1] + v0 * w0[1] + v1 * w1[1],
                    acc[2] + v0 * w0[2] + v1 * w1[2],
                    acc[3] + v0 * w0[3] + v1 * w1[3],
                    acc[4] + v0 * w0[4] + v1 * w1[4]], len + 2) } ,
                Lists::Node::Cons(l2, r2) => {
                  let &Lists::Node::Cons(w2, wr2) = wr1;
                  let v2 = ProofDeserializeV7::limb_to_field(l2);
                  match (*(r2)) {
                    Lists::Node::Nil => {
                      ([acc[0] + v0 * w0[0] + v1 * w1[0] + v2 * w2[0],
                        acc[1] + v0 * w0[1] + v1 * w1[1] + v2 * w2[1],
                        acc[2] + v0 * w0[2] + v1 * w1[2] + v2 * w2[2],
                        acc[3] + v0 * w0[3] + v1 * w1[3] + v2 * w2[3],
                        acc[4] + v0 * w0[4] + v1 * w1[4] + v2 * w2[4]], len + 3) } ,
                    Lists::Node::Cons(l3, r3) => {
                      let &Lists::Node::Cons(w3, wr3) = wr2;
                      let v3 = ProofDeserializeV7::limb_to_field(l3);
                      let acc4: Ext5 = [
                        acc[0] + v0 * w0[0] + v1 * w1[0] + v2 * w2[0] + v3 * w3[0],
                        acc[1] + v0 * w0[1] + v1 * w1[1] + v2 * w2[1] + v3 * w3[1],
                        acc[2] + v0 * w0[2] + v1 * w1[2] + v2 * w2[2] + v3 * w3[2],
                        acc[3] + v0 * w0[3] + v1 * w1[3] + v2 * w2[3] + v3 * w3[3],
                        acc[4] + v0 * w0[4] + v1 * w1[4] + v2 * w2[4] + v3 * w3[4]
                      ];
                      ro_dot_base4(r3, wr3, acc4, len + 4) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn ext5_row_onto(row: Lists::List<Ext5>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(row)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(e, rest) => {
          BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(e[0]),
            BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(e[1]),
              BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(e[2]),
                BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(e[3]),
                  BatchVerifierV7::b8_onto(Goldilocks::gl_to_bytes(e[4]), ext5_row_onto(rest, tail)))))) } ,
      }
    }

  fn points_onto(pts: Lists::List<Lists::List<Ext5>>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(pts)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(row, rest) => {  ext5_row_onto(row, points_onto(rest, tail)) } ,
      }
    }

  fn round_onto(round: OpenedRound5, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(round)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(mat, rest) => {  points_onto(mat, round_onto(rest, tail)) } ,
      }
    }

  inline fn prep_onto(prep_opt: ProofDeserializeV7::PreprocessedOptV7, tail: Bytes::Stream) -> Bytes::Stream {
      match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {  tail } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(round) => {  round_onto(round, tail) } ,
      }
    }

  fn obs_log_arities_onto(comms: Lists::List<MerkleCap64>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(comms)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(_c, rest) => {
          let one_u64 = [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                         UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
          BatchVerifierV7::b8_onto(one_u64, obs_log_arities_onto(rest, tail)) } ,
      }
    }

  fn pcs_betas_v7(ch: ChallengerV7::V7Ch, comms: Lists::List<MerkleCap64>,
        witnesses: Lists::List<U64>, bits: Field) -> (Lists::List<Ext5>, ChallengerV7::V7Ch) {
      match (*(comms)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), ch) } ,
        Lists::Node::Cons(c, rest) => {
          let &Lists::Node::Cons(w, wrest) = witnesses;
          let ch1 = ChallengerV7::ch_observe_stream(ch, BatchVerifierV7::cap64_onto(c, (&(Lists::Node::Nil))));
          let ch2 = ChallengerV7::ch_check_witness(ch1, w, bits);
          let (beta, _bws, ch3) = ChallengerV7::ch_sample_ext5(ch2);
          let (bs, ch4) = pcs_betas_v7(ch3, rest, wrest, bits);
          ((&(Lists::Node::Cons(beta, bs))), ch4) } ,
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

  fn build_init_buckets(hs: Lists::List<Field>, open_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match (*(hs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          (&(Lists::Node::Cons(
            BucketV7::Mk(h, open_ws, [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]),
            build_init_buckets(rest, open_ws)))) } ,
      }
    }

  fn build_height_infos(hs: Lists::List<Field>, log_blowup: Field, zeta: Ext5) -> Lists::List<HeightInfoV7> {
      match (*(hs)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          let zn = GoldilocksExt5::eg5_scale(BatchVerifierV7::two_adic_gen(h - log_blowup), zeta);
          let g_h = BatchVerifierV7::two_adic_gen(h);
          (&(Lists::Node::Cons(HeightInfoV7::Mk(h, zn, g_h), build_height_infos(rest, log_blowup, zeta)))) } ,
      }
    }

  fn bucket_update_1pt(buckets: Lists::List<BucketV7>, lh: Field, p_x: Lists::List<U64>,
        d0: Ext5, exp_len: Field, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let BucketV7::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let (dx, got_len) = ro_dot_base4(p_x, col_ws, [0, 0, 0, 0, 0], 0);
          assert_eq!(got_len, exp_len);
          let s0 = GoldilocksExt5::eg5_sub(d0, dx);
          let ro0_2 = GoldilocksExt5::eg5_add(ro0, GoldilocksExt5::eg5_mul(w0, s0));
          (&(Lists::Node::Cons(BucketV7::Mk(h, ow1, ro0_2, ro1, ro2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_1pt(rest, lh, p_x, d0, exp_len, col_ws)))) } ,
      }
    }

  fn bucket_update_2pt(buckets: Lists::List<BucketV7>, lh: Field, p_x: Lists::List<U64>,
        d0: Ext5, d1: Ext5, exp_len: Field, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let BucketV7::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let &Lists::Node::Cons(w1, ow2) = ow1;
          let (dx, got_len) = ro_dot_base4(p_x, col_ws, [0, 0, 0, 0, 0], 0);
          assert_eq!(got_len, exp_len);
          let s0 = GoldilocksExt5::eg5_sub(d0, dx);
          let s1 = GoldilocksExt5::eg5_sub(d1, dx);
          let ro0_2 = GoldilocksExt5::eg5_add(ro0, GoldilocksExt5::eg5_mul(w0, s0));
          let ro1_2 = GoldilocksExt5::eg5_add(ro1, GoldilocksExt5::eg5_mul(w1, s1));
          (&(Lists::Node::Cons(BucketV7::Mk(h, ow2, ro0_2, ro1_2, ro2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_2pt(rest, lh, p_x, d0, d1, exp_len, col_ws)))) } ,
      }
    }

  fn bucket_update_3pt(buckets: Lists::List<BucketV7>, lh: Field, p_x: Lists::List<U64>,
        d0: Ext5, d1: Ext5, d2: Ext5, exp_len: Field, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      let &Lists::Node::Cons(b, rest) = buckets;
      let BucketV7::Mk(h, open_ws, ro0, ro1, ro2) = b;
      match Fields::is_zero(h - lh) {
        1 => {
          let &Lists::Node::Cons(w0, ow1) = open_ws;
          let &Lists::Node::Cons(w1, ow2) = ow1;
          let &Lists::Node::Cons(w2, ow3) = ow2;
          let (dx, got_len) = ro_dot_base4(p_x, col_ws, [0, 0, 0, 0, 0], 0);
          assert_eq!(got_len, exp_len);
          let s0 = GoldilocksExt5::eg5_sub(d0, dx);
          let s1 = GoldilocksExt5::eg5_sub(d1, dx);
          let s2 = GoldilocksExt5::eg5_sub(d2, dx);
          let ro0_2 = GoldilocksExt5::eg5_add(ro0, GoldilocksExt5::eg5_mul(w0, s0));
          let ro1_2 = GoldilocksExt5::eg5_add(ro1, GoldilocksExt5::eg5_mul(w1, s1));
          let ro2_2 = GoldilocksExt5::eg5_add(ro2, GoldilocksExt5::eg5_mul(w2, s2));
          (&(Lists::Node::Cons(BucketV7::Mk(h, ow3, ro0_2, ro1_2, ro2_2), rest))) } ,
        _ => {  (&(Lists::Node::Cons(b, bucket_update_3pt(rest, lh, p_x, d0, d1, d2, exp_len, col_ws)))) } ,
      }
    }

  fn finalize_buckets_v7(buckets: Lists::List<BucketV7>, infos: Lists::List<HeightInfoV7>,
        cur_bits: Lists::List<Field>, prev_h: Field, log_blowup: Field,
        zeta: Ext5, z0: Ext5) -> Lists::List<RollBucketV7> {
      match (*(buckets)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(infos));
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(b, brest) => {
          let &Lists::Node::Cons(info, irest) = infos;
          let BucketV7::Mk(h, _open_ws, ro0, ro1, ro2) = b;
          let HeightInfoV7::Mk(_hi_h, zn, g_h) = info;
          let bits_h = Lists::drop(cur_bits, prev_h - h);
          let x = Goldilocks::gl_mul(7, exp_by_bits(g_h, glist_rev(bits_h, (&(Lists::Node::Nil)))));
          let d0 = GoldilocksExt5::eg5_sub(zeta, [x, 0, 0, 0, 0]);
          let d1 = GoldilocksExt5::eg5_sub(zn, [x, 0, 0, 0, 0]);
          let d2 = GoldilocksExt5::eg5_sub(z0, [x, 0, 0, 0, 0]);
          let q0 = eg5_inv_nonzero(d0);
          let q1 = eg5_inv_nonzero(d1);
          let q2 = eg5_inv_nonzero(d2);
          let ro01 = GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_mul(q0, ro0), GoldilocksExt5::eg5_mul(q1, ro1));
          let ro = GoldilocksExt5::eg5_add(ro01, GoldilocksExt5::eg5_mul(q2, ro2));
          let _z = match Fields::is_zero(h - log_blowup) {
            1 => {  assert_eq!(GoldilocksExt5::eg5_eq(ro, [0, 0, 0, 0, 0]), 1); 1 } ,
            _ => {  1 } ,
          };
          (&(Lists::Node::Cons(RollBucketV7::Mk(h, ro),
            finalize_buckets_v7(brest, irest, bits_h, h, log_blowup, zeta, z0)))) } ,
      }
    }

  fn prep_count(prep_opt: ProofDeserializeV7::PreprocessedOptV7) -> Field {
      match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {  0 } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(_r) => {  1 } ,
      }
    }

  fn open_batch_2pt(buckets: Lists::List<BucketV7>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<U64>>,
        dots: Lists::List<OodDot2>, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(dots));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(dt, dt_rest) = dots;
          let OodDot2::Mk(d0, d1, len) = dt;
          let b = bucket_update_2pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, d0, d1, len, col_ws);
          open_batch_2pt(b, log_blowup, ld_rest, br_rest, dt_rest, col_ws) } ,
      }
    }

  fn open_batch_3pt(buckets: Lists::List<BucketV7>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<U64>>,
        dots: Lists::List<OodDot3>, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(dots));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(dt, dt_rest) = dots;
          let OodDot3::Mk(d0, d1, d2, len) = dt;
          let b = bucket_update_3pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, d0, d1, d2, len, col_ws);
          open_batch_3pt(b, log_blowup, ld_rest, br_rest, dt_rest, col_ws) } ,
      }
    }

  fn append_pin_rows(round: OpenedRound5, pins: Lists::List<Lists::List<Ext5>>) -> OpenedRound5 {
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

  fn open_quotient(buckets: Lists::List<BucketV7>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, base_rows: Lists::List<Lists::List<U64>>,
        q_dots: Lists::List<OodDot1>, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(q_dots));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(p_x, br_rest) = base_rows;
          let &Lists::Node::Cons(dt, dt_rest) = q_dots;
          let OodDot1::Mk(d0, len) = dt;
          let b = bucket_update_1pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, d0, len, col_ws);
          open_quotient(b, log_blowup, ld_rest, br_rest, dt_rest, col_ws) } ,
      }
    }

  fn open_prep_3pt(buckets: Lists::List<BucketV7>, log_blowup: Field,
        log_degrees: Lists::List<UInt8::U8>, prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        base_rows: Lists::List<Lists::List<U64>>, prep_dots: Lists::List<OodDot3>,
        col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(base_rows));
          let Lists::Node::Nil = (*(prep_dots));
          buckets } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          match pi {
            SystemDeserializeV7::OptIdxV7::NoIdx => {
              open_prep_3pt(buckets, log_blowup, ld_rest, pi_rest, base_rows, prep_dots, col_ws) } ,
            SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => {
              let &Lists::Node::Cons(p_x, br_rest) = base_rows;
              let &Lists::Node::Cons(dt, dt_rest) = prep_dots;
              let OodDot3::Mk(d0, d1, d2, len) = dt;
              let b = bucket_update_3pt(buckets, UInt8::to_field(ld) + log_blowup, p_x, d0, d1, d2, len, col_ws);
              open_prep_3pt(b, log_blowup, ld_rest, pi_rest, br_rest, dt_rest, col_ws) } ,
          } } ,
      }
    }

  inline fn open_prep_batch(buckets: Lists::List<BucketV7>, rows_p: Lists::List<Lists::List<U64>>,
        has_prep: Field, prep_dots: Lists::List<OodDot3>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        log_degrees: Lists::List<UInt8::U8>, log_blowup: Field, col_ws: Lists::List<Ext5>) -> Lists::List<BucketV7> {
      match has_prep {
        0 => {  buckets } ,
        _ => {  open_prep_3pt(buckets, log_blowup, log_degrees, prep_indices, rows_p, prep_dots, col_ws) } ,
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
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>) -> Lists::List<Field> {
      match (*(log_degrees)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(ld, ld_rest) => {
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          match pi {
            SystemDeserializeV7::OptIdxV7::NoIdx => {  heights_prep(ld_rest, log_blowup, pi_rest) } ,
            SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => {
              (&(Lists::Node::Cons(UInt8::to_field(ld) + log_blowup, heights_prep(ld_rest, log_blowup, pi_rest)))) } ,
          } } ,
      }
    }

  inline fn recon_evals(bit: Field, folded: Ext5, sib: Ext5) -> (Ext5, Ext5) {
      match bit {
        0 => {  (folded, sib) } ,
        _ => {  (sib, folded) } ,
      }
    }

  -- Flatten an `Ext5` pair `(e0, e1)` into 10 canonical `U64` words (80 bytes).
  inline fn flatten2_ext5(e0: Ext5, e1: Ext5) -> Lists::List<U64> {
      (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e0[0]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e0[1]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e0[2]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e0[3]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e0[4]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e1[0]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e1[1]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e1[2]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e1[3]),
        (&(Lists::Node::Cons(Goldilocks::gl_to_bytes(e1[4]),
          (&(Lists::Node::Nil))))))))))))))))))))))))))))))))
    }

  fn rollin_v7(folded: Ext5, log_folded: Field, beta: Ext5, ro_rest: Lists::List<RollBucketV7>)
        -> (Ext5, Lists::List<RollBucketV7>) {
      match (*(ro_rest)) {
        Lists::Node::Nil => {  (folded, ro_rest) } ,
        Lists::Node::Cons(b, rest) => {
          let RollBucketV7::Mk(h, ro) = b;
          match Fields::is_zero(h - log_folded) {
            1 => {
              let b2 = GoldilocksExt5::eg5_mul(beta, beta);
              (GoldilocksExt5::eg5_add(folded, GoldilocksExt5::eg5_mul(b2, ro)), rest) } ,
            _ => {  (folded, ro_rest) } ,
          } } ,
      }
    }

  fn verify_query_v7(folded: Ext5, betas: Lists::List<Ext5>,
        openings: Lists::List<Lists::List<Ext5>>, domidx: Lists::List<Field>, log_cur: Field,
        ro_rest: Lists::List<RollBucketV7>, log_final: Field) -> (Ext5, Lists::List<Lists::List<U64>>) {
      match (*(openings)) {
        Lists::Node::Nil => {
          assert_eq!(Fields::is_zero(log_cur - log_final), 1);
          let Lists::Node::Nil = (*(ro_rest));
          (folded, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(sibs, op_rest) => {
          let &Lists::Node::Cons(beta, beta_rest) = betas;
          let &Lists::Node::Cons(sib, sib_nil) = sibs;
          let Lists::Node::Nil = (*(sib_nil));
          let &Lists::Node::Cons(ibit, idrest) = domidx;
          let log_folded = log_cur - 1;
          let (e0, e1) = recon_evals(ibit, folded, sib);
          let folded1 = fri_fold2_v7(idrest, log_folded, beta, e0, e1);
          let (folded2, ro_rest2) = rollin_v7(folded1, log_folded, beta, ro_rest);
          let (result, rows) = verify_query_v7(folded2, beta_rest, op_rest, idrest, log_folded, ro_rest2, log_final);
          (result, (&(Lists::Node::Cons(flatten2_ext5(e0, e1), rows)))) } ,
      }
    }

  fn verify_one_query_v7(idxbits: Lists::List<Field>, rows_s1: Lists::List<Lists::List<U64>>,
        rows_s2: Lists::List<Lists::List<U64>>, rows_q: Lists::List<Lists::List<U64>>,
        rows_p: Lists::List<Lists::List<U64>>, q_sibs: Lists::List<Lists::List<Ext5>>,
        init_buckets: Lists::List<BucketV7>, height_infos: Lists::List<HeightInfoV7>,
        col_ws: Lists::List<Ext5>, s1_dots: Lists::List<OodDot3>, s2_dots: Lists::List<OodDot2>,
        q_dots: Lists::List<OodDot1>, has_prep: Field, p_dots: Lists::List<OodDot3>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>, log_degrees: Lists::List<UInt8::U8>,
        zeta: Ext5, log_blowup: Field, log_gmax: Field,
        betas: Lists::List<Ext5>, final_eval: Ext5, z0: Ext5) -> Lists::List<Lists::List<U64>> {
      let buckets = open_batch_3pt(init_buckets, log_blowup, log_degrees, rows_s1, s1_dots, col_ws);
      let buckets = open_batch_2pt(buckets, log_blowup, log_degrees, rows_s2, s2_dots, col_ws);
      let buckets = open_quotient(buckets, log_blowup, log_degrees, rows_q, q_dots, col_ws);
      let buckets = open_prep_batch(buckets, rows_p, has_prep, p_dots, prep_indices, log_degrees, log_blowup, col_ws);
      let roll_buckets = finalize_buckets_v7(buckets, height_infos, idxbits, log_gmax, log_blowup, zeta, z0);

      let &Lists::Node::Cons(b0, ro_rest) = roll_buckets;
      let RollBucketV7::Mk(h0, folded_start) = b0;
      assert_eq!(Fields::is_zero(h0 - log_gmax), 1);
      let (folded, fri_rows) = verify_query_v7(folded_start, betas, q_sibs, idxbits, log_gmax, ro_rest, log_blowup);

      assert_eq!(GoldilocksExt5::eg5_eq(final_eval, folded), 1);
      fri_rows
    }

  fn extract_step_sibs(steps: Lists::List<ProofDeserializeV7::CommitPhaseMultiStepV7>)
        -> Lists::List<Lists::List<Lists::List<Ext5>>> {
      match (*(steps)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(s, rest) => {
          let ProofDeserializeV7::CommitPhaseMultiStepV7::Mk(_la, sibs, _proof) = s;
          (&(Lists::Node::Cons(sibs, extract_step_sibs(rest)))) } ,
      }
    }

  fn peel_step_sibs(step_sibs: Lists::List<Lists::List<Lists::List<Ext5>>>)
        -> (Lists::List<Lists::List<Ext5>>, Lists::List<Lists::List<Lists::List<Ext5>>>) {
      match (*(step_sibs)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(sibs, rest) => {
          let &Lists::Node::Cons(q_sib, sibs_rest) = sibs;
          let (q_list, rem_list) = peel_step_sibs(rest);
          ((&(Lists::Node::Cons(q_sib, q_list))), (&(Lists::Node::Cons(sibs_rest, rem_list)))) } ,
      }
    }

  fn query_loop_v7(indices: Lists::List<Lists::List<Field>>,
        s1rows: Lists::List<Lists::List<Lists::List<U64>>>,
        s2rows: Lists::List<Lists::List<Lists::List<U64>>>,
        qrows: Lists::List<Lists::List<Lists::List<U64>>>,
        prows: Lists::List<Lists::List<Lists::List<U64>>>,
        step_sibs: Lists::List<Lists::List<Lists::List<Ext5>>>,
        init_buckets: Lists::List<BucketV7>, height_infos: Lists::List<HeightInfoV7>,
        col_ws: Lists::List<Ext5>, s1_dots: Lists::List<OodDot3>, s2_dots: Lists::List<OodDot2>,
        q_dots: Lists::List<OodDot1>, has_prep: Field, p_dots: Lists::List<OodDot3>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>, log_degrees: Lists::List<UInt8::U8>,
        zeta: Ext5, log_blowup: Field, log_gmax: Field,
        betas: Lists::List<Ext5>, final_eval: Ext5, z0: Ext5)
        -> Lists::List<Lists::List<Lists::List<U64>>> {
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
          let (rows_p, prest) = match has_prep {
            0 => {  ((&(Lists::Node::Nil)), prows) } ,
            _ => {
              let &Lists::Node::Cons(rp, rpr) = prows;
              (rp, rpr) } ,
          };
          let (q_sibs, next_step_sibs) = peel_step_sibs(step_sibs);
          let qrows_out = verify_one_query_v7(idxbits, rows_s1, rows_s2, rows_q, rows_p, q_sibs,
            init_buckets, height_infos, col_ws, s1_dots, s2_dots, q_dots, has_prep, p_dots,
            prep_indices, log_degrees, zeta, log_blowup, log_gmax, betas, final_eval, z0);
          (&(Lists::Node::Cons(qrows_out, query_loop_v7(irest, s1rest, s2rest, qrest, prest, next_step_sibs,
            init_buckets, height_infos, col_ws, s1_dots, s2_dots, q_dots, has_prep, p_dots,
            prep_indices, log_degrees, zeta, log_blowup, log_gmax, betas, final_eval, z0)))) } ,
      }
    }

  fn sample_query_indices_v7(ch: ChallengerV7::V7Ch, n: Field, log_gmax: Field) -> Lists::List<Lists::List<Field>> {
      match n {
        0 => {  (&(Lists::Node::Nil)) } ,
        _ => {
          let (bits, ch1) = ChallengerV7::ch_sample_bits(ch, log_gmax);
          (&(Lists::Node::Cons(bits, sample_query_indices_v7(ch1, n - 1, log_gmax)))) } ,
      }
    }

  fn drop_index_bits(indices: Lists::List<Lists::List<Field>>, n: Field) -> Lists::List<Lists::List<Field>> {
      match (*(indices)) {
        Lists::Node::Nil => {  indices } ,
        Lists::Node::Cons(bits, rest) => {
          (&(Lists::Node::Cons(Lists::drop(bits, n), drop_index_bits(rest, n)))) } ,
      }
    }

  fn peel_round_rows(all_rows: Lists::List<Lists::List<Lists::List<U64>>>)
        -> (Lists::List<Lists::List<Lists::List<U64>>>, Lists::List<Lists::List<Lists::List<U64>>>) {
      match (*(all_rows)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(qrows, rest) => {
          let &Lists::Node::Cons(r_row, qrest) = qrows;
          let (round_rows, rem_rows) = peel_round_rows(rest);
          ((&(Lists::Node::Cons((&(Lists::Node::Cons(r_row, (&(Lists::Node::Nil))))), round_rows))),
           (&(Lists::Node::Cons(qrest, rem_rows)))) } ,
      }
    }

  fn verify_commit_multi_v7(steps: Lists::List<ProofDeserializeV7::CommitPhaseMultiStepV7>,
        comms: Lists::List<MerkleCap64>, all_rows: Lists::List<Lists::List<Lists::List<U64>>>,
        indices: Lists::List<Lists::List<Field>>, log_cur: Field) -> Field {
      match (*(steps)) {
        Lists::Node::Nil => {  Fields::is_zero(Lists::length(comms)) } ,
        Lists::Node::Cons(s, srest) => {
          let &Lists::Node::Cons(c, crest) = comms;
          let ProofDeserializeV7::CommitPhaseMultiStepV7::Mk(la, sibs, proof) = s;
          assert_eq!(UInt8::to_field(la), 1);
          assert_eq!(Lists::length(sibs), Lists::length(indices));
          let next_indices = drop_index_bits(indices, 1);
          let lh = log_cur - 1;
          let (round_rows, rem_rows) = peel_round_rows(all_rows);
          assert_eq!(MmcsMultiV7::mmcs_verify_multi_v7(c, round_rows,
            (&(Lists::Node::Cons(lh, (&(Lists::Node::Nil))))), next_indices, proof, lh), 1);
          verify_commit_multi_v7(srest, crest, rem_rows, next_indices, lh) } ,
      }
    }

  inline fn pcs_fri_verify_v7(
        post_zeta_ch: ChallengerV7::V7Ch,
        stage1: OpenedRound5, stage2: OpenedRound5, q_opened: OpenedRound5,
        prep_opt: ProofDeserializeV7::PreprocessedOptV7,
        opening: ProofDeserializeV7::FriProofV7,
        s1c: MerkleCap64, s2c: MerkleCap64, qc: MerkleCap64, prep_commit: MerkleCap64,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        log_degrees: Lists::List<UInt8::U8>,
        zeta: Ext5, num_circuits: Field, log_blowup: Field, num_queries: Field,
        commit_pow_bits: Field, query_pow_bits: Field, z0: Ext5,
        main_pins: Lists::List<Lists::List<Ext5>>,
        fixed_pins: Lists::List<Lists::List<Ext5>>) -> Field {
      let ProofDeserializeV7::FriProofV7::Mk(commit_phase_commits, pw, input_openings,
        commit_phase_openings, final_poly, qpw) = opening;
      let prep_opt = match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {
          let Lists::Node::Nil = (*(fixed_pins));
          prep_opt } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(round) => {
          ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(append_pin_rows(round, fixed_pins)) } ,
      };
      let stage1 = append_pin_rows(stage1, main_pins);
      let num_rounds = Lists::length(commit_phase_commits);

      assert_eq!(Fields::is_zero(Lists::length(pw) - num_rounds), 1);
      assert_eq!(Lists::length(input_openings), 3 + prep_count(prep_opt));
      assert_eq!(Fields::is_zero(Lists::length(commit_phase_openings) - num_rounds), 1);
      let &Lists::Node::Cons(final_eval, fp_nil) = final_poly;
      let Lists::Node::Nil = (*(fp_nil));

      let obs = round_onto(stage1, round_onto(stage2, round_onto(q_opened,
        prep_onto(prep_opt, (&(Lists::Node::Nil))))));
      let ch = ChallengerV7::ch_observe_stream(post_zeta_ch, obs);

      let distinct_hs = collect_heights_desc(log_degrees, log_blowup, (&(Lists::Node::Nil)));
      let max_w = round_max_width(stage1, 0);
      let max_w = round_max_width(stage2, max_w);
      let max_w = round_max_width(q_opened, max_w);
      let max_w = match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => { max_w } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(pr) => { round_max_width(pr, max_w) } ,
      };
      let max_open = max_openings_across_heights(distinct_hs, log_blowup, log_degrees, prep_opt, prep_indices, 0);
      let k_col = tensor_num_challenges(max_w);
      let k_open = tensor_num_challenges(max_open);
      let log_gmax = num_rounds + log_blowup;
      assert_eq!(UInt32::less_than_fields(k_col + k_open, 33), 1,
        "pcs v7: tensor challenge count exceeds 32");
      assert_eq!(UInt32::less_than_fields(log_gmax, 33), 1);
      -- Enforce QROM-Q1 linear tensor PCS cap: `(k_col + k_open) * 2^log_gmax <= 2^33` (lb=3) / `2^32` (lb=4).
      let lin_cap = match log_blowup {
        3 => { 8589934592 } ,
        _ => { 4294967296 } ,
      };
      let (lin_cost, ok_lin) = BatchVerifierV7::checked_mul(
        Goldilocks::gl_to_bytes(k_col + k_open),
        Goldilocks::gl_to_bytes(BatchVerifierV7::pow2(log_gmax)));
      assert_eq!(ok_lin * BatchVerifierV7::bytes8_le(lin_cost, Goldilocks::gl_to_bytes(lin_cap)), 1,
        "pcs v7: shard exceeds linear QROM-Q1 tensor PCS cap");

      let (col_chals, ch) = sample_ext5_n(ch, k_col);
      let (open_chals, ch) = sample_ext5_n(ch, k_open);
      let col_weights = tensor_weights(col_chals, max_w);
      let open_weights = tensor_weights(open_chals, max_open);

      let (betas, ch) = pcs_betas_v7(ch, commit_phase_commits, pw, commit_pow_bits);
      let ch = ChallengerV7::ch_observe_stream(ch,
        ext5_row_onto(final_poly, obs_log_arities_onto(commit_phase_commits, (&(Lists::Node::Nil)))));
      let ch = ChallengerV7::ch_check_witness(ch, qpw, query_pow_bits);

      assert_eq!(heights_fit(log_degrees, log_blowup, log_gmax, num_circuits), 1);
      let indices = sample_query_indices_v7(ch, num_queries, log_gmax);
      let &Lists::Node::Cons(bo_s1, io1) = input_openings;
      let &Lists::Node::Cons(bo_s2, io2) = io1;
      let &Lists::Node::Cons(bo_q, io3) = io2;
      let ProofDeserializeV7::BatchMultiOpeningV7::Mk(s1rows, s1proof) = bo_s1;
      let ProofDeserializeV7::BatchMultiOpeningV7::Mk(s2rows, s2proof) = bo_s2;
      let ProofDeserializeV7::BatchMultiOpeningV7::Mk(qrows, qproof) = bo_q;
      let hall = heights_all(log_degrees, log_blowup);
      assert_eq!(MmcsMultiV7::mmcs_verify_multi_v7(s1c, s1rows, hall, indices, s1proof, log_gmax), 1);
      assert_eq!(MmcsMultiV7::mmcs_verify_multi_v7(s2c, s2rows, hall, indices, s2proof, log_gmax), 1);
      assert_eq!(MmcsMultiV7::mmcs_verify_multi_v7(qc, qrows, hall, indices, qproof, log_gmax), 1);
      let prows = match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {
          let Lists::Node::Nil = (*(io3));
          (&(Lists::Node::Nil)) } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(_round) => {
          let &Lists::Node::Cons(bo_p, io4) = io3;
          let Lists::Node::Nil = (*(io4));
          let ProofDeserializeV7::BatchMultiOpeningV7::Mk(pr, pproof) = bo_p;
          let ph = heights_prep(log_degrees, log_blowup, prep_indices);
          let lp = heights_max(ph);
          let pindices = drop_index_bits(indices, log_gmax - lp);
          assert_eq!(MmcsMultiV7::mmcs_verify_multi_v7(prep_commit, pr, ph, pindices, pproof, lp), 1);
          pr } ,
      };
      let init_buckets = build_init_buckets(distinct_hs, open_weights);
      let height_infos = build_height_infos(distinct_hs, log_blowup, zeta);
      let step_sibs = extract_step_sibs(commit_phase_openings);
      let s1_dots = precompute_dots_3pt(stage1, col_weights);
      let s2_dots = precompute_dots_2pt(stage2, col_weights);
      let q_dots = precompute_dots_1pt(q_opened, col_weights);
      let (has_prep, p_dots) = match prep_opt {
        ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => { (0, (&(Lists::Node::Nil))) } ,
        ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(pr) => { (1, precompute_dots_3pt(pr, col_weights)) } ,
      };
      let fri_rows = query_loop_v7(indices, s1rows, s2rows, qrows, prows, step_sibs,
        init_buckets, height_infos, col_weights, s1_dots, s2_dots, q_dots, has_prep, p_dots,
        prep_indices, log_degrees, zeta, log_blowup, log_gmax, betas, final_eval, z0);
      verify_commit_multi_v7(commit_phase_openings, commit_phase_commits, fri_rows, indices, log_gmax)
    }
}
⟧

end MultiStark.V7

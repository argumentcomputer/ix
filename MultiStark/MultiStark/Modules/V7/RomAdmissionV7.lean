import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` ROM & Batch Bounds Admission (`RomAdmissionV7`)

Pure-Field ROM / `MEMSEG` closure admission and weighted `MAX_BATCH_ROWS = 2^39`
bounds for Protocol `v7` (`SystemDeserializeV7::SysV7`, `ProofDeserializeV7::ShardHeaderV7`,
`ProofDeserializeV7::BatchMessageV7`). Enables `MultiStark::ix_aggr_v7` to recursively
verify both leaf programs and its own segmented `<ROM:w>` circuits across multi-shard batches. -/

namespace MultiStark.V7

set_option maxRecDepth 16384 in
def romAdmissionV7 : Aiur.Modules.Program Nat := aiur⟦
module RomAdmissionV7 {
  enum AffTerm { Mk(Field, Field) }
  enum OptAff { None, Some(Field, Lists::List<AffTerm>) }
  enum AffNode { Mk(Field, Lists::List<AffTerm>) }
  enum FieldPair { Mk(Field, Field) }
  enum TagEq { Mk(Field, Field, Field) }
  enum ExclEdge { Mk(Field, Lists::List<Field>) }
  enum ZwoAff { Mk(Field, Field, Lists::List<AffTerm>) }
  enum TripleZero { Mk(AffNode, AffNode, AffNode) }
  enum ColList { Mk(Lists::List<Field>) }
  enum ColListPair { Mk(Lists::List<Field>, Lists::List<Field>) }
  enum BoolFacts {
    Mk(Lists::List<Field>, Lists::List<Field>, Lists::List<FieldPair>,
       Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<AffNode>)
  }
  enum Clique { Mk(Lists::List<Field>, Field) }
  enum Bucket { Mk(Field, Lists::List<Field>) }

  fn pow2(l: Field) -> Field {
      match l {
        0 => {  1 } ,
        _ => {  2 * pow2(l - 1) } ,
      }
    }

  fn field_max(a: Field, b: Field) -> Field {
      a + UInt32::less_than_fields(a, b) * (b - a)
    }

  fn log_degree_ok(ld: UInt8::U8) -> Field {
      UInt8::less_than(ld, UInt8::BYTE_33)
    }

  fn at_most_row_bound(n: Field) -> Field {
      let b = Goldilocks::gl_to_bytes(n);
      let high = UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]);
      Fields::is_zero(high) * (UInt8::less_than(b[4], UInt8::BYTE_128) + Fields::is_zero(n - 549755813888))
    }

  -- Lanes packed per row under `C6` vectorized ROM (`rom_lanes(w)`).
  fn rom_lanes_of(w: Field) -> Field {
      match w {
        0 => {  8 } , 1 => {  8 } , 2 => {  8 } , 3 => {  8 } , 4 => {  8 } ,
        5 => {  4 } , 6 => {  4 } , 7 => {  4 } , 8 => {  4 } ,
        9 => {  4 } , 10 => {  4 } , 11 => {  4 } , 12 => {  4 } ,
        _ => {  1 } ,
      }
    }

  -- Canonical range checks safe on any Goldilocks field element `0 <= x < p`.
  inline fn field_le_u24(x: Field) -> Field {
      let b = Goldilocks::gl_to_bytes(x);
      let hi_zero = Fields::is_zero(
        UInt8::to_field(b[4]) + UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]));
      let b3 = UInt8::to_field(b[3]);
      let lo_zero = Fields::is_zero(
        UInt8::to_field(b[0]) + UInt8::to_field(b[1]) + UInt8::to_field(b[2]));
      hi_zero * (Fields::is_zero(b3) + Fields::is_zero(b3 - 1) * lo_zero)
    }

  inline fn field_lt_16(x: Field) -> Field {
      let b = Goldilocks::gl_to_bytes(x);
      let hi_zero = Fields::is_zero(
        UInt8::to_field(b[1]) + UInt8::to_field(b[2]) + UInt8::to_field(b[3]) +
        UInt8::to_field(b[4]) + UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]));
      hi_zero * UInt8::less_than(b[0], UInt8::BYTE_16)
    }

  inline fn field_le_64(x: Field) -> Field {
      let b = Goldilocks::gl_to_bytes(x);
      let hi_zero = Fields::is_zero(
        UInt8::to_field(b[1]) + UInt8::to_field(b[2]) + UInt8::to_field(b[3]) +
        UInt8::to_field(b[4]) + UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]));
      hi_zero * UInt8::less_than(b[0], UInt8::BYTE_65)
    }

  inline fn field_le_128(x: Field) -> Field {
      let b = Goldilocks::gl_to_bytes(x);
      let hi_zero = Fields::is_zero(
        UInt8::to_field(b[1]) + UInt8::to_field(b[2]) + UInt8::to_field(b[3]) +
        UInt8::to_field(b[4]) + UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]));
      hi_zero * UInt8::less_than(b[0], UInt8::BYTE_129)
    }

  inline fn field_is_neg_le_64(x: Field) -> (Field, Field) {
      let d = 0 - x;
      let ok = (1 - Fields::is_zero(d)) * field_le_64(d);
      (ok, ok * d)
    }

  -- Exact `if send_sum <= 2^24 then 0 else ceil(send_sum / 2^24)` for `send_sum < 2^40`.
  inline fn overflow_weight_of(send_sum: Field) -> Field {
      match field_le_u24(send_sum) {
        1 => {  0 } ,
        _ => {
          let b = Goldilocks::gl_to_bytes(send_sum);
          let q = UInt8::to_field(b[3]) + 256 * UInt8::to_field(b[4])
                + 65536 * UInt8::to_field(b[5]) + 16777216 * UInt8::to_field(b[6]);
          let rem_nz = 1 - Fields::is_zero(
            UInt8::to_field(b[0]) + UInt8::to_field(b[1]) + UInt8::to_field(b[2]));
          q + rem_nz } ,
      }
    }

  fn field_in_list(xs: Lists::List<Field>, target: Field) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(x, rest) => {
          match Fields::is_zero(x - target) {
            1 => {  1 } ,
            _ => {  field_in_list(rest, target) } ,
          } } ,
      }
    }

  fn pair_in_list(ps: Lists::List<FieldPair>, a: Field, b: Field) -> Field {
      match (*(ps)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(x, y) = p;
          match Fields::is_zero(x - a) * Fields::is_zero(y - b) {
            1 => {  1 } ,
            _ => {  pair_in_list(rest, a, b) } ,
          } } ,
      }
    }

  inline fn add_field_uniq(xs: Lists::List<Field>, x: Field) -> Lists::List<Field> {
      match field_in_list(xs, x) {
        1 => {  xs } ,
        _ => {  (&(Lists::Node::Cons(x, xs))) } ,
      }
    }

  inline fn add_pair_uniq(ps: Lists::List<FieldPair>, a: Field, b: Field) -> Lists::List<FieldPair> {
      match pair_in_list(ps, a, b) {
        1 => {  ps } ,
        _ => {  (&(Lists::Node::Cons(FieldPair::Mk(a, b), ps))) } ,
      }
    }

  -- Sparse affine normal form over `Main` current columns (`AdmissionSpec.Affine`).
  fn aff_terms_scale(ts: Lists::List<AffTerm>, s: Field) -> Lists::List<AffTerm> {
      match Fields::is_zero(s) {
        1 => {  (&(Lists::Node::Nil)) } ,
        _ => {
          match (*(ts)) {
            Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
            Lists::Node::Cons(t, rest) => {
              let AffTerm::Mk(col, coeff) = t;
              (&(Lists::Node::Cons(AffTerm::Mk(col, coeff * s), aff_terms_scale(rest, s)))) } ,
          } } ,
      }
    }

  fn aff_terms_add(a: Lists::List<AffTerm>, b: Lists::List<AffTerm>, rem: Field) -> (Field, Lists::List<AffTerm>) {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  (1, (&(Lists::Node::Nil))) } ,
            Lists::Node::Cons(tb, br) => {
              match rem {
                0 => {  (0, (&(Lists::Node::Nil))) } ,
                _ => {
                  let (ok, tail) = aff_terms_add(a, br, rem - 1);
                  (ok, (&(Lists::Node::Cons(tb, tail)))) } ,
              } } ,
          } } ,
        Lists::Node::Cons(ta, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {
              match rem {
                0 => {  (0, (&(Lists::Node::Nil))) } ,
                _ => {
                  let (ok, tail) = aff_terms_add(ar, b, rem - 1);
                  (ok, (&(Lists::Node::Cons(ta, tail)))) } ,
              } } ,
            Lists::Node::Cons(tb, br) => {
              match rem {
                0 => {  (0, (&(Lists::Node::Nil))) } ,
                _ => {
                  let AffTerm::Mk(ka, va) = ta;
                  let AffTerm::Mk(kb, vb) = tb;
                  match Fields::is_zero(ka - kb) {
                    1 => {
                      let sv = va + vb;
                      match Fields::is_zero(sv) {
                        1 => {  aff_terms_add(ar, br, rem) } ,
                        _ => {
                          let (ok, tail) = aff_terms_add(ar, br, rem - 1);
                          (ok, (&(Lists::Node::Cons(AffTerm::Mk(ka, sv), tail)))) } ,
                      } } ,
                    _ => {
                      match UInt32::less_than_fields(ka, kb) {
                        1 => {
                          let (ok, tail) = aff_terms_add(ar, b, rem - 1);
                          (ok, (&(Lists::Node::Cons(ta, tail)))) } ,
                        _ => {
                          let (ok, tail) = aff_terms_add(a, br, rem - 1);
                          (ok, (&(Lists::Node::Cons(tb, tail)))) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn aff_terms_eq(a: Lists::List<AffTerm>, b: Lists::List<AffTerm>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(ta, ar) => {
          match (*(b)) {
            Lists::Node::Nil => {  0 } ,
            Lists::Node::Cons(tb, br) => {
              let AffTerm::Mk(ka, va) = ta;
              let AffTerm::Mk(kb, vb) = tb;
              match Fields::is_zero(ka - kb) * Fields::is_zero(va - vb) {
                1 => {  aff_terms_eq(ar, br) } ,
                _ => {  0 } ,
              } } ,
          } } ,
      }
    }

  inline fn aff_eq_up_to_sign(ca: Field, ta: Lists::List<AffTerm>, cb: Field, tb: Lists::List<AffTerm>) -> Field {
      let direct = Fields::is_zero(ca - cb) * aff_terms_eq(ta, tb);
      match direct {
        1 => {  1 } ,
        _ => {  Fields::is_zero(ca + cb) * aff_terms_eq(ta, aff_terms_scale(tb, 0 - 1)) } ,
      }
    }

  -- O(log n) jump-accelerated reverse lookup into `Lists::List<OptAff>`.
  fn aff_drop_power(xs: Lists::List<OptAff>, log: Field) -> Lists::List<OptAff> {
      match log {
        0 => {
          let Lists::Node::Cons(_x, rest) = (*(xs));
          rest } ,
        _ => {
          let smaller = log - 1;
          let half = aff_drop_power(xs, smaller);
          aff_drop_power(half, smaller) } ,
      }
    }

  fn aff_lookup_small(xs: Lists::List<OptAff>, dist: Field) -> OptAff {
      let Lists::Node::Cons(x, rest) = (*(xs));
      match dist {
        0 => {  x } ,
        _ => {  aff_lookup_small(rest, dist - 1) } ,
      }
    }

  fn aff_lookup_jumps(xs: Lists::List<OptAff>, distance: Field, rounds: Field) -> OptAff {
      match UInt32::less_than_fields(distance, 16) {
        1 => {  aff_lookup_small(xs, distance) } ,
        _ => {
          match rounds {
            0 => {  aff_lookup_small(xs, distance) } ,
            _ => {
              let log = rounds + 3;
              let step = pow2(log);
              match UInt32::less_than_fields(distance, step) {
                1 => {  aff_lookup_jumps(xs, distance, rounds - 1) } ,
                _ => {  aff_lookup_jumps(aff_drop_power(xs, log), distance - step, rounds - 1) } ,
              } } ,
          } } ,
      }
    }

  inline fn prior_aff(xs: Lists::List<OptAff>, n: Field, child: Field) -> OptAff {
      aff_lookup_jumps(xs, n - 1 - child, 12)
    }

  inline fn aff_as_const(oa: OptAff) -> (Field, Field) {
      match oa {
        OptAff::Some(c, ts) => {
          match (*(ts)) {
            Lists::Node::Nil => {  (1, c) } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }

  -- Bottom-up O(n log n) affine normal-form table for `Main` current columns.
  fn build_affs(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, acc: Lists::List<OptAff>, idx: Field) -> Lists::List<OptAff> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let cur = match nd {
            SystemDeserializeV7::SysNodeV7::Const(c) => {  OptAff::Some(c, (&(Lists::Node::Nil))) } ,
            SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
              match Fields::is_zero(src - 1) * Fields::is_zero(off) {
                1 => {  OptAff::Some(0, (&(Lists::Node::Cons(AffTerm::Mk(col, 1), (&(Lists::Node::Nil)))))) } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Neg(a) => {
              match prior_aff(acc, idx, a) {
                OptAff::Some(ca, ta) => {  OptAff::Some(0 - ca, aff_terms_scale(ta, 0 - 1)) } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Add(a, b) => {
              match prior_aff(acc, idx, a) {
                OptAff::Some(ca, ta) => {
                  match prior_aff(acc, idx, b) {
                    OptAff::Some(cb, tb) => {
                      let (ok, ts) = aff_terms_add(ta, tb, 128);
                      match ok {
                        1 => {  OptAff::Some(ca + cb, ts) } ,
                        _ => {  OptAff::None } ,
                      } } ,
                    _ => {  OptAff::None } ,
                  } } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
              match prior_aff(acc, idx, a) {
                OptAff::Some(ca, ta) => {
                  match prior_aff(acc, idx, b) {
                    OptAff::Some(cb, tb) => {
                      let (ok, ts) = aff_terms_add(ta, aff_terms_scale(tb, 0 - 1), 128);
                      match ok {
                        1 => {  OptAff::Some(ca - cb, ts) } ,
                        _ => {  OptAff::None } ,
                      } } ,
                    _ => {  OptAff::None } ,
                  } } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              let oa = prior_aff(acc, idx, a);
              let ob = prior_aff(acc, idx, b);
              let (is_ca, ca) = aff_as_const(oa);
              match is_ca {
                1 => {
                  match ob {
                    OptAff::Some(cb, tb) => {  OptAff::Some(ca * cb, aff_terms_scale(tb, ca)) } ,
                    _ => {  OptAff::None } ,
                  } } ,
                _ => {
                  let (is_cb, cb) = aff_as_const(ob);
                  match is_cb {
                    1 => {
                      match oa {
                        OptAff::Some(ca2, ta) => {  OptAff::Some(ca2 * cb, aff_terms_scale(ta, cb)) } ,
                        _ => {  OptAff::None } ,
                      } } ,
                    _ => {  OptAff::None } ,
                  } } ,
              } } ,
            _ => {  OptAff::None } ,
          };
          build_affs(rest, (&(Lists::Node::Cons(cur, acc))), idx + 1) } ,
      }
    }

  inline fn node_is_const_eq(affs_rev: Lists::List<OptAff>, nc: Field, id: Field, target: Field) -> Field {
      let (is_c, c) = aff_as_const(prior_aff(affs_rev, nc, id));
      is_c * Fields::is_zero(c - target)
    }

  inline fn aff_is_main_plus_const(oa: OptAff, col: Field, k: Field) -> Field {
      match oa {
        OptAff::Some(c, ts) => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(k0, v0) = t0;
                  Fields::is_zero(c - k) * Fields::is_zero(k0 - col) * Fields::is_zero(v0 - 1) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  inline fn aff_is_neg_main(oa: OptAff, col: Field) -> Field {
      match oa {
        OptAff::Some(c, ts) => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(k0, v0) = t0;
                  Fields::is_zero(c) * Fields::is_zero(k0 - col) * Fields::is_zero(v0 + 1) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  -- Check `ts` equals exact ascending terms `[(0, 1), (2, 1), (2 + stride, 1), ..., (2 + (lanes-1)*stride, 1)]`.
  fn aff_terms_match_actives(ts: Lists::List<AffTerm>, stride: Field, l: Field, lanes: Field) -> Field {
      match Fields::is_zero(l - lanes) {
        1 => {
          match (*(ts)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        _ => {
          match (*(ts)) {
            Lists::Node::Cons(t0, rest) => {
              let AffTerm::Mk(col, coeff) = t0;
              let exp_col = 2 + l * stride;
              match Fields::is_zero(col - exp_col) * Fields::is_zero(coeff - 1) {
                1 => {  aff_terms_match_actives(rest, stride, l + 1, lanes) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }

  inline fn aff_is_base_plus_actives(oa: OptAff, stride: Field, lanes: Field) -> Field {
      match oa {
        OptAff::Some(c, ts) => {
          match Fields::is_zero(c) {
            1 => {
              match (*(ts)) {
                Lists::Node::Cons(t0, rest) => {
                  let AffTerm::Mk(col, coeff) = t0;
                  match Fields::is_zero(col) * Fields::is_zero(coeff - 1) {
                    1 => {  aff_terms_match_actives(rest, stride, 0, lanes) } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  fn find_memseg_cand_w(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserializeV7::SysLookupV7>) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (0, 0) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(_mid, args) = lk;
          let hit = match (*(args)) {
            Lists::Node::Cons(a0, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(a1, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(_a2, r3) => {
                      match (*(r3)) {
                        Lists::Node::Nil => {
                          let (ok0, c0) = aff_as_const(prior_aff(affs_rev, nc, a0));
                          let (ok1, w) = aff_as_const(prior_aff(affs_rev, nc, a1));
                          let ok = ok0 * ok1 * Fields::is_zero(c0 - 16);
                          (ok, ok * w) } ,
                        _ => {  (0, 0) } ,
                      } } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          };
          let (found, w) = hit;
          match found {
            1 => {  (1, w) } ,
            _ => {  find_memseg_cand_w(affs_rev, nc, rest) } ,
          } } ,
      }
    }

  fn rom_payload_match(affs_rev: Lists::List<OptAff>, nc: Field, args: Lists::List<Field>, col: Field, rem: Field) -> Field {
      match rem {
        0 => {
          match (*(args)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        _ => {
          match (*(args)) {
            Lists::Node::Cons(a, rest) => {
              match aff_is_main_plus_const(prior_aff(affs_rev, nc, a), col, 0) {
                1 => {  rom_payload_match(affs_rev, nc, rest, col + 1, rem - 1) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn has_lookup_rom_pull(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        count_col: Field, w: Field, base_col: Field, addr_off: Field, payload_col: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let hit = match aff_is_neg_main(prior_aff(affs_rev, nc, mid), count_col) {
            1 => {
              match (*(args)) {
                Lists::Node::Cons(a0, r1) => {
                  match (*(r1)) {
                    Lists::Node::Cons(a1, r2) => {
                      match (*(r2)) {
                        Lists::Node::Cons(a2, r3) => {
                          let ok = node_is_const_eq(affs_rev, nc, a0, 2)
                                 * node_is_const_eq(affs_rev, nc, a1, w)
                                 * aff_is_main_plus_const(prior_aff(affs_rev, nc, a2), base_col, addr_off);
                          match ok {
                            1 => {  rom_payload_match(affs_rev, nc, r3, payload_col, w) } ,
                            _ => {  0 } ,
                          } } ,
                        _ => {  0 } ,
                      } } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_lookup_rom_pull(affs_rev, nc, rest, count_col, w, base_col, addr_off, payload_col) } ,
          } } ,
      }
    }

  -- `is_pull == 0`: push `+active`, `[16, w, addr_col]`.
  -- `is_pull == 1`: pull `-active`, `[16, w, addr_col + 1]` (if `lanes == 1`) or `[16, w, base + sum active_l]`.
  fn has_lookup_memseg(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        is_pull: Field, active_col: Field, w: Field, addr_col: Field, stride: Field, lanes: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let m_ok = match is_pull {
            0 => {  aff_is_main_plus_const(prior_aff(affs_rev, nc, mid), active_col, 0) } ,
            _ => {  aff_is_neg_main(prior_aff(affs_rev, nc, mid), active_col) } ,
          };
          let hit = match m_ok {
            1 => {
              match (*(args)) {
                Lists::Node::Cons(a0, r1) => {
                  match (*(r1)) {
                    Lists::Node::Cons(a1, r2) => {
                      match (*(r2)) {
                        Lists::Node::Cons(a2, r3) => {
                          match (*(r3)) {
                            Lists::Node::Nil => {
                              let a2_ok = match is_pull {
                                0 => {  aff_is_main_plus_const(prior_aff(affs_rev, nc, a2), addr_col, 0) } ,
                                _ => {
                                  match lanes {
                                    1 => {  aff_is_main_plus_const(prior_aff(affs_rev, nc, a2), addr_col, 1) } ,
                                    _ => {  aff_is_base_plus_actives(prior_aff(affs_rev, nc, a2), stride, lanes) } ,
                                  } } ,
                              };
                              node_is_const_eq(affs_rev, nc, a0, 16) * node_is_const_eq(affs_rev, nc, a1, w) * a2_ok } ,
                            _ => {  0 } ,
                          } } ,
                        _ => {  0 } ,
                      } } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_lookup_memseg(affs_rev, nc, rest, is_pull, active_col, w, addr_col, stride, lanes) } ,
          } } ,
      }
    }

  fn check_vec_rom_lookups(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        w: Field, stride: Field, l: Field, lanes: Field) -> Field {
      match Fields::is_zero(l - lanes) {
        1 => {  1 } ,
        _ => {
          let c_col = 1 + l * stride;
          let p_col = 1 + l * stride + 2;
          match has_lookup_rom_pull(affs_rev, nc, lks, c_col, w, 0, l, p_col) {
            1 => {  check_vec_rom_lookups(affs_rev, nc, lks, w, stride, l + 1, lanes) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  inline fn aff_is_var_up_to_sign(oa: OptAff, col: Field) -> Field {
      match oa {
        OptAff::Some(c, ts) => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(k0, v0) = t0;
                  Fields::is_zero(c) * Fields::is_zero(k0 - col)
                    * (Fields::is_zero(v0 - 1) + Fields::is_zero(v0 + 1)) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  inline fn aff_is_one_minus_var_up_to_sign(oa: OptAff, col: Field) -> Field {
      match oa {
        OptAff::Some(c, ts) => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(k0, v0) = t0;
                  Fields::is_zero(k0 - col)
                    * (Fields::is_zero(c - 1) * Fields::is_zero(v0 + 1)
                       + Fields::is_zero(c + 1) * Fields::is_zero(v0 - 1)) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  inline fn node_is_main_next_col(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, id: Field, exp_col: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - exp_col) } ,
        _ => {  0 } ,
      }
    }

  -- Match `±((MainNext(addr_col) - MainCur(addr_col)) - step)` for canonical ROM stride checks.
  fn node_is_addr_step(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs_rev: Lists::List<OptAff>, nc: Field, id: Field, addr_col: Field, step: Field) -> Field {
      let id2 = match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
        _ => {  id } ,
      };
      match Lists::lookup(nodes, id2) {
        SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
          -- Case 1: `(MainNext(addr) - MainCur(addr)) - step`
          let c1 = match Lists::lookup(nodes, a) {
            SystemDeserializeV7::SysNodeV7::Sub(x, y) => {
              node_is_main_next_col(nodes, x, addr_col)
                * aff_is_main_plus_const(prior_aff(affs_rev, nc, y), addr_col, 0)
                * node_is_const_eq(affs_rev, nc, b, step) } ,
            _ => {  0 } ,
          };
          match c1 {
            1 => {  1 } ,
            _ => {
              -- Case 2: `MainNext(addr) - (MainCur(addr) + step)`
              let c2 = node_is_main_next_col(nodes, a, addr_col)
                * aff_is_main_plus_const(prior_aff(affs_rev, nc, b), addr_col, step);
              match c2 {
                1 => {  1 } ,
                _ => {
                  -- Case 3: `(MainCur(addr) + step) - MainNext(addr)`
                  aff_is_main_plus_const(prior_aff(affs_rev, nc, a), addr_col, step)
                    * node_is_main_next_col(nodes, b, addr_col) } ,
              } } ,
          } } ,
        _ => {  0 } ,
      }
    }

  fn node_is_trans_and_next(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, id: Field, act_col: Field) -> Field {
      let id2 = match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
        _ => {  id } ,
      };
      match Lists::lookup(nodes, id2) {
        SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
          let m1 = match Lists::lookup(nodes, a) {
            SystemDeserializeV7::SysNodeV7::IsTransition => {
              match Lists::lookup(nodes, b) {
                SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
                  Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - act_col) } ,
                SystemDeserializeV7::SysNodeV7::Neg(inner) => {  node_is_main_next_col(nodes, inner, act_col) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          };
          match m1 {
            1 => {  1 } ,
            _ => {
              match Lists::lookup(nodes, b) {
                SystemDeserializeV7::SysNodeV7::IsTransition => {
                  match Lists::lookup(nodes, a) {
                    SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
                      Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - act_col) } ,
                    SystemDeserializeV7::SysNodeV7::Neg(inner) => {  node_is_main_next_col(nodes, inner, act_col) } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
          } } ,
        _ => {  0 } ,
      }
    }

  -- Check whether `zeros` contains canonical ROM constraint:
  -- `kind == 0`: `Main(c1) * (1 - Main(c2))` (covers `active*(active-1)`, `count*(1-active)`, `active_{l+1}*(1-active_l)`).
  -- `kind == 1`: `IsTransition * MainNext(c1) * (Main(c2) - 1)`.
  -- `kind == 2`: `IsTransition * MainNext(c1) * (MainNext(c2) - Main(c2) - k)`.
  fn has_zero_rom_eq(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, affs_rev: Lists::List<OptAff>, nc: Field,
        zeros: Lists::List<Field>, kind: Field, c1: Field, c2: Field, k: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(z, rest) => {
          let z2 = match Lists::lookup(nodes, z) {
            SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
            _ => {  z } ,
          };
          let hit = match Lists::lookup(nodes, z2) {
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              match kind {
                0 => {
                  let oa = prior_aff(affs_rev, nc, a);
                  let ob = prior_aff(affs_rev, nc, b);
                  let p1 = aff_is_var_up_to_sign(oa, c1) * aff_is_one_minus_var_up_to_sign(ob, c2);
                  let p2 = aff_is_var_up_to_sign(ob, c1) * aff_is_one_minus_var_up_to_sign(oa, c2);
                  1 - (1 - p1) * (1 - p2) } ,
                1 => {
                  let p1 = node_is_trans_and_next(nodes, a, c1) * aff_is_one_minus_var_up_to_sign(prior_aff(affs_rev, nc, b), c2);
                  let p2 = node_is_trans_and_next(nodes, b, c1) * aff_is_one_minus_var_up_to_sign(prior_aff(affs_rev, nc, a), c2);
                  1 - (1 - p1) * (1 - p2) } ,
                _ => {
                  let p1 = node_is_trans_and_next(nodes, a, c1) * node_is_addr_step(nodes, affs_rev, nc, b, c2, k);
                  let p2 = node_is_trans_and_next(nodes, b, c1) * node_is_addr_step(nodes, affs_rev, nc, a, c2, k);
                  1 - (1 - p1) * (1 - p2) } ,
              } } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq(nodes, affs_rev, nc, rest, kind, c1, c2, k) } ,
          } } ,
      }
    }

  fn check_vec_rom_zeros(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, affs_rev: Lists::List<OptAff>, nc: Field,
        zeros: Lists::List<Field>, stride: Field, l: Field, lanes: Field) -> Field {
      match Fields::is_zero(l - lanes) {
        1 => {  1 } ,
        _ => {
          let c_col = 1 + l * stride;
          let a_col = 2 + l * stride;
          let ok_lane = has_zero_rom_eq(nodes, affs_rev, nc, zeros, 0, a_col, a_col, 0)
                      * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 0, c_col, a_col, 0);
          let ok_pref = match Fields::is_zero(l + 1 - lanes) {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq(nodes, affs_rev, nc, zeros, 0, 2 + (l + 1) * stride, a_col, 0) } ,
          };
          match ok_lane * ok_pref {
            1 => {  check_vec_rom_zeros(nodes, affs_rev, nc, zeros, stride, l + 1, lanes) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  -- Exact canonical segmented `<ROM:w>` verifier (`AdmissionSpec.circuitMemsegWidth?`, `rom.rs:143-290`).
  fn circuit_memseg_width(circ: SystemDeserializeV7::SysCircuitV7, affs_rev: Lists::List<OptAff>) -> (Field, Field) {
      let SystemDeserializeV7::SysCircuitV7::Mk(nodes, nc, zeros, _md, lks, _k, mw, pw, ph, _s2w) = circ;
      let lcount = Lists::length(lks);
      let zcount = Lists::length(zeros);
      let pre_ok = Fields::is_zero(ph) * Fields::is_zero(pw)
                 * UInt32::less_than_fields(2, lcount)
                 * UInt32::less_than_fields(3, zcount);
      match pre_ok {
        0 => {  (0, 0) } ,
        _ => {
          let (found_w, w) = find_memseg_cand_w(affs_rev, nc, lks);
          match found_w {
            0 => {  (0, 0) } ,
            _ => {
              let lanes = match lcount {
                3 => {  1 } ,
                _ => {  rom_lanes_of(w) } ,
              };
              let stride = w + 2;
              let shape_ok = Fields::is_zero(lcount - (lanes + 2))
                           * Fields::is_zero(mw - (1 + lanes * stride));
              match shape_ok {
                0 => {  (0, 0) } ,
                _ => {
                  match lanes {
                    1 => {
                      let lks_ok = has_lookup_rom_pull(affs_rev, nc, lks, 0, w, 2, 0, 3)
                                 * has_lookup_memseg(affs_rev, nc, lks, 0, 1, w, 2, stride, 1)
                                 * has_lookup_memseg(affs_rev, nc, lks, 1, 1, w, 2, stride, 1);
                      let zs_ok = has_zero_rom_eq(nodes, affs_rev, nc, zeros, 0, 1, 1, 0)
                                * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 0, 0, 1, 0)
                                * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 1, 1, 1, 0)
                                * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 2, 1, 2, 1);
                      let ok = lks_ok * zs_ok;
                      (ok, ok * w) } ,
                    _ => {
                      let lks_ok = check_vec_rom_lookups(affs_rev, nc, lks, w, stride, 0, lanes)
                                 * has_lookup_memseg(affs_rev, nc, lks, 0, 2, w, 0, stride, lanes)
                                 * has_lookup_memseg(affs_rev, nc, lks, 1, 2, w, 0, stride, lanes);
                      let last_act = 2 + (lanes - 1) * stride;
                      let zs_ok = check_vec_rom_zeros(nodes, affs_rev, nc, zeros, stride, 0, lanes)
                                * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 1, 2, last_act, 0)
                                * has_zero_rom_eq(nodes, affs_rev, nc, zeros, 2, 2, 0, lanes);
                      let ok = lks_ok * zs_ok;
                      (ok, ok * w) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Sound in-circuit boolean / bounded non-negative prover (`AdmissionSpec.BoolAnalysis`).
  inline fn aff_single_var(c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      match Fields::is_zero(c) {
        1 => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(col, v) = t0;
                  let ok = Fields::is_zero(v - 1) + Fields::is_zero(v + 1);
                  (ok, ok * col) } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }

  inline fn aff_one_minus_var(c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      match (*(ts)) {
        Lists::Node::Cons(t0, r1) => {
          match (*(r1)) {
            Lists::Node::Nil => {
              let AffTerm::Mk(col, v) = t0;
              let ok = Fields::is_zero(c - 1) * Fields::is_zero(v + 1)
                     + Fields::is_zero(c + 1) * Fields::is_zero(v - 1);
              (ok, ok * col) } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }

  fn aff_uniform_vars(ts: Lists::List<AffTerm>, exp_v: Field) -> (Field, Lists::List<Field>) {
      match (*(ts)) {
        Lists::Node::Nil => {  (1, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, v) = t;
          match Fields::is_zero(v - exp_v) {
            1 => {
              let (ok, cols) = aff_uniform_vars(rest, exp_v);
              (ok, (&(Lists::Node::Cons(col, cols)))) } ,
            _ => {  (0, (&(Lists::Node::Nil))) } ,
          } } ,
      }
    }

  inline fn aff_uniform_cols(c: Field, ts: Lists::List<AffTerm>) -> (Field, Lists::List<Field>) {
      match Fields::is_zero(c) {
        1 => {
          match (*(ts)) {
            Lists::Node::Cons(t0, _r1) => {
              let AffTerm::Mk(_col0, v0) = t0;
              match Fields::is_zero(v0 - 1) + Fields::is_zero(v0 + 1) {
                1 => {  aff_uniform_vars(ts, v0) } ,
                _ => {  (0, (&(Lists::Node::Nil))) } ,
              } } ,
            _ => {  (0, (&(Lists::Node::Nil))) } ,
          } } ,
        _ => {  (0, (&(Lists::Node::Nil))) } ,
      }
    }

  inline fn aff_var_minus_const(c: Field, ts: Lists::List<AffTerm>) -> (Field, Field, Field) {
      match (*(ts)) {
        Lists::Node::Cons(t0, r1) => {
          match (*(r1)) {
            Lists::Node::Nil => {
              let AffTerm::Mk(col, v) = t0;
              match Fields::is_zero(v - 1) {
                1 => {  (1, col, 0 - c) } ,
                _ => {
                  match Fields::is_zero(v + 1) {
                    1 => {  (1, col, c) } ,
                    _ => {  (0, 0, 0) } ,
                  } } ,
              } } ,
            _ => {  (0, 0, 0) } ,
          } } ,
        _ => {  (0, 0, 0) } ,
      }
    }

  -- Drop term `(u, u_coeff)` from `ts` for boolean self-cancellation `u * (c + ts) = 0`.
  fn aff_drop_term(ts: Lists::List<AffTerm>, u: Field, u_coeff: Field) -> (Field, Lists::List<AffTerm>) {
      match (*(ts)) {
        Lists::Node::Nil => {  (0, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, v) = t;
          match Fields::is_zero(col - u) * Fields::is_zero(v - u_coeff) {
            1 => {  (1, rest) } ,
            _ => {
              let (found, r2) = aff_drop_term(rest, u, u_coeff);
              (found, (&(Lists::Node::Cons(t, r2)))) } ,
          } } ,
      }
    }

  fn aff_nodes_append(a: Lists::List<AffNode>, b: Lists::List<AffNode>) -> Lists::List<AffNode> {
      match (*(a)) {
        Lists::Node::Nil => {  b } ,
        Lists::Node::Cons(x, rest) => {  (&(Lists::Node::Cons(x, aff_nodes_append(rest, b)))) } ,
      }
    }

  fn collect_mul_factors(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        affs_rev: Lists::List<OptAff>, id: Field, fuel: Field) -> (Field, Field, Lists::List<AffNode>) {
      match prior_aff(affs_rev, nc, id) {
        OptAff::Some(c, ts) => {
          (1, 1, (&(Lists::Node::Cons(AffNode::Mk(c, ts), (&(Lists::Node::Nil)))))) } ,
        _ => {
          match fuel {
            0 => {  (0, 0, (&(Lists::Node::Nil))) } ,
            _ => {
              match Lists::lookup(nodes, id) {
                SystemDeserializeV7::SysNodeV7::Neg(a) => {
                  collect_mul_factors(nodes, nc, affs_rev, a, fuel - 1) } ,
                SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
                  let (ok1, n1, f1) = collect_mul_factors(nodes, nc, affs_rev, a, fuel - 1);
                  match ok1 {
                    1 => {
                      let (ok2, n2, f2) = collect_mul_factors(nodes, nc, affs_rev, b, fuel - 1);
                      match ok2 {
                        1 => {
                          let tot = n1 + n2;
                          match UInt32::less_than_fields(tot, 4) {
                            1 => {  (1, tot, aff_nodes_append(f1, f2)) } ,
                            _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                          } } ,
                        _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                      } } ,
                    _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                  } } ,
                _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
              } } ,
          } } ,
      }
    }

  inline fn aff_terms_has_two(ts: Lists::List<AffTerm>) -> Field {
      match (*(ts)) {
        Lists::Node::Cons(_t0, r1) => {
          match (*(r1)) {
            Lists::Node::Cons(_t1, _r2) => {  1 } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  fn aff_node_in_list(xs: Lists::List<AffNode>, target: Lists::List<AffTerm>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(nd, rest) => {
          let AffNode::Mk(_c, ts) = nd;
          match aff_terms_eq(ts, target) {
            1 => {  1 } ,
            _ => {  aff_node_in_list(rest, target) } ,
          } } ,
      }
    }

  inline fn add_mbool_uniq(xs: Lists::List<AffNode>, ts: Lists::List<AffTerm>) -> Lists::List<AffNode> {
      match aff_node_in_list(xs, ts) {
        1 => {  xs } ,
        _ => {  (&(Lists::Node::Cons(AffNode::Mk(0, ts), xs))) } ,
      }
    }

  fn aff_drop_all_cols(ts: Lists::List<AffTerm>, cols: Lists::List<Field>, exp_v: Field) -> (Field, Lists::List<AffTerm>) {
      match (*(cols)) {
        Lists::Node::Nil => {  (1, ts) } ,
        Lists::Node::Cons(col, rest) => {
          let (found, ts1) = aff_drop_term(ts, col, exp_v);
          match found {
            1 => {  aff_drop_all_cols(ts1, rest, exp_v) } ,
            _ => {  (0, (&(Lists::Node::Nil))) } ,
          } } ,
      }
    }

  -- Extract multi-var boolean facts `a * (a ± 1) = 0` and uniform multi-var exclusion edges
  -- `A * (±(1 - A) + R) = 0` / `A * B = 0`.
  fn check_mbool_pair(ca: Field, ta: Lists::List<AffTerm>, cb: Field, tb: Lists::List<AffTerm>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>)
        -> (Lists::List<AffNode>, Lists::List<ColListPair>) {
      match Fields::is_zero(ca) * aff_terms_has_two(ta) {
        0 => {  (mbools, m_excls) } ,
        _ => {
          let is_cb_m1 = Fields::is_zero(cb + 1);
          let is_cb_p1 = Fields::is_zero(cb - 1);
          let mb1 = match is_cb_m1 + is_cb_p1 {
            1 => {
              let eq_same = aff_terms_eq(ta, tb);
              match is_cb_m1 * eq_same {
                1 => {  add_mbool_uniq(mbools, ta) } ,
                _ => {
                  match is_cb_p1 * eq_same {
                    1 => {  add_mbool_uniq(mbools, aff_terms_scale(ta, 0 - 1)) } ,
                    _ => {
                      let neg_tb = aff_terms_scale(tb, 0 - 1);
                      let eq_opp = aff_terms_eq(ta, neg_tb);
                      match is_cb_p1 * eq_opp {
                        1 => {  add_mbool_uniq(mbools, ta) } ,
                        _ => {
                          match is_cb_m1 * eq_opp {
                            1 => {  add_mbool_uniq(mbools, aff_terms_scale(ta, 0 - 1)) } ,
                            _ => {  mbools } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
            _ => {  mbools } ,
          };
          let (is_ua, acols) = aff_uniform_cols(0, ta);
          let me1 = match is_ua {
            0 => {  m_excls } ,
            _ => {
              match is_cb_p1 + is_cb_m1 {
                1 => {
                  let (dropped, rem) = aff_drop_all_cols(tb, acols, 0 - cb);
                  match dropped {
                    1 => {
                      let (is_ur, rcols) = aff_uniform_cols(0, rem);
                      match is_ur {
                        1 => {  (&(Lists::Node::Cons(ColListPair::Mk(acols, rcols), m_excls))) } ,
                        _ => {  m_excls } ,
                      } } ,
                    _ => {  m_excls } ,
                  } } ,
                _ => {
                  match Fields::is_zero(cb) {
                    1 => {
                      let (is_ub, bcols) = aff_uniform_cols(0, tb);
                      match is_ub {
                        1 => {  (&(Lists::Node::Cons(ColListPair::Mk(acols, bcols), m_excls))) } ,
                        _ => {  m_excls } ,
                      } } ,
                    _ => {  m_excls } ,
                  } } ,
              } } ,
          };
          (mb1, me1) } ,
      }
    }

  -- Extract `u * (±(Σ b_i - u)) = 0` (`u = 1 => Σ b_i = 1`) for sum-dominance disjointness.
  fn check_le_sum_pair(u: Field, cb: Field, tb: Lists::List<AffTerm>, le_sums: Lists::List<ExclEdge>) -> Lists::List<ExclEdge> {
      match Fields::is_zero(cb) * aff_terms_has_two(tb) {
        0 => {  le_sums } ,
        _ => {
          let (d1, r1) = aff_drop_term(tb, u, 1);
          match d1 {
            1 => {
              let (ok1, cols1) = aff_uniform_vars(r1, 0 - 1);
              match ok1 {
                1 => {  (&(Lists::Node::Cons(ExclEdge::Mk(u, cols1), le_sums))) } ,
                _ => {  le_sums } ,
              } } ,
            _ => {
              let (d2, r2) = aff_drop_term(tb, u, 0 - 1);
              match d2 {
                1 => {
                  let (ok2, cols2) = aff_uniform_vars(r2, 1);
                  match ok2 {
                    1 => {  (&(Lists::Node::Cons(ExclEdge::Mk(u, cols2), le_sums))) } ,
                    _ => {  le_sums } ,
                  } } ,
                _ => {  le_sums } ,
              } } ,
          } } ,
      }
    }

  fn process_pair_dir(ca: Field, ta: Lists::List<AffTerm>, cb: Field, tb: Lists::List<AffTerm>,
        vbool: Lists::List<Field>, zwo: Lists::List<FieldPair>, disj: Lists::List<FieldPair>,
        zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>, le_sums: Lists::List<ExclEdge>)
        -> (Lists::List<Field>, Lists::List<FieldPair>, Lists::List<FieldPair>,
            Lists::List<ZwoAff>, Lists::List<ExclEdge>, Lists::List<TagEq>,
            Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      let (mb1, me1) = check_mbool_pair(ca, ta, cb, tb, mbools, m_excls);
      let (is_om, s_om) = aff_one_minus_var(ca, ta);
      let (is_sv_b, col_b) = aff_single_var(cb, tb);
      let zwo1 = match is_om * is_sv_b {
        1 => {  add_pair_uniq(zwo, s_om, col_b) } ,
        _ => {  zwo } ,
      };
      let zaffs1 = match is_om * (1 - is_sv_b) * Fields::is_zero(cb) {
        1 => {
          match (*(tb)) {
            Lists::Node::Nil => {  zaffs } ,
            _ => {  (&(Lists::Node::Cons(ZwoAff::Mk(s_om, cb, tb), zaffs))) } ,
          } } ,
        _ => {  zaffs } ,
      };
      let (is_sv_a, u) = aff_single_var(ca, ta);
      let (is_om_b, s_b) = aff_one_minus_var(cb, tb);
      let vbool1 = match is_sv_a * is_om_b * Fields::is_zero(u - s_b) {
        1 => {  add_field_uniq(vbool, u) } ,
        _ => {  vbool } ,
      };
      let disj1 = match is_sv_a * is_sv_b * (1 - Fields::is_zero(u - col_b)) {
        1 => {  add_pair_uniq(disj, u, col_b) } ,
        _ => {  disj } ,
      };
      let excls1 = match is_sv_a {
        1 => {
          let (is_u, cols) = aff_uniform_cols(cb, tb);
          let e1 = match is_u {
            1 => {  (&(Lists::Node::Cons(ExclEdge::Mk(u, cols), excls))) } ,
            _ => {  excls } ,
          };
          -- Boolean self-cancellation: `u * (±(1 - u) + r) = 0 => u * r = 0`.
          match Fields::is_zero(cb - 1) + Fields::is_zero(cb + 1) {
            1 => {
              let (dropped, r_ts) = aff_drop_term(tb, u, 0 - cb);
              match dropped {
                1 => {
                  let (is_ur, r_cols) = aff_uniform_cols(0, r_ts);
                  match is_ur {
                    1 => {  (&(Lists::Node::Cons(ExclEdge::Mk(u, r_cols), e1))) } ,
                    _ => {  e1 } ,
                  } } ,
                _ => {  e1 } ,
              } } ,
            _ => {  e1 } ,
          } } ,
        _ => {  excls } ,
      };
      let ls1 = match is_sv_a {
        1 => {  check_le_sum_pair(u, cb, tb, le_sums) } ,
        _ => {  le_sums } ,
      };
      let tags1 = match is_sv_a {
        1 => {
          let (is_t, x_col, val) = aff_var_minus_const(cb, tb);
          match is_t {
            1 => {  (&(Lists::Node::Cons(TagEq::Mk(x_col, u, val), tags))) } ,
            _ => {  tags } ,
          } } ,
        _ => {  tags } ,
      };
      (vbool1, zwo1, disj1, zaffs1, excls1, tags1, mb1, me1, ls1)
    }

  fn process_pair(a: AffNode, b: AffNode,
        zvars: Lists::List<Field>, vbool: Lists::List<Field>, zwo: Lists::List<FieldPair>,
        disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>,
        tags: Lists::List<TagEq>, mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>)
        -> (Lists::List<Field>, Lists::List<Field>, Lists::List<FieldPair>,
            Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>, Lists::List<TagEq>,
            Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      let AffNode::Mk(ca, ta) = a;
      let AffNode::Mk(cb, tb) = b;
      let (is_sv_a, u) = aff_single_var(ca, ta);
      let zvars1 = match is_sv_a * aff_eq_up_to_sign(ca, ta, cb, tb) {
        1 => {  add_field_uniq(zvars, u) } ,
        _ => {  zvars } ,
      };
      let (vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
        process_pair_dir(ca, ta, cb, tb, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
      let (vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2) =
        process_pair_dir(cb, tb, ca, ta, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1);
      (zvars1, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2)
    }

  fn scan_zeros_facts(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        affs_rev: Lists::List<OptAff>, zeros: Lists::List<Field>,
        zvars: Lists::List<Field>, vbool: Lists::List<Field>, zwo: Lists::List<FieldPair>,
        disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>,
        tags: Lists::List<TagEq>, mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>, lins: Lists::List<AffNode>, triples: Lists::List<TripleZero>)
        -> (Lists::List<Field>, Lists::List<Field>, Lists::List<FieldPair>,
            Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>,
            Lists::List<ExclEdge>, Lists::List<AffNode>, Lists::List<TripleZero>) {
      match (*(zeros)) {
        Lists::Node::Nil => {  (zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples) } ,
        Lists::Node::Cons(z, rest) => {
          let (ok, cnt, fs) = collect_mul_factors(nodes, nc, affs_rev, z, 8);
          match ok {
            0 => {  scan_zeros_facts(nodes, nc, affs_rev, rest, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples) } ,
            _ => {
              match cnt {
                1 => {
                  let Lists::Node::Cons(f0, _r0) = (*(fs));
                  let AffNode::Mk(c0, t0) = f0;
                  let (is_sv, col) = aff_single_var(c0, t0);
                  let zv1 = match is_sv {
                    1 => {  add_field_uniq(zvars, col) } ,
                    _ => {  zvars } ,
                  };
                  let ln1 = match is_sv {
                    0 => {  (&(Lists::Node::Cons(f0, lins))) } ,
                    _ => {  lins } ,
                  };
                  scan_zeros_facts(nodes, nc, affs_rev, rest, zv1, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums, ln1, triples) } ,
                2 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, _r2) = (*(r1));
                  let (zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
                    process_pair(f0, f1, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
                  scan_zeros_facts(nodes, nc, affs_rev, rest, zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1, lins, triples) } ,
                3 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, r2) = (*(r1));
                  let Lists::Node::Cons(f2, _r3) = (*(r2));
                  let tr1 = (&(Lists::Node::Cons(TripleZero::Mk(f0, f1, f2), triples)));
                  scan_zeros_facts(nodes, nc, affs_rev, rest, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, tr1) } ,
                _ => {  scan_zeros_facts(nodes, nc, affs_rev, rest, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples) } ,
              } } ,
          } } ,
      }
    }

  fn scan_vbool_lite(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        affs_rev: Lists::List<OptAff>, zeros: Lists::List<Field>,
        zvars: Lists::List<Field>, vbool: Lists::List<Field>)
        -> (Lists::List<Field>, Lists::List<Field>) {
      match (*(zeros)) {
        Lists::Node::Nil => {  (zvars, vbool) } ,
        Lists::Node::Cons(z, rest) => {
          let (ok, cnt, fs) = collect_mul_factors(nodes, nc, affs_rev, z, 8);
          match ok {
            0 => {  scan_vbool_lite(nodes, nc, affs_rev, rest, zvars, vbool) } ,
            _ => {
              match cnt {
                1 => {
                  let Lists::Node::Cons(f0, _r0) = (*(fs));
                  let AffNode::Mk(c0, t0) = f0;
                  let (is_sv, col) = aff_single_var(c0, t0);
                  let zv1 = match is_sv {
                    1 => {  add_field_uniq(zvars, col) } ,
                    _ => {  zvars } ,
                  };
                  scan_vbool_lite(nodes, nc, affs_rev, rest, zv1, vbool) } ,
                2 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, _r2) = (*(r1));
                  let AffNode::Mk(ca, ta) = f0;
                  let AffNode::Mk(cb, tb) = f1;
                  let (is_sv_a, ua) = aff_single_var(ca, ta);
                  let (is_om_b, sb) = aff_one_minus_var(cb, tb);
                  let vb1 = match is_sv_a * is_om_b * Fields::is_zero(ua - sb) {
                    1 => {  add_field_uniq(vbool, ua) } ,
                    _ => {  vbool } ,
                  };
                  let (is_sv_b, ub) = aff_single_var(cb, tb);
                  let (is_om_a, sa) = aff_one_minus_var(ca, ta);
                  let vb2 = match is_sv_b * is_om_a * Fields::is_zero(ub - sa) {
                    1 => {  add_field_uniq(vb1, ub) } ,
                    _ => {  vb1 } ,
                  };
                  scan_vbool_lite(nodes, nc, affs_rev, rest, zvars, vb2) } ,
                _ => {  scan_vbool_lite(nodes, nc, affs_rev, rest, zvars, vbool) } ,
              } } ,
          } } ,
      }
    }

  fn zwo_step_inner(zwo_scan: Lists::List<FieldPair>, s: Field, p: Field, acc: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(zwo_scan)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(pr, rest) => {
          let FieldPair::Mk(x, gc) = pr;
          let acc1 = match Fields::is_zero(x - p) * (1 - Fields::is_zero(s - gc)) {
            1 => {  add_pair_uniq(acc, s, gc) } ,
            _ => {  acc } ,
          };
          zwo_step_inner(rest, s, p, acc1) } ,
      }
    }

  fn zwo_step(rem: Lists::List<FieldPair>, zwo_all: Lists::List<FieldPair>, acc: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(rem)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(pr, rest) => {
          let FieldPair::Mk(s, p) = pr;
          let acc1 = zwo_step_inner(zwo_all, s, p, acc);
          zwo_step(rest, zwo_all, acc1) } ,
      }
    }

  fn zwo_close(zwo: Lists::List<FieldPair>, rounds: Field) -> Lists::List<FieldPair> {
      match rounds {
        0 => {  zwo } ,
        _ => {  zwo_close(zwo_step(zwo, zwo, zwo), rounds - 1) } ,
      }
    }

  fn aff_terms_zwo(ts: Lists::List<AffTerm>, s: Field, zwo: Lists::List<FieldPair>) -> Field {
      match (*(ts)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, _v) = t;
          let ok = 1 - (1 - Fields::is_zero(col - s)) * (1 - pair_in_list(zwo, s, col));
          match ok {
            1 => {  aff_terms_zwo(rest, s, zwo) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  inline fn aff_vanishes_at(a: AffNode, s: Field, zwo: Lists::List<FieldPair>) -> Field {
      let AffNode::Mk(c, ts) = a;
      Fields::is_zero(c) * aff_terms_zwo(ts, s, zwo)
    }

  fn try_lift_triple_perm(sf: AffNode, af: AffNode, bf: AffNode,
        zvars: Lists::List<Field>, vbool: Lists::List<Field>, zwo: Lists::List<FieldPair>,
        disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>,
        tags: Lists::List<TagEq>, mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>)
        -> (Lists::List<Field>, Lists::List<Field>, Lists::List<FieldPair>,
            Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>, Lists::List<TagEq>,
            Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      let AffNode::Mk(cs, ts) = sf;
      let (is_sv, s) = aff_single_var(cs, ts);
      let ok = is_sv * field_in_list(vbool, s)
             * (1 - (1 - aff_vanishes_at(af, s, zwo)) * (1 - aff_vanishes_at(bf, s, zwo)));
      match ok {
        1 => {  process_pair(af, bf, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums) } ,
        _ => {  (zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums) } ,
      }
    }

  fn lift_triples(triples: Lists::List<TripleZero>,
        zvars: Lists::List<Field>, vbool: Lists::List<Field>, zwo: Lists::List<FieldPair>,
        disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>,
        tags: Lists::List<TagEq>, mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>)
        -> (Lists::List<Field>, Lists::List<Field>, Lists::List<FieldPair>,
            Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>, Lists::List<TagEq>,
            Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      match (*(triples)) {
        Lists::Node::Nil => {  (zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums) } ,
        Lists::Node::Cons(tr, rest) => {
          let TripleZero::Mk(f0, f1, f2) = tr;
          let (zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
            try_lift_triple_perm(f0, f1, f2, zvars, vbool, zwo, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
          let (zv2, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2) =
            try_lift_triple_perm(f1, f0, f2, zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1);
          let (zv3, vb3, zw3, dj3, za3, ex3, tg3, mb3, me3, ls3) =
            try_lift_triple_perm(f2, f0, f1, zv2, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2);
          lift_triples(rest, zv3, vb3, zw3, dj3, za3, ex3, tg3, mb3, me3, ls3) } ,
      }
    }

  fn all_in_list(xs: Lists::List<Field>, set: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(x, rest) => {
          match field_in_list(set, x) {
            1 => {  all_in_list(rest, set) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn add_pairs_with(u: Field, vs: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(vs)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(v, rest) => {
          let d1 = match Fields::is_zero(u - v) {
            1 => {  disj } ,
            _ => {  add_pair_uniq(disj, u, v) } ,
          };
          add_pairs_with(u, rest, d1) } ,
      }
    }

  fn add_clique_pairs(vs: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(vs)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(v, rest) => {
          add_clique_pairs(rest, add_pairs_with(v, rest, disj)) } ,
      }
    }

  fn add_zwo_list(s: Field, vs: Lists::List<Field>, zwo: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(vs)) {
        Lists::Node::Nil => {  zwo } ,
        Lists::Node::Cons(v, rest) => {
          add_zwo_list(s, rest, add_pair_uniq(zwo, s, v)) } ,
      }
    }

  -- Inspect linear zero `s - Σ b_i = 0` (`pos_cnt == 1`, all `b_i` have coeff `-1`, all boolean).
  fn split_lin_sb(ts: Lists::List<AffTerm>, pos_cnt: Field, pos_col: Field, negs: Lists::List<Field>,
        vbool: Lists::List<Field>) -> (Field, Field, Lists::List<Field>) {
      match (*(ts)) {
        Lists::Node::Nil => {  (Fields::is_zero(pos_cnt - 1), pos_col, negs) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, v) = t;
          match field_in_list(vbool, col) {
            0 => {  (0, 0, (&(Lists::Node::Nil))) } ,
            _ => {
              match Fields::is_zero(v - 1) {
                1 => {
                  match pos_cnt {
                    0 => {  split_lin_sb(rest, 1, col, negs, vbool) } ,
                    _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                  } } ,
                _ => {
                  match Fields::is_zero(v + 1) {
                    1 => {  split_lin_sb(rest, pos_cnt, pos_col, (&(Lists::Node::Cons(col, negs))), vbool) } ,
                    _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn lift_lins(lins: Lists::List<AffNode>, vbool: Lists::List<Field>,
        zwo: Lists::List<FieldPair>, disj: Lists::List<FieldPair>) -> (Lists::List<FieldPair>, Lists::List<FieldPair>) {
      match (*(lins)) {
        Lists::Node::Nil => {  (zwo, disj) } ,
        Lists::Node::Cons(ln, rest) => {
          let AffNode::Mk(c, ts) = ln;
          -- Case 1: `±(1 - Σ b_i) = 0`
          let (zw1, dj1) = match Fields::is_zero(c - 1) + Fields::is_zero(c + 1) {
            1 => {
              let (ok_u, cols) = aff_uniform_vars(ts, 0 - c);
              match ok_u * all_in_list(cols, vbool) {
                1 => {  (zwo, add_clique_pairs(cols, disj)) } ,
                _ => {  (zwo, disj) } ,
              } } ,
            _ => {
              -- Case 2: `±(s - Σ b_i) = 0`
              match Fields::is_zero(c) {
                1 => {
                  let (ok1, s1, ns1) = split_lin_sb(ts, 0, 0, (&(Lists::Node::Nil)), vbool);
                  match ok1 {
                    1 => {  (add_zwo_list(s1, ns1, zwo), add_clique_pairs(ns1, disj)) } ,
                    _ => {
                      let (ok2, s2, ns2) = split_lin_sb(aff_terms_scale(ts, 0 - 1), 0, 0, (&(Lists::Node::Nil)), vbool);
                      match ok2 {
                        1 => {  (add_zwo_list(s2, ns2, zwo), add_clique_pairs(ns2, disj)) } ,
                        _ => {  (zwo, disj) } ,
                      } } ,
                  } } ,
                _ => {  (zwo, disj) } ,
              } } ,
          };
          lift_lins(rest, vbool, zw1, dj1) } ,
      }
    }

  fn lift_excls(excls: Lists::List<ExclEdge>, vbool: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(excls)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(ex, rest) => {
          let ExclEdge::Mk(u, vs) = ex;
          let d1 = match field_in_list(vbool, u) * all_in_list(vs, vbool) {
            1 => {  add_pairs_with(u, vs, disj) } ,
            _ => {  disj } ,
          };
          lift_excls(rest, vbool, d1) } ,
      }
    }

  fn lift_tags_inner(x1: Field, u1: Field, v1: Field, rest: Lists::List<TagEq>,
        vbool: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(rest)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(tg, tail) => {
          let TagEq::Mk(x2, u2, v2) = tg;
          let hit = Fields::is_zero(x1 - x2) * (1 - Fields::is_zero(u1 - u2))
                  * (1 - Fields::is_zero(v1 - v2)) * field_in_list(vbool, u2);
          let d1 = match hit {
            1 => {  add_pair_uniq(disj, u1, u2) } ,
            _ => {  disj } ,
          };
          lift_tags_inner(x1, u1, v1, tail, vbool, d1) } ,
      }
    }

  fn lift_tags(tags: Lists::List<TagEq>, vbool: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(tags)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(tg, rest) => {
          let TagEq::Mk(x1, u1, v1) = tg;
          let d1 = match field_in_list(vbool, u1) {
            1 => {  lift_tags_inner(x1, u1, v1, rest, vbool, disj) } ,
            _ => {  disj } ,
          };
          lift_tags(rest, vbool, d1) } ,
      }
    }

  fn lift_zaffs_zwo(zaffs: Lists::List<ZwoAff>, vbool: Lists::List<Field>,
        zwo: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(zaffs)) {
        Lists::Node::Nil => {  zwo } ,
        Lists::Node::Cons(za, rest) => {
          let ZwoAff::Mk(s, c, ts) = za;
          let (is_u, cols) = aff_uniform_cols(c, ts);
          let ok = is_u * all_in_list(cols, vbool) * field_le_128(Lists::length(cols));
          let zw1 = match ok {
            1 => {  add_zwo_list(s, cols, zwo) } ,
            _ => {  zwo } ,
          };
          lift_zaffs_zwo(rest, vbool, zw1) } ,
      }
    }

  fn lift_mbools_cliques(mbools: Lists::List<AffNode>, vbool: Lists::List<Field>,
        disj: Lists::List<FieldPair>, unif_mbools: Lists::List<ColList>)
        -> (Lists::List<FieldPair>, Lists::List<ColList>) {
      match (*(mbools)) {
        Lists::Node::Nil => {  (disj, unif_mbools) } ,
        Lists::Node::Cons(mb, rest) => {
          let AffNode::Mk(_c, ts) = mb;
          let (ok_u, cols) = aff_uniform_vars(ts, 1);
          let ok = ok_u * all_in_list(cols, vbool) * field_le_128(Lists::length(cols));
          let (dj1, um1) = match ok {
            1 => {  (add_clique_pairs(cols, disj), (&(Lists::Node::Cons(ColList::Mk(cols), unif_mbools)))) } ,
            _ => {  (disj, unif_mbools) } ,
          };
          lift_mbools_cliques(rest, vbool, dj1, um1) } ,
      }
    }

  fn cols_eq(a: Lists::List<Field>, b: Lists::List<Field>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        Lists::Node::Cons(x, ra) => {
          match (*(b)) {
            Lists::Node::Cons(y, rb) => {
              match Fields::is_zero(x - y) {
                1 => {  cols_eq(ra, rb) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn cols_in_list(xs: Lists::List<ColList>, target: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(cl, rest) => {
          let ColList::Mk(cs) = cl;
          match cols_eq(cs, target) {
            1 => {  1 } ,
            _ => {  cols_in_list(rest, target) } ,
          } } ,
      }
    }

  fn add_cross_pairs(as_: Lists::List<Field>, bs: Lists::List<Field>,
        disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(as_)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(a, rest) => {
          add_cross_pairs(rest, bs, add_pairs_with(a, bs, disj)) } ,
      }
    }

  fn lift_m_excls(m_excls: Lists::List<ColListPair>, unif_mbools: Lists::List<ColList>,
        vbool: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(m_excls)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(me, rest) => {
          let ColListPair::Mk(acols, rcols) = me;
          let ok = cols_in_list(unif_mbools, acols) * all_in_list(rcols, vbool)
                 * field_le_128(Lists::length(rcols));
          let dj1 = match ok {
            1 => {  add_cross_pairs(acols, rcols, disj) } ,
            _ => {  disj } ,
          };
          lift_m_excls(rest, unif_mbools, vbool, dj1) } ,
      }
    }

  fn collect_ancestors(zwo: Lists::List<FieldPair>, vbool: Lists::List<Field>, col: Field, acc: Lists::List<Field>) -> Lists::List<Field> {
      match (*(zwo)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(pr, rest) => {
          let FieldPair::Mk(s, c) = pr;
          let acc1 = match Fields::is_zero(c - col) * field_in_list(vbool, s) {
            1 => {  add_field_uniq(acc, s) } ,
            _ => {  acc } ,
          };
          collect_ancestors(rest, vbool, col, acc1) } ,
      }
    }

  fn anc_disj_one(a: Field, bs: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Field {
      match (*(bs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(b, rest) => {
          let hit = 1 - (1 - pair_in_list(disj, a, b)) * (1 - pair_in_list(disj, b, a));
          match hit {
            1 => {  1 } ,
            _ => {  anc_disj_one(a, rest, disj) } ,
          } } ,
      }
    }

  fn anc_disj_lists(as_: Lists::List<Field>, bs: Lists::List<Field>, disj: Lists::List<FieldPair>) -> Field {
      match (*(as_)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(a, rest) => {
          match anc_disj_one(a, bs, disj) {
            1 => {  1 } ,
            _ => {  anc_disj_lists(rest, bs, disj) } ,
          } } ,
      }
    }

  inline fn vars_disjoint(facts: BoolFacts, u: Field, v: Field) -> Field {
      match Fields::is_zero(u - v) {
        1 => {  0 } ,
        _ => {
          let BoolFacts::Mk(_zv, vbool, zwo, disj, _za, _mb) = facts;
          let au = collect_ancestors(zwo, vbool, u, (&(Lists::Node::Cons(u, (&(Lists::Node::Nil))))));
          let av = collect_ancestors(zwo, vbool, v, (&(Lists::Node::Cons(v, (&(Lists::Node::Nil))))));
          anc_disj_lists(au, av, disj) } ,
      }
    }

  fn all_disj_with(facts: BoolFacts, col: Field, cols: Lists::List<Field>) -> Field {
      match (*(cols)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(c, rest) => {
          match vars_disjoint(facts, col, c) {
            1 => {  all_disj_with(facts, col, rest) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn lift_le_sums_inner(u: Field, cols: Lists::List<Field>, vs: Lists::List<Field>,
        facts: BoolFacts, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(vs)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(v, rest) => {
          let hit = (1 - Fields::is_zero(u - v)) * all_disj_with(facts, v, cols);
          let d1 = match hit {
            1 => {  add_pair_uniq(disj, u, v) } ,
            _ => {  disj } ,
          };
          lift_le_sums_inner(u, cols, rest, facts, d1) } ,
      }
    }

  fn lift_le_sums(le_sums: Lists::List<ExclEdge>, vbool: Lists::List<Field>,
        facts: BoolFacts, disj: Lists::List<FieldPair>) -> Lists::List<FieldPair> {
      match (*(le_sums)) {
        Lists::Node::Nil => {  disj } ,
        Lists::Node::Cons(ls, rest) => {
          let ExclEdge::Mk(u, cols) = ls;
          let ok = field_in_list(vbool, u) * all_in_list(cols, vbool)
                 * field_le_128(Lists::length(cols));
          let d1 = match ok {
            1 => {  lift_le_sums_inner(u, cols, vbool, facts, disj) } ,
            _ => {  disj } ,
          };
          lift_le_sums(rest, vbool, facts, d1) } ,
      }
    }

  fn build_bool_facts(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>) -> BoolFacts {
      let nil_f = (&(Lists::Node::Nil));
      let nil_p = (&(Lists::Node::Nil));
      let (zv0, vb0, zw0, dj0, za0, ex0, tg0, mb0, me0, ls0, lins, triples) =
        scan_zeros_facts(nodes, nc, affs_rev, zeros, nil_f, nil_f, nil_p, nil_p,
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)),
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)),
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)));
      let zw0b = lift_zaffs_zwo(za0, vb0, zw0);
      let zw1 = zwo_close(zw0b, 4);
      let (zv2, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2) =
        lift_triples(triples, zv0, vb0, zw1, dj0, za0, ex0, tg0, mb0, me0, ls0);
      let zw2b = lift_zaffs_zwo(za2, vb2, zw2);
      let (zw3, dj3) = lift_lins(lins, vb2, zw2b, dj2);
      let (dj3b, um2) = lift_mbools_cliques(mb2, vb2, dj3, (&(Lists::Node::Nil)));
      let zw4 = zwo_close(zw3, 2);
      let dj4 = lift_excls(ex2, vb2, dj3b);
      let dj5 = lift_m_excls(me2, um2, vb2, dj4);
      let dj6 = lift_tags(tg2, vb2, dj5);
      let facts_pre = BoolFacts::Mk(zv2, vb2, zw4, dj6, za2, mb2);
      let dj7 = lift_le_sums(ls2, vb2, facts_pre, dj6);
      BoolFacts::Mk(zv2, vb2, zw4, dj7, za2, mb2)
    }

  fn build_bool_facts_lite(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>) -> BoolFacts {
      let nil_f = (&(Lists::Node::Nil));
      let nil_p = (&(Lists::Node::Nil));
      let (zv, vb) = scan_vbool_lite(nodes, nc, affs_rev, zeros, nil_f, nil_f);
      BoolFacts::Mk(zv, vb, nil_p, nil_p, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)))
    }

  fn all_pairs_disjoint(facts: BoolFacts, xs: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(x, rest) => {
          match all_disj_with(facts, x, rest) {
            1 => {  all_pairs_disjoint(facts, rest) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn aff_drop_zeros(ts: Lists::List<AffTerm>, zvars: Lists::List<Field>) -> Lists::List<AffTerm> {
      match (*(ts)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, _v) = t;
          match field_in_list(zvars, col) {
            1 => {  aff_drop_zeros(rest, zvars) } ,
            _ => {  (&(Lists::Node::Cons(t, aff_drop_zeros(rest, zvars)))) } ,
          } } ,
      }
    }

  fn push_copies(col: Field, rem: Field, tail: Lists::List<Field>) -> Lists::List<Field> {
      match rem {
        0 => {  tail } ,
        _ => {  (&(Lists::Node::Cons(col, push_copies(col, rem - 1, tail)))) } ,
      }
    }

  fn partition_aff_terms(ts: Lists::List<AffTerm>, vbool: Lists::List<Field>)
        -> (Field, Lists::List<AffTerm>, Lists::List<Field>, Field) {
      match (*(ts)) {
        Lists::Node::Nil => {  (1, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 1) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          match field_in_list(vbool, col) {
            0 => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0) } ,
            _ => {
              let (ok_r, pos_r, neg_r, small_r) = partition_aff_terms(rest, vbool);
              match ok_r {
                0 => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0) } ,
                _ => {
                  match (1 - Fields::is_zero(coeff)) * field_le_u24(coeff) {
                    1 => {
                      let sm = field_le_64(coeff) * small_r;
                      (1, (&(Lists::Node::Cons(t, pos_r))), neg_r, sm) } ,
                    _ => {
                      let (is_neg, d) = field_is_neg_le_64(coeff);
                      match is_neg {
                        1 => {  (1, pos_r, push_copies(col, d, neg_r), small_r) } ,
                        _ => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn insert_clique(facts: BoolFacts, cliques: Lists::List<Clique>, col: Field, coeff: Field) -> Lists::List<Clique> {
      match (*(cliques)) {
        Lists::Node::Nil => {
          (&(Lists::Node::Cons(Clique::Mk((&(Lists::Node::Cons(col, (&(Lists::Node::Nil))))), coeff), (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(cl, rest) => {
          let Clique::Mk(cols, mc) = cl;
          match all_disj_with(facts, col, cols) {
            1 => {
              (&(Lists::Node::Cons(Clique::Mk((&(Lists::Node::Cons(col, cols))), field_max(mc, coeff)), rest))) } ,
            _ => {
              (&(Lists::Node::Cons(cl, insert_clique(facts, rest, col, coeff)))) } ,
          } } ,
      }
    }

  fn build_cliques(facts: BoolFacts, pos_terms: Lists::List<AffTerm>, cliques: Lists::List<Clique>) -> Lists::List<Clique> {
      match (*(pos_terms)) {
        Lists::Node::Nil => {  cliques } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          build_cliques(facts, rest, insert_clique(facts, cliques, col, coeff)) } ,
      }
    }

  fn sum_cliques_ub(cliques: Lists::List<Clique>, acc: Field) -> (Field, Field) {
      match (*(cliques)) {
        Lists::Node::Nil => {  (field_le_u24(acc), acc) } ,
        Lists::Node::Cons(cl, rest) => {
          let Clique::Mk(_cols, mc) = cl;
          let s = acc + mc;
          match field_le_u24(s) {
            1 => {  sum_cliques_ub(rest, s) } ,
            _ => {  (0, 0) } ,
          } } ,
      }
    }

  fn push_buckets(col: Field, rem: Field, tail: Lists::List<Bucket>) -> Lists::List<Bucket> {
      match rem {
        0 => {  tail } ,
        _ => {  (&(Lists::Node::Cons(Bucket::Mk(col, (&(Lists::Node::Nil))), push_buckets(col, rem - 1, tail)))) } ,
      }
    }

  fn expand_pos_buckets(pos_terms: Lists::List<AffTerm>) -> Lists::List<Bucket> {
      match (*(pos_terms)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          push_buckets(col, coeff, expand_pos_buckets(rest)) } ,
      }
    }

  fn place_neg_in_buckets(facts: BoolFacts, zwo: Lists::List<FieldPair>, buckets: Lists::List<Bucket>, n: Field)
        -> (Field, Lists::List<Bucket>) {
      match (*(buckets)) {
        Lists::Node::Nil => {  (0, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(bk, rest) => {
          let Bucket::Mk(p, placed) = bk;
          let dom = 1 - (1 - Fields::is_zero(n - p)) * (1 - pair_in_list(zwo, p, n));
          match dom * all_disj_with(facts, n, placed) {
            1 => {  (1, (&(Lists::Node::Cons(Bucket::Mk(p, (&(Lists::Node::Cons(n, placed)))), rest)))) } ,
            _ => {
              let (ok, r2) = place_neg_in_buckets(facts, zwo, rest, n);
              (ok, (&(Lists::Node::Cons(bk, r2)))) } ,
          } } ,
      }
    }

  fn match_all_negs(facts: BoolFacts, zwo: Lists::List<FieldPair>, buckets: Lists::List<Bucket>, negs: Lists::List<Field>) -> Field {
      match (*(negs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(n, rest) => {
          let (ok, b2) = place_neg_in_buckets(facts, zwo, buckets, n);
          match ok {
            1 => {  match_all_negs(facts, zwo, b2, rest) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn has_zwo_aff(zaffs: Lists::List<ZwoAff>, s: Field, c: Field, ts: Lists::List<AffTerm>) -> Field {
      match (*(zaffs)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(za, rest) => {
          let ZwoAff::Mk(zs, zc, zt) = za;
          match Fields::is_zero(zs - s) * aff_eq_up_to_sign(c, ts, zc, zt) {
            1 => {  1 } ,
            _ => {  has_zwo_aff(rest, s, c, ts) } ,
          } } ,
      }
    }

  -- Core sound tight upper bound `M <= 2^24` without multi-var boolean peeling.
  fn aff_nonneg_ub_core(facts: BoolFacts, c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      let BoolFacts::Mk(zvars, vbool, zwo, _disj, zaffs, _mbools) = facts;
      let ts1 = aff_drop_zeros(ts, zvars);
      match (*(ts1)) {
        Lists::Node::Nil => {
          let ok = field_le_u24(c);
          (ok, ok * c) } ,
        _ => {
          let (ok_p, pos_terms, neg_cols, pos_small) = partition_aff_terms(ts1, vbool);
          match ok_p * field_le_u24(c) {
            0 => {  (0, 0) } ,
            _ => {
              let cliques = build_cliques(facts, pos_terms, (&(Lists::Node::Nil)));
              let (ok_ub, ub) = sum_cliques_ub(cliques, c);
              match ok_ub {
                0 => {  (0, 0) } ,
                _ => {
                  match (*(neg_cols)) {
                    Lists::Node::Nil => {  (1, ub) } ,
                    _ => {
                      -- Require small constant & positive coefficients for negative-term cancellation.
                      match field_le_64(c) * pos_small {
                        0 => {  (0, 0) } ,
                        _ => {
                          -- Rule 1: constant covers negatives (`c >= 1` and `#negs <= c` or pairwise disjoint).
                          let r1 = match Fields::is_zero(c) {
                            1 => {  0 } ,
                            _ => {
                              let nlen = Lists::length(neg_cols);
                              match UInt32::less_than_fields(nlen, c + 1) {
                                1 => {  1 } ,
                                _ => {  all_pairs_disjoint(facts, neg_cols) } ,
                              } } ,
                          };
                          match r1 {
                            1 => {  (1, ub) } ,
                            _ => {
                              -- Rule 2: single positive `s` (`c == 0`), `(1 - s) * aff == 0`, pairwise disjoint negs.
                              let r2 = match Fields::is_zero(c) {
                                1 => {
                                  match (*(pos_terms)) {
                                    Lists::Node::Cons(pt0, pr1) => {
                                      match (*(pr1)) {
                                        Lists::Node::Nil => {
                                          let AffTerm::Mk(s_col, s_v) = pt0;
                                          Fields::is_zero(s_v - 1)
                                            * has_zwo_aff(zaffs, s_col, c, ts1)
                                            * all_pairs_disjoint(facts, neg_cols) } ,
                                        _ => {  0 } ,
                                      } } ,
                                    _ => {  0 } ,
                                  } } ,
                                _ => {  0 } ,
                              };
                              match r2 {
                                1 => {  (1, 1) } ,
                                _ => {
                                  -- Rule 3: greedy bucket dominance matching.
                                  let buckets = expand_pos_buckets(pos_terms);
                                  let ok_m = match_all_negs(facts, zwo, buckets, neg_cols);
                                  (ok_m, ok_m * ub) } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Score peeling `mb ∈ {0, 1}` from `cur` (`cur - mb`) via sorted merge.
  -- Returns `(ok, score)` where `score = neg_h * 65536 + unexp_h * 256 + exact_h` (`|mb| <= 128 => score < 2^24`).
  fn score_mbool_peel(cur: Lists::List<AffTerm>, mb: Lists::List<AffTerm>, vbool: Lists::List<Field>,
        neg_h: Field, unexp_h: Field, exact_h: Field) -> (Field, Field) {
      match (*(mb)) {
        Lists::Node::Nil => {
          let ok = 1 - Fields::is_zero(unexp_h);
          (ok, ok * (neg_h * 65536 + unexp_h * 256 + exact_h)) } ,
        Lists::Node::Cons(tm, mbr) => {
          let AffTerm::Mk(km, cm) = tm;
          match (*(cur)) {
            Lists::Node::Nil => {
              match Fields::is_zero(cm + 1) * field_in_list(vbool, km) {
                1 => {  score_mbool_peel(cur, mbr, vbool, neg_h, unexp_h, exact_h) } ,
                _ => {  (0, 0) } ,
              } } ,
            Lists::Node::Cons(tc, curr) => {
              let AffTerm::Mk(kc, cc) = tc;
              match Fields::is_zero(kc - km) {
                1 => {
                  let is_vb = field_in_list(vbool, km);
                  let is_unexp = 1 - (1 - Fields::is_zero(cc)) * field_le_64(cc) * is_vb;
                  match Fields::is_zero(cc - cm) {
                    1 => {
                      let nh1 = neg_h + Fields::is_zero(cc + 1);
                      score_mbool_peel(curr, mbr, vbool, nh1, unexp_h + is_unexp, exact_h + 1) } ,
                    _ => {
                      let can_pos = match (1 - Fields::is_zero(cm)) * field_le_64(cm) * field_le_128(cc) {
                        1 => {  UInt32::less_than_fields(cm, cc) } ,
                        _ => {  0 } ,
                      };
                      match can_pos {
                        1 => {  score_mbool_peel(curr, mbr, vbool, neg_h, unexp_h + is_unexp, exact_h) } ,
                        _ => {
                          let can_bump = Fields::is_zero(cm + 1) * field_le_64(cc + 1) * is_vb;
                          match can_bump {
                            1 => {  score_mbool_peel(curr, mbr, vbool, neg_h, unexp_h, exact_h) } ,
                            _ => {  (0, 0) } ,
                          } } ,
                      } } ,
                  } } ,
                _ => {
                  match UInt32::less_than_fields(kc, km) {
                    1 => {  score_mbool_peel(curr, mb, vbool, neg_h, unexp_h, exact_h) } ,
                    _ => {
                      match Fields::is_zero(cm + 1) * field_in_list(vbool, km) {
                        1 => {  score_mbool_peel(cur, mbr, vbool, neg_h, unexp_h, exact_h) } ,
                        _ => {  (0, 0) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn pick_best_mbool(cur: Lists::List<AffTerm>, mbools: Lists::List<AffNode>, vbool: Lists::List<Field>,
        best_ok: Field, best_score: Field, best_mb: Lists::List<AffTerm>) -> (Field, Lists::List<AffTerm>) {
      match (*(mbools)) {
        Lists::Node::Nil => {  (best_ok, best_mb) } ,
        Lists::Node::Cons(nd, rest) => {
          let AffNode::Mk(_c, mb) = nd;
          let (ok, sc) = score_mbool_peel(cur, mb, vbool, 0, 0, 0);
          let take = match ok {
            1 => {
              match best_ok {
                0 => {  1 } ,
                _ => {  UInt32::less_than_fields(best_score, sc) } ,
              } } ,
            _ => {  0 } ,
          };
          match take {
            1 => {  pick_best_mbool(cur, rest, vbool, 1, sc, mb) } ,
            _ => {  pick_best_mbool(cur, rest, vbool, best_ok, best_score, best_mb) } ,
          } } ,
      }
    }

  fn peel_mbools_loop(facts: BoolFacts, c: Field, cur: Lists::List<AffTerm>,
        mbools: Lists::List<AffNode>, vbool: Lists::List<Field>, peeled: Field, fuel: Field) -> (Field, Field) {
      match fuel {
        0 => {  (0, 0) } ,
        _ => {
          let (found, best_mb) = pick_best_mbool(cur, mbools, vbool, 0, 0, (&(Lists::Node::Nil)));
          match found {
            0 => {  (0, 0) } ,
            _ => {
              let (ok_sub, cur1) = aff_terms_add(cur, aff_terms_scale(best_mb, 0 - 1), 128);
              match ok_sub {
                0 => {  (0, 0) } ,
                _ => {
                  let p1 = peeled + 1;
                  let (ok_r, ub_r) = aff_nonneg_ub_core(facts, c, cur1);
                  match ok_r {
                    1 => {
                      let tot = p1 + ub_r;
                      let ok_ub = field_le_u24(tot);
                      (ok_ub, ok_ub * tot) } ,
                    _ => {  peel_mbools_loop(facts, c, cur1, mbools, vbool, p1, fuel - 1) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Sound tight upper bound `M <= 2^24` iff affine expression `(c, ts)` is proven in `[0, M]`.
  fn aff_nonneg_ub(facts: BoolFacts, c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      let (ok0, ub0) = aff_nonneg_ub_core(facts, c, ts);
      match ok0 {
        1 => {  (1, ub0) } ,
        _ => {
          let BoolFacts::Mk(zvars, vbool, _zwo, _disj, _zaffs, mbools) = facts;
          match (*(mbools)) {
            Lists::Node::Nil => {  (0, 0) } ,
            _ => {
              match field_le_64(c) {
                1 => {
                  let ts1 = aff_drop_zeros(ts, zvars);
                  peel_mbools_loop(facts, c, ts1, mbools, vbool, 0, 16) } ,
                _ => {  (0, 0) } ,
              } } ,
          } } ,
      }
    }

  -- Sound bounded-fuel non-negative DAG evaluator returning `(1, ub)` with `ub <= 2^24`
  -- iff `nodes[id]` is mathematically proven to evaluate in `[0, ub]` on every valid row.
  fn node_nonneg_ub(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        affs_rev: Lists::List<OptAff>, facts: BoolFacts, id: Field, fuel: Field) -> (Field, Field) {
      let aff_res = match prior_aff(affs_rev, nc, id) {
        OptAff::Some(c, ts) => {  aff_nonneg_ub(facts, c, ts) } ,
        _ => {  (0, 0) } ,
      };
      let (ok_a, ub_a) = aff_res;
      match ok_a {
        1 => {  (1, ub_a) } ,
        _ => {
          match fuel {
            0 => {  (0, 0) } ,
            _ => {
              match Lists::lookup(nodes, id) {
                SystemDeserializeV7::SysNodeV7::Add(x, y) => {
                  let (ok1, u1) = node_nonneg_ub(nodes, nc, affs_rev, facts, x, fuel - 1);
                  match ok1 {
                    1 => {
                      let (ok2, u2) = node_nonneg_ub(nodes, nc, affs_rev, facts, y, fuel - 1);
                      let ok = ok2 * field_le_u24(u1 + u2);
                      (ok, ok * (u1 + u2)) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                SystemDeserializeV7::SysNodeV7::Mul(x, y) => {
                  let (ok1, u1) = node_nonneg_ub(nodes, nc, affs_rev, facts, x, fuel - 1);
                  match ok1 {
                    1 => {
                      let (ok2, u2) = node_nonneg_ub(nodes, nc, affs_rev, facts, y, fuel - 1);
                      let ok = ok2 * field_le_u24(u1 * u2);
                      (ok, ok * (u1 * u2)) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
          } } ,
      }
    }

  inline fn empty_bool_facts() -> BoolFacts {
      BoolFacts::Mk((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)),
        (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)))
    }

  fn node_is_main_cur(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Var(src, off, _idx) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off) } ,
        _ => {  0 } ,
      }
    }

  fn node_is_neg_main_cur(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Neg(inner) => {  node_is_main_cur(nodes, inner) } ,
        _ => {  0 } ,
      }
    }

  -- Logical row weight from `CALL`/`ROM`/dynamic receive pulls + overflow (`0 => 1`, `1..=16 => w`, `>16 => 0`).
  fn call_pull_weight(pulls: Field) -> Field {
      match pulls {
        0 => {  1 } , 1 => {  1 } , 2 => {  2 } , 3 => {  3 } , 4 => {  4 } ,
        5 => {  5 } , 6 => {  6 } , 7 => {  7 } , 8 => {  8 } ,
        9 => {  9 } , 10 => {  10 } , 11 => {  11 } , 12 => {  12 } ,
        13 => {  13 } , 14 => {  14 } , 15 => {  15 } , 16 => {  16 } ,
        _ => {  0 } ,
      }
    }

  fn circuit_lane_pulls_loop(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        has_f: Field, facts: BoolFacts, pulls: Field, send_sum: Field) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (pulls, send_sum) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let (is_mc, mc) = aff_as_const(prior_aff(affs_rev, nc, mid));
          match is_mc * Fields::is_zero(mc) {
            1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, pulls, send_sum) } ,
            _ => {
              let skip_ch = match (*(args)) {
                Lists::Node::Cons(a0, _r) => {
                  let (is_c0, c0) = aff_as_const(prior_aff(affs_rev, nc, a0));
                  is_c0 * (1 - Fields::is_zero(c0 - 1)) * (1 - Fields::is_zero(c0 - 2)) } ,
                _ => {  0 } ,
              };
              match skip_ch {
                1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, pulls, send_sum) } ,
                _ => {
                  match is_mc * Fields::is_zero(mc - 1) {
                    1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, pulls, send_sum + 1) } ,
                    _ => {
                      match node_is_neg_main_cur(nodes, mid) {
                        1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, pulls + 1, send_sum) } ,
                        _ => {
                          let (lite_ok, lite_ub) = match has_f {
                            1 => {  (0, 0) } ,
                            _ => {
                              let fl = build_bool_facts_lite(nodes, nc, zeros, affs_rev);
                              let (ok_l, ub_l) = node_nonneg_ub(nodes, nc, affs_rev, fl, mid, 32);
                              (ok_l * field_le_u24(send_sum + ub_l), ub_l) } ,
                          };
                          match lite_ok {
                            1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, 0, facts, pulls, send_sum + lite_ub) } ,
                            _ => {
                              let f2 = match has_f {
                                1 => {  facts } ,
                                _ => {  build_bool_facts(nodes, nc, zeros, affs_rev) } ,
                              };
                              let (ok_nn, ub) = node_nonneg_ub(nodes, nc, affs_rev, f2, mid, 32);
                              match ok_nn {
                                1 => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, 1, f2, pulls, send_sum + ub) } ,
                                _ => {  circuit_lane_pulls_loop(nodes, nc, zeros, affs_rev, rest, 1, f2, pulls + 1, send_sum) } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Unsegmented `ROM = 2` circuit width detection (`AdmissionSpec.circuitRomWidth?`).
  fn circuit_unseg_rom_loop(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        has_w: Field, cur_w: Field, has_f: Field, facts: BoolFacts) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (has_w, has_w * cur_w) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let (hdr_ok, w) = match (*(args)) {
            Lists::Node::Cons(a0, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(a1, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(_a2, r3) => {
                      let (ok0, c0) = aff_as_const(prior_aff(affs_rev, nc, a0));
                      let (ok1, wv) = aff_as_const(prior_aff(affs_rev, nc, a1));
                      let len = 3 + Lists::length(r3);
                      let ok = ok0 * ok1 * Fields::is_zero(c0 - 2) * Fields::is_zero(wv + 3 - len);
                      (ok, ok * wv) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          };
          let w_match = hdr_ok * (1 - has_w * (1 - Fields::is_zero(w - cur_w)));
          match w_match {
            0 => {  (0, 0) } ,
            _ => {
              let (is_mc, mc) = aff_as_const(prior_aff(affs_rev, nc, mid));
              match is_mc * (Fields::is_zero(mc) + Fields::is_zero(mc - 1)) {
                1 => {  (0, 0) } ,
                _ => {
                  match node_is_neg_main_cur(nodes, mid) {
                    1 => {  circuit_unseg_rom_loop(nodes, nc, zeros, affs_rev, rest, 1, w, has_f, facts) } ,
                    _ => {
                      let lite_ok = match has_f {
                        1 => {  0 } ,
                        _ => {
                          let fl = build_bool_facts_lite(nodes, nc, zeros, affs_rev);
                          let (ok_l, _ub_l) = node_nonneg_ub(nodes, nc, affs_rev, fl, mid, 32);
                          ok_l } ,
                      };
                      match lite_ok {
                        1 => {  (0, 0) } ,
                        _ => {
                          let f2 = match has_f {
                            1 => {  facts } ,
                            _ => {  build_bool_facts(nodes, nc, zeros, affs_rev) } ,
                          };
                          let (ok_nn, _ub) = node_nonneg_ub(nodes, nc, affs_rev, f2, mid, 32);
                          match ok_nn {
                            1 => {  (0, 0) } ,
                            _ => {  circuit_unseg_rom_loop(nodes, nc, zeros, affs_rev, rest, 1, w, 1, f2) } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn circuit_row_weights(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, nc, zeros, _md, lks, _k, mw, _pw, ph, _s2w) = circ;
          let wt = match (*(lks)) {
            Lists::Node::Nil => {  1 } ,
            _ => {
              let affs_rev = build_affs(nodes, (&(Lists::Node::Nil)), 0);
              let (found, w) = circuit_memseg_width(circ, affs_rev);
              match found {
                1 => {
                  let k = rom_lanes_of(w);
                  let lcount = Lists::length(lks);
                  match Fields::is_zero(lcount - (k + 2)) * Fields::is_zero(mw - (1 + k * (w + 2))) {
                    1 => {  k } ,
                    _ => {  1 } ,
                  } } ,
                _ => {
                  -- No `ph != 0` bypass (F40 Part C); conservative pull + overflow weight (`AdmissionSpec.circuitRowWeight`).
                  let (pulls, send_sum) = circuit_lane_pulls_loop(
                    nodes, nc, zeros, affs_rev, lks, 0, empty_bool_facts(), 0, 0);
                  let raw = pulls + overflow_weight_of(send_sum);
                  let w_fn = call_pull_weight(raw);
                  assert_eq!(Fields::is_zero(w_fn), 0, "vk: circuit exceeds max vectorization lanes (16)");
                  match ph {
                    0 => {
                      let (found_rom, w_rom) = circuit_unseg_rom_loop(
                        nodes, nc, zeros, affs_rev, lks, 0, 0, 0, empty_bool_facts());
                      match found_rom {
                        1 => {
                          let k = rom_lanes_of(w_rom);
                          match Fields::is_zero(Lists::length(lks) - k) * Fields::is_zero(mw - (1 + k * (w_rom + 2))) {
                            1 => {  field_max(k, w_fn) } ,
                            _ => {  w_fn } ,
                          } } ,
                        _ => {  w_fn } ,
                      } } ,
                    _ => {  w_fn } ,
                  } } ,
              } } ,
          };
          (&(Lists::Node::Cons(wt, circuit_row_weights(rest)))) } ,
      }
    }

  fn system_rom_widths(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let (found, w) = match (*(lks)) {
            Lists::Node::Nil => {  (0, 0) } ,
            _ => {
              let affs_rev = build_affs(nodes, (&(Lists::Node::Nil)), 0);
              circuit_memseg_width(circ, affs_rev) } ,
          };
          let tail = system_rom_widths(rest);
          match found {
            1 => {
              match field_in_list(tail, w) {
                1 => {  tail } ,
                _ => {  (&(Lists::Node::Cons(w, tail))) } ,
              } } ,
            _ => {  tail } ,
          } } ,
      }
    }

  -- A shard's logical rows: `weight(c) * 2^ld` summed over its active circuits,
  -- weighting `C6` vectorized `<ROM:w>` circuits by their lane count `K` so
  -- `rom.entries.length <= 2^39` holds unconditionally.
  fn shard_rows(weights: Lists::List<Field>, active: Lists::List<Field>, lds: Lists::List<UInt8::U8>) -> Field {
      match (*(weights)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(active));
          let Lists::Node::Nil = (*(lds));
          0 } ,
        Lists::Node::Cons(wt, wrest) => {
          let &Lists::Node::Cons(b, arest) = active;
          assert_eq!(b * (b - 1), 0);
          match b {
            0 => {  shard_rows(wrest, arest, lds) } ,
            _ => {
              let &Lists::Node::Cons(ld, lrest) = lds;
              assert_eq!(log_degree_ok(ld), 1);
              wt * pow2(UInt8::to_field(ld)) + shard_rows(wrest, arest, lrest) } ,
          } } ,
      }
    }

  -- The running total of a batch's weighted rows stays at most 2^39, so that
  -- the next shard's sum (each `wt * 2^ld <= 2^35`) cannot wrap the field.
  fn batch_rows(weights: Lists::List<Field>, headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>, acc: Field) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserializeV7::ShardHeaderV7::Mk(active, _cap, lds, _claims) = h;
          let rows = acc + shard_rows(weights, active, lds);
          assert_eq!(at_most_row_bound(rows), 1);
          batch_rows(weights, rest, rows) } ,
      }
    }

  -- Every circuit has fewer than 2^24 lookups (already bounded by u16 lcount in read_sys_circuit).
  fn lookups_ok(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _node_count, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let b = Goldilocks::gl_to_bytes(Lists::length(lks));
          assert_eq!(UInt8::to_field(b[3]) + UInt8::to_field(b[4]) + UInt8::to_field(b[5]) +
            UInt8::to_field(b[6]) + UInt8::to_field(b[7]), 0);
          lookups_ok(rest) } ,
      }
    }

  -- The bounds every verifier of these proofs enforces, mirroring Rust's
  -- `validate_preamble`. The weighted rows of a batch, summed over shards and
  -- active circuits (with `C6` vectorized ROM circuits weighted by `K` lanes),
  -- are at most 2^39 (`MAX_BATCH_ROWS`): the depth pass (Track A, H1) excludes
  -- memo cycles because a cycle needs `p / 2^24` rows, and `rom.entries.length <= 2^39`
  -- holds unconditionally. With every circuit below 2^24 lookups, the lookup
  -- budget `claims + sum of height * max(lookups, 1)` is below `2^63 + claims < p`.
  fn assert_batch_bounds(sys: SystemDeserializeV7::SysV7, headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      let SystemDeserializeV7::SysV7::Mk(_params, _seed, _shape, circuits, _commit, _prep_indices) = sys;
      assert_eq!(lookups_ok(circuits), 1);
      let weights = circuit_row_weights(circuits);
      let _rows = batch_rows(weights, headers, 0);
      1
    }

  fn three_limbs(args: Lists::List<UInt64::U64>) -> (UInt64::U64, UInt64::U64, UInt64::U64) {
      let Lists::Node::Cons(a, r1) = (*(args));
      let Lists::Node::Cons(b, r2) = (*(r1));
      let Lists::Node::Cons(c, r3) = (*(r2));
      let Lists::Node::Nil = (*(r3));
      (a, b, c)
    }

  fn le_step(xi: UInt8::U8, yi: UInt8::U8, rest: Field) -> Field {
      UInt8::less_than(xi, yi) + Fields::is_zero(UInt8::to_field(xi) - UInt8::to_field(yi)) * rest
    }

  fn bytes8_le(x: [UInt8::U8; 8], y: [UInt8::U8; 8]) -> Field {
      le_step(x[7], y[7], le_step(x[6], y[6], le_step(x[5], y[5],
        le_step(x[4], y[4], le_step(x[3], y[3], le_step(x[2], y[2],
          le_step(x[1], y[1], le_step(x[0], y[0], 1))))))))
    }

  fn assert_closure_pairs_n(ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, prev_w: Field, prev_b: Field, count: Field) -> Field {
      match (*(ms)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(pull, rest1) => {
          assert_eq!(UInt32::less_than_fields(count, 65536), 1);
          let Lists::Node::Cons(push, rest) = (*(rest1));
          let ProofDeserializeV7::BatchMessageV7::Mk(pargs, pmult) = pull;
          let ProofDeserializeV7::BatchMessageV7::Mk(qargs, qmult) = push;
          assert_eq!(Goldilocks::gl_lt_p(pmult), 1);
          assert_eq!(Goldilocks::gl_lt_p(qmult), 1);
          assert_eq!(Goldilocks::gl_add(Goldilocks::gl_val(pmult), 1), 0);
          assert_eq!(Goldilocks::gl_val(qmult), 1);
          let (pc, pw, pa) = three_limbs(pargs);
          let (qc, qw, qb) = three_limbs(qargs);
          assert_eq!(Goldilocks::gl_lt_p(pc), 1);
          assert_eq!(Goldilocks::gl_lt_p(pw), 1);
          assert_eq!(Goldilocks::gl_lt_p(pa), 1);
          assert_eq!(Goldilocks::gl_lt_p(qc), 1);
          assert_eq!(Goldilocks::gl_lt_p(qw), 1);
          assert_eq!(Goldilocks::gl_lt_p(qb), 1);
          assert_eq!(Goldilocks::gl_val(pc), 16);
          assert_eq!(Goldilocks::gl_val(qc), 16);
          let w = Goldilocks::gl_val(pw);
          assert_eq!(Goldilocks::gl_val(qw), w);
          let b = Goldilocks::gl_val(qb);
          -- Strict `a < b`: reject empty `a == b` no-op intervals.
          assert_eq!(bytes8_le(qb, pa), 0);

          let same_w = Fields::is_zero(w - prev_w);
          let w_up = 1 - bytes8_le(pw, Goldilocks::gl_to_bytes(prev_w));
          assert_eq!(
            w_up + same_w * bytes8_le(Goldilocks::gl_to_bytes(prev_b), pa), 1);
          assert_closure_pairs_n(rest, w, b, count + 1) } ,
      }
    }

  fn assert_closure_pairs(ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, prev_w: Field, prev_b: Field) -> Field {
      assert_closure_pairs_n(ms, prev_w, prev_b, 0)
    }

  fn assert_closure_widths_loop(ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, rom_widths: Lists::List<Field>, pairs: Field) -> Field {
      match (*(ms)) {
        Lists::Node::Nil => {  pairs } ,
        Lists::Node::Cons(pull, rest1) => {
          let Lists::Node::Cons(_push, rest) = (*(rest1));
          let ProofDeserializeV7::BatchMessageV7::Mk(pargs, _pmult) = pull;
          let (_pc, pw, _pa) = three_limbs(pargs);
          assert_eq!(field_in_list(rom_widths, Goldilocks::gl_val(pw)), 1);
          assert_closure_widths_loop(rest, rom_widths, pairs + 1) } ,
      }
    }

  fn assert_closure_widths_ok(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        ms: Lists::List<ProofDeserializeV7::BatchMessageV7>) -> Field {
      let rom_widths = system_rom_widths(circuits);
      let pairs = assert_closure_widths_loop(ms, rom_widths, 0);
      let max_pairs = Lists::length(headers) * Lists::length(rom_widths);
      assert_eq!(UInt32::less_than_fields(pairs, max_pairs + 1), 1);
      1
    }

  -- Bottom-up O(n log n) pass marking nodes that transitively reference any `Main` column (`src == 1`).
  fn build_refs_main(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, acc: Lists::List<Field>, idx: Field) -> Lists::List<Field> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let r = match nd {
            SystemDeserializeV7::SysNodeV7::Var(src, _off, _idx) => {  Fields::is_zero(src - 1) } ,
            SystemDeserializeV7::SysNodeV7::Add(a, b) => {
              1 - (1 - VkDigestV7::prior(acc, idx, a)) * (1 - VkDigestV7::prior(acc, idx, b)) } ,
            SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
              1 - (1 - VkDigestV7::prior(acc, idx, a)) * (1 - VkDigestV7::prior(acc, idx, b)) } ,
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              1 - (1 - VkDigestV7::prior(acc, idx, a)) * (1 - VkDigestV7::prior(acc, idx, b)) } ,
            SystemDeserializeV7::SysNodeV7::Neg(a) => {  VkDigestV7::prior(acc, idx, a) } ,
            _ => {  0 } ,
          };
          build_refs_main(rest, (&(Lists::Node::Cons(r, acc))), idx + 1) } ,
      }
    }

  fn args_ref_main(refs_rev: Lists::List<Field>, nc: Field, args: Lists::List<Field>) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(a, rest) => {
          match VkDigestV7::prior(refs_rev, nc, a) {
            1 => {  1 } ,
            _ => {  args_ref_main(refs_rev, nc, rest) } ,
          } } ,
      }
    }

  fn lookups_ref_main_arg(refs_rev: Lists::List<Field>, nc: Field, lks: Lists::List<SystemDeserializeV7::SysLookupV7>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(_mid, args) = lk;
          match args_ref_main(refs_rev, nc, args) {
            1 => {  1 } ,
            _ => {  lookups_ref_main_arg(refs_rev, nc, rest) } ,
          } } ,
      }
    }

  -- Check forbidden `MEMSEG = 16` lookups on a non-canonical circuit (`AdmissionSpec.circuitHasForbiddenMemseg`):
  -- `check_dyn == 0`: explicit `Const(16)` or empty `args` only (`circuitHasExplicitForbiddenMemseg`).
  -- `check_dyn == 1`: also reject any dynamic `args[0]` not statically proven `< 16`.
  fn circuit_forbidden_memseg_loop(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>, check_dyn: Field,
        has_f: Field, facts: BoolFacts) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let (is_mc, mc) = aff_as_const(prior_aff(affs_rev, nc, mid));
          match is_mc * Fields::is_zero(mc) {
            1 => {  circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, rest, check_dyn, has_f, facts) } ,
            _ => {
              match (*(args)) {
                Lists::Node::Nil => {  1 } ,
                Lists::Node::Cons(a0, _r) => {
                  let (is_c0, c0) = aff_as_const(prior_aff(affs_rev, nc, a0));
                  match is_c0 {
                    1 => {
                      match Fields::is_zero(c0 - 16) {
                        1 => {  1 } ,
                        _ => {  circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, rest, check_dyn, has_f, facts) } ,
                      } } ,
                    _ => {
                      match check_dyn {
                        0 => {  circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, rest, check_dyn, has_f, facts) } ,
                        _ => {
                          let f2 = match has_f {
                            1 => {  facts } ,
                            _ => {  build_bool_facts(nodes, nc, zeros, affs_rev) } ,
                          };
                          let (ok_ch, ub_ch) = node_nonneg_ub(nodes, nc, affs_rev, f2, a0, 32);
                          match ok_ch * field_lt_16(ub_ch) {
                            1 => {  circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, rest, check_dyn, 1, f2) } ,
                            _ => {  1 } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn sys_has_canon_rom(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let hit = match (*(lks)) {
            Lists::Node::Nil => {  0 } ,
            _ => {
              let affs_rev = build_affs(nodes, (&(Lists::Node::Nil)), 0);
              let (found, _w) = circuit_memseg_width(circ, affs_rev);
              found } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  sys_has_canon_rom(rest) } ,
          } } ,
      }
    }

  fn sys_has_forbidden_memseg_loop(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>, check_dyn: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, nc, zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let bad = match (*(lks)) {
            Lists::Node::Nil => {  0 } ,
            _ => {
              let affs_rev = build_affs(nodes, (&(Lists::Node::Nil)), 0);
              let (is_canon, _w) = circuit_memseg_width(circ, affs_rev);
              match is_canon {
                1 => {  0 } ,
                _ => {  circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, lks, check_dyn, 0, empty_bool_facts()) } ,
              } } ,
          };
          match bad {
            1 => {  1 } ,
            _ => {  sys_has_forbidden_memseg_loop(rest, check_dyn) } ,
          } } ,
      }
    }

  -- Unconditional forbidden non-canonical `MEMSEG = 16` gate (`AdmissionSpec.systemHasForbiddenMemseg`, F58 + F59).
  fn assert_no_forbidden_memseg(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Field {
      let has_canon = sys_has_canon_rom(circuits);
      assert_eq!(sys_has_forbidden_memseg_loop(circuits, has_canon), 0,
        "vk: forbidden non-canonical MEMSEG = 16 lookup");
      1
    }

  fn circuit_unseg_rom_lks_loop(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        has_f: Field, facts: BoolFacts, rom_send_sum: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          match (*(args)) {
            Lists::Node::Nil => {  1 } ,
            Lists::Node::Cons(a0, _r) => {
              let (is_mc, mc) = aff_as_const(prior_aff(affs_rev, nc, mid));
              match is_mc * Fields::is_zero(mc) {
                1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, rom_send_sum) } ,
                _ => {
                  let ch_aff = prior_aff(affs_rev, nc, a0);
                  let (is_c0, c0) = aff_as_const(ch_aff);
                  match is_c0 * (1 - Fields::is_zero(c0 - 2)) {
                    1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, rom_send_sum) } ,
                    _ => {
                      match is_mc * Fields::is_zero(mc - 1) {
                        1 => {
                          let s1 = rom_send_sum + 1;
                          match field_le_u24(s1) {
                            1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, has_f, facts, s1) } ,
                            _ => {  1 } ,
                          } } ,
                        _ => {
                          let (lite_ok, lite_s1) = match (1 - has_f) * is_c0 {
                            1 => {
                              let fl = build_bool_facts_lite(nodes, nc, zeros, affs_rev);
                              let (ok_l, ub_l) = node_nonneg_ub(nodes, nc, affs_rev, fl, mid, 32);
                              let s1_l = rom_send_sum + ub_l;
                              (ok_l * field_le_u24(s1_l), s1_l) } ,
                            _ => {  (0, 0) } ,
                          };
                          match lite_ok {
                            1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, 0, facts, lite_s1) } ,
                            _ => {
                              let f2 = match has_f {
                                1 => {  facts } ,
                                _ => {  build_bool_facts(nodes, nc, zeros, affs_rev) } ,
                              };
                              -- Honest function-group receive has dynamic `args[0] = Σ sel_i ∈ {0, 1} != 2`.
                              let ch_is_bool = match is_c0 {
                                1 => {  0 } ,
                                _ => {
                                  match ch_aff {
                                    OptAff::Some(cc, ct) => {
                                      let (ok_b, ub_b) = aff_nonneg_ub(f2, cc, ct);
                                      ok_b * (Fields::is_zero(ub_b) + Fields::is_zero(ub_b - 1)) } ,
                                    _ => {  0 } ,
                                  } } ,
                              };
                              match ch_is_bool {
                                1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, 1, f2, rom_send_sum) } ,
                                _ => {
                                  let (ok_nn, ub) = node_nonneg_ub(nodes, nc, affs_rev, f2, mid, 32);
                                  let s1 = rom_send_sum + ub;
                                  match ok_nn * field_le_u24(s1) {
                                    1 => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, rest, 1, f2, s1) } ,
                                    _ => {  1 } ,
                                  } } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- True (1) iff `circ` is an unsegmented ROM / witness-valued fixed-address circuit
  -- (sound only for 1 shard), matching `AdmissionSpec.circuitHasUnsegmentedRomPull`.
  fn circuit_has_unsegmented_rom(circ: SystemDeserializeV7::SysCircuitV7) -> Field {
      let SystemDeserializeV7::SysCircuitV7::Mk(nodes, nc, zeros, _md, lks, _k, _mw, _pw, ph, _s2w) = circ;
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        _ => {
          let affs_rev = build_affs(nodes, (&(Lists::Node::Nil)), 0);
          let (is_canon, _w) = circuit_memseg_width(circ, affs_rev);
          match is_canon {
            1 => {  0 } ,
            _ => {
              let prep_main = match ph {
                0 => {  0 } ,
                _ => {
                  let refs_rev = build_refs_main(nodes, (&(Lists::Node::Nil)), 0);
                  lookups_ref_main_arg(refs_rev, nc, lks) } ,
              };
              match prep_main {
                1 => {  1 } ,
                _ => {
                  match circuit_forbidden_memseg_loop(nodes, nc, zeros, affs_rev, lks, 1, 0, empty_bool_facts()) {
                    1 => {  1 } ,
                    _ => {  circuit_unseg_rom_lks_loop(nodes, nc, zeros, affs_rev, lks, 0, empty_bool_facts(), 0) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn sys_has_unsegmented_rom(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          match circuit_has_unsegmented_rom(circ) {
            1 => {  1 } ,
            _ => {  sys_has_unsegmented_rom(rest) } ,
          } } ,
      }
    }

  -- Any system containing an unsegmented ROM / witness-valued fixed-address circuit
  -- is restricted to a single shard (`headers.len == 1`).
  fn assert_unsegmented_rom_shards_ok(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      match Fields::is_zero(Lists::length(headers) - 1) {
        1 => {  1 } ,
        _ => {
          assert_eq!(sys_has_unsegmented_rom(circuits), 0,
            "batch: multi-shard batch not allowed for unsegmented ROM circuit");
          1 } ,
      }
    }
}
⟧

end MultiStark.V7

import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` ROM & Batch Bounds Admission (`RomAdmissionV7`)

Pure-Field ROM / `MEMSEG` closure admission and weighted `MAX_BATCH_ROWS = 2^39`
bounds for Protocol `v7` (`SystemDeserializeV7::SysV7`, `ProofDeserializeV7::ShardHeaderV7`,
`ProofDeserializeV7::BatchMessageV7`). Enables `MultiStark::ix_aggr_v7` to recursively
verify both leaf programs and its own segmented `<ROM:w>` circuits across multi-shard batches.

## Algorithmic Architecture (`O(N)` / `O(N log N)` — Zero `O(N^2)` Pair-List Blowup)
1. **Single-pass circuit admission (`assert_system_rom_admission`)**: fuses batch row
   weights, forbidden `MEMSEG = 16` admission, canonical ROM width extraction, and
   multi-shard unsegmented-ROM rejection into ONE pass per circuit and ONE loop over
   its lookups, computing `AffTree8` once and caching `BoolFacts` (lite/full) at most once.
2. **O(1)-depth `AppendTree8<&OptAff>` (`VkDigestV7::AppendTree8`)**: replaces linked-list
   `aff_lookup_jumps` / `aff_drop_power` with direct depth-<=5 octal lookup over `<ROM:8>`.
3. **Per-column indexed `ColMap` (depth-3 `Small` for `mw <= 512`, depth-5 `Large` for
   `mw <= 65536`)** with **unified `(gid, val)` tag disjointness**:
   - Eliminates `pair_in_list`, `add_clique_pairs`, `lift_tags_inner`, `zwo_step_inner`,
     and eager `lift_le_sums` completely (`O(N)` linear installation instead of `O(N^2)`/`O(N^3)`).
   - Direct pairs, cliques (`1 - Σ b_i = 0`, `s - Σ b_i = 0`, uniform `mbool`s), `excls`,
     `m_excls`, and `TagEq` constraints all compile to linear `(gid, val)` tags per column:
     two columns `a, b` with `(gid, v1)` and `(gid, v2)` (`v1 != v2`) satisfy `a * b = 0`.
   - `zwo` dominance `(1 - s) * c = 0` is stored as per-column `parents[c]` and queried via
     bounded ancestor walk (depth <= 6), eliminating `O(Z^3)` `zwo_close` transitive closure.
   - `O(k)` `gid`-bucket tight upper bound over `clique_gids` proves dynamic channel tags
     `< 16` (and `<= 1`) in a single linear pass, with full `build_cliques` fallback. -/

namespace MultiStark.V7

set_option maxRecDepth 32768 in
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
  enum RawPair { Mk(AffNode, AffNode) }
  enum MboolEntry { Mk(Lists::List<AffTerm>, Field) }
  enum ColList { Mk(Lists::List<Field>) }
  enum ColListPair { Mk(Lists::List<Field>, Lists::List<Field>) }
  enum Clique { Mk(Lists::List<Field>, Field) }
  enum Bucket { Mk(Field, Lists::List<Field>) }

  -- Per-column indexed boolean/dominance/disjointness facts:
  -- `(is_zvar, is_vbool, zwo_parents, col_tags: List<(gid, val)>, col_le_sums, gated_vbools)`
  enum ColFacts {
      Mk(Field, Field, Lists::List<Field>, Lists::List<FieldPair>, Lists::List<ColList>, Lists::List<Field>)
    }

  type CF0 = VkDigestV7::Arr8<&ColFacts>;
  type CF1 = VkDigestV7::Arr8<CF0>;
  type CF2 = VkDigestV7::Arr8<CF1>;
  type CF3 = VkDigestV7::Arr8<CF2>;
  type CF4 = VkDigestV7::Arr8<CF3>;

  -- Adaptive sparse 8-ary column map: depth 3 (`mw <= 512`) or depth 5+1 (`mw <= 65536`).
  enum ColMap {
      Small(CF2),
      Large(CF4, CF4)
    }

  type BM0 = VkDigestV7::Arr8<Field>;
  type BM1 = VkDigestV7::Arr8<BM0>;
  type BM2 = VkDigestV7::Arr8<BM1>;
  type BM3 = VkDigestV7::Arr8<BM2>;
  type BM4 = VkDigestV7::Arr8<BM3>;

  enum BucketMap {
      Small(BM2),
      Large(BM4, BM4)
    }

  -- `(col_map, zaffs, mbools, clique_gids, mw, gate_vars, mbool_entries)`
  enum BoolFacts {
      Mk(ColMap, Lists::List<ZwoAff>, Lists::List<AffNode>, Lists::List<Field>, Field, Lists::List<Field>, Lists::List<MboolEntry>)
    }

  enum GatedEntry { Mk(Field, BoolFacts) }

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

  inline fn field_le_256(x: Field) -> Field {
      UInt32::less_than_fields(x, 257)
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

  inline fn add_field_uniq(xs: Lists::List<Field>, x: Field) -> Lists::List<Field> {
      match field_in_list(xs, x) {
        1 => {  xs } ,
        _ => {  (&(Lists::Node::Cons(x, xs))) } ,
      }
    }

  fn tag_in_list(ts: Lists::List<FieldPair>, gid: Field, val: Field) -> Field {
      match (*(ts)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(g, v) = p;
          match Fields::is_zero(g - gid) * Fields::is_zero(v - val) {
            1 => {  1 } ,
            _ => {  tag_in_list(rest, gid, val) } ,
          } } ,
      }
    }

  -- Adaptive sparse 8-ary `ColMap` operations (`O(1)` depth <= 3 for `mw <= 512`, <= 5 for `u16`).
  fn col_map_empty(mw: Field) -> ColMap {
      let cf: &ColFacts = &(ColFacts::Mk(0, 0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil))));
      let e0 = VkDigestV7::arr8_fill(cf);
      let e1 = VkDigestV7::arr8_fill(e0);
      let e2 = VkDigestV7::arr8_fill(e1);
      match UInt32::less_than_fields(mw, 513) {
        1 => { ColMap::Small(e2) } ,
        _ => {
          let e3 = VkDigestV7::arr8_fill(e2);
          let e4 = VkDigestV7::arr8_fill(e3);
          ColMap::Large(e4, e4) } ,
      }
    }

  fn col_get(cm: ColMap, col: Field) -> &ColFacts {
      let (d0, d1, d2, d3, d4, d5) = VkDigestV7::u16_to_octal(col);
      match cm {
        ColMap::Small(c2) => {
          VkDigestV7::get8(VkDigestV7::get8(VkDigestV7::get8(c2, d2), d1), d0) } ,
        ColMap::Large(h0, h1) => {
          let r4 = match d5 { 0 => { h0 } , _ => { h1 } };
          let r3 = VkDigestV7::get8(r4, d4);
          let r2 = VkDigestV7::get8(r3, d3);
          let r1 = VkDigestV7::get8(r2, d2);
          let r0 = VkDigestV7::get8(r1, d1);
          VkDigestV7::get8(r0, d0) } ,
      }
    }

  fn col_set(cm: ColMap, col: Field, cf: &ColFacts) -> ColMap {
      let (d0, d1, d2, d3, d4, d5) = VkDigestV7::u16_to_octal(col);
      match cm {
        ColMap::Small(c2) => {
          let c1 = VkDigestV7::get8(c2, d2);
          let c0 = VkDigestV7::get8(c1, d1);
          let nc0 = VkDigestV7::set8(c0, d0, cf);
          let nc1 = VkDigestV7::set8(c1, d1, nc0);
          ColMap::Small(VkDigestV7::set8(c2, d2, nc1)) } ,
        ColMap::Large(h0, h1) => {
          let r4 = match d5 { 0 => { h0 } , _ => { h1 } };
          let r3 = VkDigestV7::get8(r4, d4);
          let r2 = VkDigestV7::get8(r3, d3);
          let r1 = VkDigestV7::get8(r2, d2);
          let r0 = VkDigestV7::get8(r1, d1);
          let nr0 = VkDigestV7::set8(r0, d0, cf);
          let nr1 = VkDigestV7::set8(r1, d1, nr0);
          let nr2 = VkDigestV7::set8(r2, d2, nr1);
          let nr3 = VkDigestV7::set8(r3, d3, nr2);
          let nr4 = VkDigestV7::set8(r4, d4, nr3);
          match d5 {
            0 => { ColMap::Large(nr4, h1) } ,
            _ => { ColMap::Large(h0, nr4) } ,
          } } ,
      }
    }

  inline fn cm_is_zvar(cm: ColMap, col: Field) -> Field {
      let ColFacts::Mk(zv, _vb, _ps, _ts, _ls, _gvs) = *(col_get(cm, col));
      zv
    }

  inline fn cm_is_vbool(cm: ColMap, col: Field) -> Field {
      let ColFacts::Mk(_zv, vb, _ps, _ts, _ls, _gvs) = *(col_get(cm, col));
      vb
    }

  inline fn cm_get_gvs(cm: ColMap, col: Field) -> Lists::List<Field> {
      let ColFacts::Mk(_zv, _vb, _ps, _ts, _ls, gvs) = *(col_get(cm, col));
      gvs
    }

  fn cm_mark_zvar(cm: ColMap, col: Field) -> ColMap {
      let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
      match zv {
        1 => { cm } ,
        _ => { col_set(cm, col, &(ColFacts::Mk(1, vb, ps, ts, ls, gvs))) } ,
      }
    }

  fn cm_mark_vbool(cm: ColMap, col: Field) -> ColMap {
      let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
      match vb {
        1 => { cm } ,
        _ => { col_set(cm, col, &(ColFacts::Mk(zv, 1, ps, ts, ls, gvs))) } ,
      }
    }

  fn cm_add_parent(cm: ColMap, col: Field, parent: Field) -> ColMap {
      match Fields::is_zero(col - parent) {
        1 => { cm } ,
        _ => {
          let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
          match field_in_list(ps, parent) {
            1 => { cm } ,
            _ => { col_set(cm, col, &(ColFacts::Mk(zv, vb, (&(Lists::Node::Cons(parent, ps))), ts, ls, gvs))) } ,
          } } ,
      }
    }

  fn cm_add_tag(cm: ColMap, col: Field, gid: Field, val: Field) -> ColMap {
      let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
      match tag_in_list(ts, gid, val) {
        1 => { cm } ,
        _ => { col_set(cm, col, &(ColFacts::Mk(zv, vb, ps, (&(Lists::Node::Cons(FieldPair::Mk(gid, val), ts))), ls, gvs))) } ,
      }
    }

  fn cm_add_le_sum(cm: ColMap, col: Field, cols: Lists::List<Field>) -> ColMap {
      let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
      col_set(cm, col, &(ColFacts::Mk(zv, vb, ps, ts, (&(Lists::Node::Cons(ColList::Mk(cols), ls))), gvs)))
    }

  fn cm_add_gv(cm: ColMap, col: Field, gv: Field) -> ColMap {
      let ColFacts::Mk(zv, vb, ps, ts, ls, gvs) = *(col_get(cm, col));
      match field_in_list(gvs, gv) {
        1 => { cm } ,
        _ => { col_set(cm, col, &(ColFacts::Mk(zv, vb, ps, ts, ls, (&(Lists::Node::Cons(gv, gvs)))))) } ,
      }
    }

  fn all_lt_mw(xs: Lists::List<Field>, mw: Field) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => { 1 } ,
        Lists::Node::Cons(x, rest) => {
          match UInt32::less_than_fields(x, mw) {
            1 => { all_lt_mw(rest, mw) } ,
            _ => { 0 } ,
          } } ,
      }
    }

  fn cm_all_vbool(cm: ColMap, xs: Lists::List<Field>) -> Field {
      match (*(xs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(x, rest) => {
          match cm_is_vbool(cm, x) {
            1 => {  cm_all_vbool(cm, rest) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  -- Sparse 8-ary `BucketMap` for `O(k)` clique-bucket upper bounds (column-indexed `val < mw`).
  fn bucket_map_empty(mw: Field) -> BucketMap {
      let e0 = VkDigestV7::arr8_fill(0);
      let e1 = VkDigestV7::arr8_fill(e0);
      let e2 = VkDigestV7::arr8_fill(e1);
      match UInt32::less_than_fields(mw, 513) {
        1 => { BucketMap::Small(e2) } ,
        _ => {
          let e3 = VkDigestV7::arr8_fill(e2);
          let e4 = VkDigestV7::arr8_fill(e3);
          BucketMap::Large(e4, e4) } ,
      }
    }

  fn bucket_map_add(bm: BucketMap, key: Field, delta: Field) -> (BucketMap, Field) {
      let (d0, d1, d2, d3, d4, d5) = VkDigestV7::u16_to_octal(key);
      match bm {
        BucketMap::Small(c2) => {
          let c1 = VkDigestV7::get8(c2, d2);
          let c0 = VkDigestV7::get8(c1, d1);
          let nv = VkDigestV7::get8(c0, d0) + delta;
          let nc0 = VkDigestV7::set8(c0, d0, nv);
          let nc1 = VkDigestV7::set8(c1, d1, nc0);
          (BucketMap::Small(VkDigestV7::set8(c2, d2, nc1)), nv) } ,
        BucketMap::Large(h0, h1) => {
          let r4 = match d5 { 0 => { h0 } , _ => { h1 } };
          let r3 = VkDigestV7::get8(r4, d4);
          let r2 = VkDigestV7::get8(r3, d3);
          let r1 = VkDigestV7::get8(r2, d2);
          let r0 = VkDigestV7::get8(r1, d1);
          let nv = VkDigestV7::get8(r0, d0) + delta;
          let nr0 = VkDigestV7::set8(r0, d0, nv);
          let nr1 = VkDigestV7::set8(r1, d1, nr0);
          let nr2 = VkDigestV7::set8(r2, d2, nr1);
          let nr3 = VkDigestV7::set8(r3, d3, nr2);
          let nr4 = VkDigestV7::set8(r4, d4, nr3);
          let nbm = match d5 {
            0 => { BucketMap::Large(nr4, h1) } ,
            _ => { BucketMap::Large(h0, nr4) } ,
          };
          (nbm, nv) } ,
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

  inline fn prior_aff(affs: &VkDigestV7::AppendTree8<&OptAff>, child: Field) -> OptAff {
      *(VkDigestV7::tree8_get(affs, child))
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

  -- Bottom-up O(n) affine normal-form table over `VkDigestV7::AppendTree8<&OptAff>`.
  fn build_affs(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        acc: &VkDigestV7::AppendTree8<&OptAff>, none_ref: &OptAff)
        -> &VkDigestV7::AppendTree8<&OptAff> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let cur_ref = match nd {
            SystemDeserializeV7::SysNodeV7::Const(c) => {
              &(OptAff::Some(c, (&(Lists::Node::Nil)))) } ,
            SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
              match Fields::is_zero(src - 1) * Fields::is_zero(off) {
                1 => {  &(OptAff::Some(0, (&(Lists::Node::Cons(AffTerm::Mk(col, 1), (&(Lists::Node::Nil))))))) } ,
                _ => {  none_ref } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Neg(a) => {
              match prior_aff(acc, a) {
                OptAff::Some(ca, ta) => {  &(OptAff::Some(0 - ca, aff_terms_scale(ta, 0 - 1))) } ,
                _ => {  none_ref } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Add(a, b) => {
              match prior_aff(acc, a) {
                OptAff::Some(ca, ta) => {
                  match prior_aff(acc, b) {
                    OptAff::Some(cb, tb) => {
                      let (ok, ts) = aff_terms_add(ta, tb, 256);
                      match ok {
                        1 => {  &(OptAff::Some(ca + cb, ts)) } ,
                        _ => {  none_ref } ,
                      } } ,
                    _ => {  none_ref } ,
                  } } ,
                _ => {  none_ref } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
              match prior_aff(acc, a) {
                OptAff::Some(ca, ta) => {
                  match prior_aff(acc, b) {
                    OptAff::Some(cb, tb) => {
                      let (ok, ts) = aff_terms_add(ta, aff_terms_scale(tb, 0 - 1), 256);
                      match ok {
                        1 => {  &(OptAff::Some(ca - cb, ts)) } ,
                        _ => {  none_ref } ,
                      } } ,
                    _ => {  none_ref } ,
                  } } ,
                _ => {  none_ref } ,
              } } ,
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              let oa = prior_aff(acc, a);
              let ob = prior_aff(acc, b);
              let (is_ca, ca) = aff_as_const(oa);
              match is_ca {
                1 => {
                  match ob {
                    OptAff::Some(cb, tb) => {  &(OptAff::Some(ca * cb, aff_terms_scale(tb, ca))) } ,
                    _ => {  none_ref } ,
                  } } ,
                _ => {
                  let (is_cb, cb) = aff_as_const(ob);
                  match is_cb {
                    1 => {
                      match oa {
                        OptAff::Some(ca2, ta) => {  &(OptAff::Some(ca2 * cb, aff_terms_scale(ta, cb))) } ,
                        _ => {  none_ref } ,
                      } } ,
                    _ => {  none_ref } ,
                  } } ,
              } } ,
            _ => {  none_ref } ,
          };
          build_affs(rest, VkDigestV7::tree8_push(acc, cur_ref, none_ref), none_ref) } ,
      }
    }

  inline fn node_is_const_eq(affs: &VkDigestV7::AppendTree8<&OptAff>, id: Field, target: Field) -> Field {
      let (is_c, c) = aff_as_const(prior_aff(affs, id));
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

  fn find_memseg_cand_w(affs: &VkDigestV7::AppendTree8<&OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>) -> (Field, Field) {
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
                          let (ok0, c0) = aff_as_const(prior_aff(affs, a0));
                          let (ok1, w) = aff_as_const(prior_aff(affs, a1));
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
            _ => {  find_memseg_cand_w(affs, rest) } ,
          } } ,
      }
    }

  fn rom_payload_match(affs: &VkDigestV7::AppendTree8<&OptAff>,
        args: Lists::List<Field>, col: Field, rem: Field) -> Field {
      match rem {
        0 => {
          match (*(args)) {
            Lists::Node::Nil => {  1 } ,
            _ => {  0 } ,
          } } ,
        _ => {
          match (*(args)) {
            Lists::Node::Cons(a, rest) => {
              match aff_is_main_plus_const(prior_aff(affs, a), col, 0) {
                1 => {  rom_payload_match(affs, rest, col + 1, rem - 1) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn has_lookup_rom_pull(affs: &VkDigestV7::AppendTree8<&OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        count_col: Field, w: Field, base_col: Field, addr_off: Field, payload_col: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let hit = match aff_is_neg_main(prior_aff(affs, mid), count_col) {
            1 => {
              match (*(args)) {
                Lists::Node::Cons(a0, r1) => {
                  match (*(r1)) {
                    Lists::Node::Cons(a1, r2) => {
                      match (*(r2)) {
                        Lists::Node::Cons(a2, r3) => {
                          let ok = node_is_const_eq(affs, a0, 2)
                                 * node_is_const_eq(affs, a1, w)
                                 * aff_is_main_plus_const(prior_aff(affs, a2), base_col, addr_off);
                          match ok {
                            1 => {  rom_payload_match(affs, r3, payload_col, w) } ,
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
            _ => {  has_lookup_rom_pull(affs, rest, count_col, w, base_col, addr_off, payload_col) } ,
          } } ,
      }
    }

  -- `is_pull == 0`: push `+active`, `[16, w, addr_col]`.
  -- `is_pull == 1`: pull `-active`, `[16, w, addr_col + 1]` (if `lanes == 1`) or `[16, w, base + sum active_l]`.
  fn has_lookup_memseg(affs: &VkDigestV7::AppendTree8<&OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        is_pull: Field, active_col: Field, w: Field, addr_col: Field, stride: Field, lanes: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let m_ok = match is_pull {
            0 => {  aff_is_main_plus_const(prior_aff(affs, mid), active_col, 0) } ,
            _ => {  aff_is_neg_main(prior_aff(affs, mid), active_col) } ,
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
                                0 => {  aff_is_main_plus_const(prior_aff(affs, a2), addr_col, 0) } ,
                                _ => {
                                  match lanes {
                                    1 => {  aff_is_main_plus_const(prior_aff(affs, a2), addr_col, 1) } ,
                                    _ => {  aff_is_base_plus_actives(prior_aff(affs, a2), stride, lanes) } ,
                                  } } ,
                              };
                              node_is_const_eq(affs, a0, 16) * node_is_const_eq(affs, a1, w) * a2_ok } ,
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
            _ => {  has_lookup_memseg(affs, rest, is_pull, active_col, w, addr_col, stride, lanes) } ,
          } } ,
      }
    }

  fn check_vec_rom_lookups(affs: &VkDigestV7::AppendTree8<&OptAff>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        w: Field, stride: Field, l: Field, lanes: Field) -> Field {
      match Fields::is_zero(l - lanes) {
        1 => {  1 } ,
        _ => {
          let c_col = 1 + l * stride;
          let p_col = 1 + l * stride + 2;
          match has_lookup_rom_pull(affs, lks, c_col, w, 0, l, p_col) {
            1 => {  check_vec_rom_lookups(affs, lks, w, stride, l + 1, lanes) } ,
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
        affs: &VkDigestV7::AppendTree8<&OptAff>, id: Field, addr_col: Field, step: Field) -> Field {
      let id2 = match Lists::lookup(nodes, id) {
        SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
        _ => {  id } ,
      };
      match Lists::lookup(nodes, id2) {
        SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
          let c1 = match Lists::lookup(nodes, a) {
            SystemDeserializeV7::SysNodeV7::Sub(x, y) => {
              node_is_main_next_col(nodes, x, addr_col)
                * aff_is_main_plus_const(prior_aff(affs, y), addr_col, 0)
                * node_is_const_eq(affs, b, step) } ,
            _ => {  0 } ,
          };
          match c1 {
            1 => {  1 } ,
            _ => {
              let c2 = node_is_main_next_col(nodes, a, addr_col)
                * aff_is_main_plus_const(prior_aff(affs, b), addr_col, step);
              match c2 {
                1 => {  1 } ,
                _ => {
                  aff_is_main_plus_const(prior_aff(affs, a), addr_col, step)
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

  fn has_zero_rom_eq_0(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>,
        zeros: Lists::List<Field>, c1: Field, c2: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(z, rest) => {
          let z2 = match Lists::lookup(nodes, z) {
            SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
            _ => {  z } ,
          };
          let hit = match Lists::lookup(nodes, z2) {
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              let oa = prior_aff(affs, a);
              let ob = prior_aff(affs, b);
              let p1 = aff_is_var_up_to_sign(oa, c1) * aff_is_one_minus_var_up_to_sign(ob, c2);
              let p2 = aff_is_var_up_to_sign(ob, c1) * aff_is_one_minus_var_up_to_sign(oa, c2);
              1 - (1 - p1) * (1 - p2) } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq_0(nodes, affs, rest, c1, c2) } ,
          } } ,
      }
    }

  fn has_zero_rom_eq_1(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>,
        zeros: Lists::List<Field>, c1: Field, c2: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(z, rest) => {
          let z2 = match Lists::lookup(nodes, z) {
            SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
            _ => {  z } ,
          };
          let hit = match Lists::lookup(nodes, z2) {
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              let p1 = node_is_trans_and_next(nodes, a, c1) * aff_is_one_minus_var_up_to_sign(prior_aff(affs, b), c2);
              let p2 = node_is_trans_and_next(nodes, b, c1) * aff_is_one_minus_var_up_to_sign(prior_aff(affs, a), c2);
              1 - (1 - p1) * (1 - p2) } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq_1(nodes, affs, rest, c1, c2) } ,
          } } ,
      }
    }

  fn has_zero_rom_eq_2(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>,
        zeros: Lists::List<Field>, c1: Field, c2: Field, k: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(z, rest) => {
          let z2 = match Lists::lookup(nodes, z) {
            SystemDeserializeV7::SysNodeV7::Neg(inner) => {  inner } ,
            _ => {  z } ,
          };
          let hit = match Lists::lookup(nodes, z2) {
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              let p1 = node_is_trans_and_next(nodes, a, c1) * node_is_addr_step(nodes, affs, b, c2, k);
              let p2 = node_is_trans_and_next(nodes, b, c1) * node_is_addr_step(nodes, affs, a, c2, k);
              1 - (1 - p1) * (1 - p2) } ,
            _ => {  0 } ,
          };
          match hit {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq_2(nodes, affs, rest, c1, c2, k) } ,
          } } ,
      }
    }

  fn check_vec_rom_zeros(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>,
        zeros: Lists::List<Field>, stride: Field, l: Field, lanes: Field) -> Field {
      match Fields::is_zero(l - lanes) {
        1 => {  1 } ,
        _ => {
          let c_col = 1 + l * stride;
          let a_col = 2 + l * stride;
          let ok_lane = has_zero_rom_eq_0(nodes, affs, zeros, a_col, a_col)
                      * has_zero_rom_eq_0(nodes, affs, zeros, c_col, a_col);
          let ok_pref = match Fields::is_zero(l + 1 - lanes) {
            1 => {  1 } ,
            _ => {  has_zero_rom_eq_0(nodes, affs, zeros, 2 + (l + 1) * stride, a_col) } ,
          };
          match ok_lane * ok_pref {
            1 => {  check_vec_rom_zeros(nodes, affs, zeros, stride, l + 1, lanes) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  -- Exact canonical segmented `<ROM:w>` verifier (`AdmissionSpec.circuitMemsegWidth?`, `rom.rs:143-290`).
  fn circuit_memseg_width(circ: SystemDeserializeV7::SysCircuitV7,
        affs: &VkDigestV7::AppendTree8<&OptAff>) -> (Field, Field) {
      let SystemDeserializeV7::SysCircuitV7::Mk(nodes, _nc, zeros, _md, lks, _k, mw, pw, ph, _s2w) = circ;
      let lcount = Lists::length(lks);
      let zcount = Lists::length(zeros);
      let pre_ok = Fields::is_zero(ph) * Fields::is_zero(pw)
                 * UInt32::less_than_fields(2, lcount)
                 * UInt32::less_than_fields(3, zcount);
      match pre_ok {
        0 => {  (0, 0) } ,
        _ => {
          let (found_w, w) = find_memseg_cand_w(affs, lks);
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
                      let lks_ok = has_lookup_rom_pull(affs, lks, 0, w, 2, 0, 3)
                                 * has_lookup_memseg(affs, lks, 0, 1, w, 2, stride, 1)
                                 * has_lookup_memseg(affs, lks, 1, 1, w, 2, stride, 1);
                      let zs_ok = has_zero_rom_eq_0(nodes, affs, zeros, 1, 1)
                                * has_zero_rom_eq_0(nodes, affs, zeros, 0, 1)
                                * has_zero_rom_eq_1(nodes, affs, zeros, 1, 1)
                                * has_zero_rom_eq_2(nodes, affs, zeros, 1, 2, 1);
                      let ok = lks_ok * zs_ok;
                      (ok, ok * w) } ,
                    _ => {
                      let lks_ok = check_vec_rom_lookups(affs, lks, w, stride, 0, lanes)
                                 * has_lookup_memseg(affs, lks, 0, 2, w, 0, stride, lanes)
                                 * has_lookup_memseg(affs, lks, 1, 2, w, 0, stride, lanes);
                      let last_act = 2 + (lanes - 1) * stride;
                      let zs_ok = check_vec_rom_zeros(nodes, affs, zeros, stride, 0, lanes)
                                * has_zero_rom_eq_1(nodes, affs, zeros, 2, last_act)
                                * has_zero_rom_eq_2(nodes, affs, zeros, 2, 0, lanes);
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

  inline fn aff_pos_single_var(c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      match Fields::is_zero(c) {
        1 => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(col, v) = t0;
                  let ok = Fields::is_zero(v - 1);
                  (ok, ok * col) } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }

  inline fn aff_one_minus_pos_var(c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      match Fields::is_zero(c - 1) {
        1 => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(col, v) = t0;
                  let ok = Fields::is_zero(v + 1);
                  (ok, ok * col) } ,
                _ => {  (0, 0) } ,
              } } ,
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

  fn collect_mul_factors(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>, id: Field, fuel: Field) -> (Field, Field, Lists::List<AffNode>) {
      match prior_aff(affs, id) {
        OptAff::Some(c, ts) => {
          (1, 1, (&(Lists::Node::Cons(AffNode::Mk(c, ts), (&(Lists::Node::Nil)))))) } ,
        _ => {
          match fuel {
            0 => {  (0, 0, (&(Lists::Node::Nil))) } ,
            _ => {
              match Lists::lookup(nodes, id) {
                SystemDeserializeV7::SysNodeV7::Neg(a) => {
                  collect_mul_factors(nodes, affs, a, fuel - 1) } ,
                SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
                  let (ok1, n1, f1) = collect_mul_factors(nodes, affs, a, fuel - 1);
                  match ok1 {
                    1 => {
                      let (ok2, n2, f2) = collect_mul_factors(nodes, affs, b, fuel - 1);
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

  fn check_mbool_only(ca: Field, ta: Lists::List<AffTerm>, cb: Field, tb: Lists::List<AffTerm>,
        mbools: Lists::List<AffNode>) -> Lists::List<AffNode> {
      match Fields::is_zero(ca) * aff_terms_has_two(ta) {
        0 => {  mbools } ,
        _ => {
          let is_cb_m1 = Fields::is_zero(cb + 1);
          let is_cb_p1 = Fields::is_zero(cb - 1);
          match is_cb_m1 + is_cb_p1 {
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
          } } ,
      }
    }

  fn check_mbool_pair(ca: Field, ta: Lists::List<AffTerm>, cb: Field, tb: Lists::List<AffTerm>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>)
        -> (Lists::List<AffNode>, Lists::List<ColListPair>) {
      match Fields::is_zero(ca) * aff_terms_has_two(ta) {
        0 => {  (mbools, m_excls) } ,
        _ => {
          let mb1 = check_mbool_only(ca, ta, cb, tb, mbools);
          let is_cb_m1 = Fields::is_zero(cb + 1);
          let is_cb_p1 = Fields::is_zero(cb - 1);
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
        cm: ColMap, zaffs: Lists::List<ZwoAff>, excls: Lists::List<ExclEdge>,
        tags: Lists::List<TagEq>, mbools: Lists::List<AffNode>,
        m_excls: Lists::List<ColListPair>, le_sums: Lists::List<ExclEdge>)
        -> (ColMap, Lists::List<ZwoAff>, Lists::List<ExclEdge>, Lists::List<TagEq>,
            Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      let (mb1, me1) = check_mbool_pair(ca, ta, cb, tb, mbools, m_excls);
      let (is_om, s_om) = aff_one_minus_var(ca, ta);
      let (is_sv_b, col_b) = aff_single_var(cb, tb);
      let cm1 = match is_om * is_sv_b {
        1 => {  cm_add_parent(cm, col_b, s_om) } ,
        _ => {  cm } ,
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
      let cm2 = match is_sv_a * is_om_b * Fields::is_zero(u - s_b) {
        1 => {  cm_mark_vbool(cm1, u) } ,
        _ => {  cm1 } ,
      };
      let excls1 = match is_sv_a {
        1 => {
          let (is_u, cols) = aff_uniform_cols(cb, tb);
          let e1 = match is_u {
            1 => {  (&(Lists::Node::Cons(ExclEdge::Mk(u, cols), excls))) } ,
            _ => {  excls } ,
          };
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
      (cm2, zaffs1, excls1, tags1, mb1, me1, ls1)
    }

  fn process_pair(a: AffNode, b: AffNode,
        cm: ColMap, disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>,
        excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>)
        -> (ColMap, Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>, Lists::List<ExclEdge>) {
      let AffNode::Mk(ca, ta) = a;
      let AffNode::Mk(cb, tb) = b;
      let (is_sv_a, u) = aff_single_var(ca, ta);
      let (is_sv_b, v) = aff_single_var(cb, tb);
      let cm0 = match is_sv_a * aff_eq_up_to_sign(ca, ta, cb, tb) {
        1 => {  cm_mark_zvar(cm, u) } ,
        _ => {  cm } ,
      };
      let disj1 = match is_sv_a * is_sv_b * (1 - Fields::is_zero(u - v)) {
        1 => {  (&(Lists::Node::Cons(FieldPair::Mk(u, v), disj))) } ,
        _ => {  disj } ,
      };
      let (cm1, za1, ex1, tg1, mb1, me1, ls1) =
        process_pair_dir(ca, ta, cb, tb, cm0, zaffs, excls, tags, mbools, m_excls, le_sums);
      let (cm2, za2, ex2, tg2, mb2, me2, ls2) =
        process_pair_dir(cb, tb, ca, ta, cm1, za1, ex1, tg1, mb1, me1, ls1);
      (cm2, disj1, za2, ex2, tg2, mb2, me2, ls2)
    }

  fn record_triple_gv_perm(sf: AffNode, af: AffNode, bf: AffNode, cm: ColMap) -> ColMap {
      let AffNode::Mk(cs, ts) = sf;
      let (is_sv, s) = aff_single_var(cs, ts);
      match is_sv {
        0 => { cm } ,
        _ => {
          let AffNode::Mk(ca, ta) = af;
          let AffNode::Mk(cb, tb) = bf;
          let (is_a, ua) = aff_single_var(ca, ta);
          let (is_ob, sb) = aff_one_minus_var(cb, tb);
          let cm1 = match is_a * is_ob * Fields::is_zero(ua - sb) {
            1 => { cm_add_gv(cm, s, ua) } ,
            _ => { cm } ,
          };
          let (is_b, ub) = aff_single_var(cb, tb);
          let (is_oa, sa) = aff_one_minus_var(ca, ta);
          match is_b * is_oa * Fields::is_zero(ub - sa) {
            1 => { cm_add_gv(cm1, s, ub) } ,
            _ => { cm1 } ,
          } } ,
      }
    }

  fn record_triple_gv(f0: AffNode, f1: AffNode, f2: AffNode, cm: ColMap) -> ColMap {
      let cm1 = record_triple_gv_perm(f0, f1, f2, cm);
      let cm2 = record_triple_gv_perm(f1, f0, f2, cm1);
      record_triple_gv_perm(f2, f0, f1, cm2)
    }

  fn scan_triple_assumed(f0: AffNode, f1: AffNode, f2: AffNode, assumed_s: Field,
        cm: ColMap, disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>,
        excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>, triples: Lists::List<TripleZero>, rps: Lists::List<RawPair>)
        -> (ColMap, Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>,
            Lists::List<ExclEdge>, Lists::List<TripleZero>, Lists::List<RawPair>) {
      let AffNode::Mk(c0, t0) = f0;
      let (sv0, s0) = aff_single_var(c0, t0);
      match sv0 * Fields::is_zero(s0 - assumed_s) {
        1 => {
          let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
            process_pair(f1, f2, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
          (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, triples, (&(Lists::Node::Cons(RawPair::Mk(f1, f2), rps)))) } ,
        _ => {
          let AffNode::Mk(c1, t1) = f1;
          let (sv1, s1) = aff_single_var(c1, t1);
          match sv1 * Fields::is_zero(s1 - assumed_s) {
            1 => {
              let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
                process_pair(f0, f2, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
              (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, triples, (&(Lists::Node::Cons(RawPair::Mk(f0, f2), rps)))) } ,
            _ => {
              let AffNode::Mk(c2, t2) = f2;
              let (sv2, s2) = aff_single_var(c2, t2);
              match sv2 * Fields::is_zero(s2 - assumed_s) {
                1 => {
                  let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
                    process_pair(f0, f1, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
                  (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, triples, (&(Lists::Node::Cons(RawPair::Mk(f0, f1), rps)))) } ,
                _ => {
                  (cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums,
                    (&(Lists::Node::Cons(TripleZero::Mk(f0, f1, f2), triples))), rps) } ,
              } } ,
          } } ,
      }
    }

  fn scan_zeros_facts(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>, zeros: Lists::List<Field>,
        has_assumed: Field, assumed_s: Field,
        cm: ColMap, disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>,
        excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>, lins: Lists::List<AffNode>,
        triples: Lists::List<TripleZero>, rps: Lists::List<RawPair>)
        -> (ColMap, Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>,
            Lists::List<ExclEdge>, Lists::List<AffNode>, Lists::List<TripleZero>, Lists::List<RawPair>) {
      match (*(zeros)) {
        Lists::Node::Nil => {  (cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples, rps) } ,
        Lists::Node::Cons(z, rest) => {
          let (ok, cnt, fs) = collect_mul_factors(nodes, affs, z, 8);
          match ok {
            0 => {  scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples, rps) } ,
            _ => {
              match cnt {
                1 => {
                  let Lists::Node::Cons(f0, _r0) = (*(fs));
                  let AffNode::Mk(c0, t0) = f0;
                  let (is_sv, col) = aff_single_var(c0, t0);
                  let cm1 = match is_sv {
                    1 => {  cm_mark_zvar(cm, col) } ,
                    _ => {  cm } ,
                  };
                  let ln1 = match is_sv {
                    0 => {  (&(Lists::Node::Cons(f0, lins))) } ,
                    _ => {  lins } ,
                  };
                  scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm1, disj, zaffs, excls, tags, mbools, m_excls, le_sums, ln1, triples, rps) } ,
                2 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, _r2) = (*(r1));
                  let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
                    process_pair(f0, f1, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
                  let rps1 = (&(Lists::Node::Cons(RawPair::Mk(f0, f1), rps)));
                  scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, lins, triples, rps1) } ,
                3 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, r2) = (*(r1));
                  let Lists::Node::Cons(f2, _r3) = (*(r2));
                  match has_assumed {
                    1 => {
                      let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, tr1, rps1) =
                        scan_triple_assumed(f0, f1, f2, assumed_s, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, triples, rps);
                      scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, lins, tr1, rps1) } ,
                    _ => {
                      let cm1 = record_triple_gv(f0, f1, f2, cm);
                      let tr1 = (&(Lists::Node::Cons(TripleZero::Mk(f0, f1, f2), triples)));
                      scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm1, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, tr1, rps) } ,
                  } } ,
                _ => {  scan_zeros_facts(nodes, affs, rest, has_assumed, assumed_s, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, lins, triples, rps) } ,
              } } ,
          } } ,
      }
    }

  fn scan_vbool_lite(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        affs: &VkDigestV7::AppendTree8<&OptAff>, zeros: Lists::List<Field>,
        cm: ColMap, mbools: Lists::List<AffNode>) -> (ColMap, Lists::List<AffNode>) {
      match (*(zeros)) {
        Lists::Node::Nil => {  (cm, mbools) } ,
        Lists::Node::Cons(z, rest) => {
          let (ok, cnt, fs) = collect_mul_factors(nodes, affs, z, 8);
          match ok {
            0 => {  scan_vbool_lite(nodes, affs, rest, cm, mbools) } ,
            _ => {
              match cnt {
                1 => {
                  let Lists::Node::Cons(f0, _r0) = (*(fs));
                  let AffNode::Mk(c0, t0) = f0;
                  let (is_sv, col) = aff_single_var(c0, t0);
                  let cm1 = match is_sv {
                    1 => {  cm_mark_zvar(cm, col) } ,
                    _ => {  cm } ,
                  };
                  scan_vbool_lite(nodes, affs, rest, cm1, mbools) } ,
                2 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, _r2) = (*(r1));
                  let AffNode::Mk(ca, ta) = f0;
                  let AffNode::Mk(cb, tb) = f1;
                  let (is_sv_a, ua) = aff_single_var(ca, ta);
                  let (is_om_b, sb) = aff_one_minus_var(cb, tb);
                  let cm1 = match is_sv_a * is_om_b * Fields::is_zero(ua - sb) {
                    1 => {  cm_mark_vbool(cm, ua) } ,
                    _ => {  cm } ,
                  };
                  let (is_sv_b, ub) = aff_single_var(cb, tb);
                  let (is_om_a, sa) = aff_one_minus_var(ca, ta);
                  let cm2 = match is_sv_b * is_om_a * Fields::is_zero(ub - sa) {
                    1 => {  cm_mark_vbool(cm1, ub) } ,
                    _ => {  cm1 } ,
                  };
                  let mb1 = check_mbool_only(ca, ta, cb, tb, mbools);
                  let mb2 = check_mbool_only(cb, tb, ca, ta, mb1);
                  scan_vbool_lite(nodes, affs, rest, cm2, mb2) } ,
                3 => {
                  let Lists::Node::Cons(f0, r1) = (*(fs));
                  let Lists::Node::Cons(f1, r2) = (*(r1));
                  let Lists::Node::Cons(f2, _r3) = (*(r2));
                  let cm1 = record_triple_gv(f0, f1, f2, cm);
                  scan_vbool_lite(nodes, affs, rest, cm1, mbools) } ,
                _ => {  scan_vbool_lite(nodes, affs, rest, cm, mbools) } ,
              } } ,
          } } ,
      }
    }

  -- Bounded upward ancestor walk in `zwo_parents` (depth <= 10, zero `O(Z^3)` transitive closure).
  fn push_unseen_parents(ps: Lists::List<Field>, vis: Lists::List<Field>, next_f: Lists::List<Field>)
        -> (Lists::List<Field>, Lists::List<Field>) {
      match (*(ps)) {
        Lists::Node::Nil => { (vis, next_f) } ,
        Lists::Node::Cons(p, rest) => {
          match field_in_list(vis, p) {
            1 => { push_unseen_parents(rest, vis, next_f) } ,
            _ => {
              push_unseen_parents(rest,
                (&(Lists::Node::Cons(p, vis))),
                (&(Lists::Node::Cons(p, next_f)))) } ,
          } } ,
      }
    }

  fn expand_frontier(cm: ColMap, frontier: Lists::List<Field>,
        vis: Lists::List<Field>, next_f: Lists::List<Field>)
        -> (Lists::List<Field>, Lists::List<Field>) {
      match (*(frontier)) {
        Lists::Node::Nil => { (vis, next_f) } ,
        Lists::Node::Cons(u, rest) => {
          let ColFacts::Mk(_zv, _vb, ps, _ts, _ls, _gvs) = *(col_get(cm, u));
          let (vis1, nf1) = push_unseen_parents(ps, vis, next_f);
          expand_frontier(cm, rest, vis1, nf1) } ,
      }
    }

  fn collect_ancs_bfs(cm: ColMap, frontier: Lists::List<Field>, vis: Lists::List<Field>, fuel: Field)
        -> Lists::List<Field> {
      match fuel {
        0 => { vis } ,
        _ => {
          match (*(frontier)) {
            Lists::Node::Nil => { vis } ,
            _ => {
              let (vis1, nf1) = expand_frontier(cm, frontier, vis, (&(Lists::Node::Nil)));
              collect_ancs_bfs(cm, nf1, vis1, fuel - 1) } ,
          } } ,
      }
    }

  inline fn collect_all_ancs(cm: ColMap, col: Field) -> Lists::List<Field> {
      let init = (&(Lists::Node::Cons(col, (&(Lists::Node::Nil)))));
      collect_ancs_bfs(cm, init, init, 10)
    }

  fn filter_vbool_ancs(cm: ColMap, root: Field, xs: Lists::List<Field>) -> Lists::List<Field> {
      match (*(xs)) {
        Lists::Node::Nil => { (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(x, rest) => {
          let keep = 1 - (1 - Fields::is_zero(x - root)) * (1 - cm_is_vbool(cm, x));
          let tail = filter_vbool_ancs(cm, root, rest);
          match keep {
            1 => { (&(Lists::Node::Cons(x, tail))) } ,
            _ => { tail } ,
          } } ,
      }
    }

  inline fn collect_vbool_ancs(cm: ColMap, col: Field) -> Lists::List<Field> {
      filter_vbool_ancs(cm, col, collect_all_ancs(cm, col))
    }

  inline fn has_zwo_anc(cm: ColMap, col: Field, target: Field) -> Field {
      match Fields::is_zero(col - target) {
        1 => { 1 } ,
        _ => { field_in_list(collect_all_ancs(cm, col), target) } ,
      }
    }

  fn aff_terms_zwo(ts: Lists::List<AffTerm>, s: Field, cm: ColMap) -> Field {
      match (*(ts)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, _v) = t;
          match has_zwo_anc(cm, col, s) {
            1 => {  aff_terms_zwo(rest, s, cm) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  inline fn aff_vanishes_at(a: AffNode, s: Field, cm: ColMap) -> Field {
      let AffNode::Mk(c, ts) = a;
      Fields::is_zero(c) * aff_terms_zwo(ts, s, cm)
    }

  fn cm_add_parent_list(cm: ColMap, cols: Lists::List<Field>, s: Field) -> ColMap {
      match (*(cols)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(c, rest) => {
          cm_add_parent_list(cm_add_parent(cm, c, s), rest, s) } ,
      }
    }

  fn lift_zaffs_zwo(zaffs: Lists::List<ZwoAff>, cm: ColMap) -> ColMap {
      match (*(zaffs)) {
        Lists::Node::Nil => {  cm } ,
        Lists::Node::Cons(za, rest) => {
          let ZwoAff::Mk(s, c, ts) = za;
          let (is_u, cols) = aff_uniform_cols(c, ts);
          let ok = is_u * cm_all_vbool(cm, cols) * field_le_256(Lists::length(cols));
          let cm1 = match ok {
            1 => {  cm_add_parent_list(cm, cols, s) } ,
            _ => {  cm } ,
          };
          lift_zaffs_zwo(rest, cm1) } ,
      }
    }

  fn try_lift_triple_perm(sf: AffNode, af: AffNode, bf: AffNode,
        cm: ColMap, disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>,
        excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>, rps: Lists::List<RawPair>)
        -> (ColMap, Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>,
            Lists::List<ExclEdge>, Lists::List<RawPair>) {
      let AffNode::Mk(cs, ts) = sf;
      let (is_sv, s) = aff_single_var(cs, ts);
      let ok = is_sv * cm_is_vbool(cm, s)
             * (1 - (1 - aff_vanishes_at(af, s, cm)) * (1 - aff_vanishes_at(bf, s, cm)));
      match ok {
        1 => {
          let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1) =
            process_pair(af, bf, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums);
          (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, (&(Lists::Node::Cons(RawPair::Mk(af, bf), rps)))) } ,
        _ => {  (cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, rps) } ,
      }
    }

  fn lift_triples(triples: Lists::List<TripleZero>,
        cm: ColMap, disj: Lists::List<FieldPair>, zaffs: Lists::List<ZwoAff>,
        excls: Lists::List<ExclEdge>, tags: Lists::List<TagEq>,
        mbools: Lists::List<AffNode>, m_excls: Lists::List<ColListPair>,
        le_sums: Lists::List<ExclEdge>, rps: Lists::List<RawPair>)
        -> (ColMap, Lists::List<FieldPair>, Lists::List<ZwoAff>, Lists::List<ExclEdge>,
            Lists::List<TagEq>, Lists::List<AffNode>, Lists::List<ColListPair>,
            Lists::List<ExclEdge>, Lists::List<RawPair>) {
      match (*(triples)) {
        Lists::Node::Nil => {  (cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, rps) } ,
        Lists::Node::Cons(tr, rest) => {
          let TripleZero::Mk(f0, f1, f2) = tr;
          let (cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, rp1) =
            try_lift_triple_perm(f0, f1, f2, cm, disj, zaffs, excls, tags, mbools, m_excls, le_sums, rps);
          let (cm2, dj2, za2, ex2, tg2, mb2, me2, ls2, rp2) =
            try_lift_triple_perm(f1, f0, f2, cm1, dj1, za1, ex1, tg1, mb1, me1, ls1, rp1);
          let (cm3, dj3, za3, ex3, tg3, mb3, me3, ls3, rp3) =
            try_lift_triple_perm(f2, f0, f1, cm2, dj2, za2, ex2, tg2, mb2, me2, ls2, rp2);
          lift_triples(rest, cm3, dj3, za3, ex3, tg3, mb3, me3, ls3, rp3) } ,
      }
    }

  fn collect_gate_vars_one(f: AffNode, cm: ColMap, acc: Lists::List<Field>) -> Lists::List<Field> {
      let AffNode::Mk(c, ts) = f;
      let (is_sv, s) = aff_single_var(c, ts);
      match is_sv * cm_is_vbool(cm, s) {
        1 => { add_field_uniq(acc, s) } ,
        _ => { acc } ,
      }
    }

  fn collect_gate_vars(triples: Lists::List<TripleZero>, cm: ColMap, acc: Lists::List<Field>) -> Lists::List<Field> {
      match (*(triples)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(tr, rest) => {
          let TripleZero::Mk(f0, f1, f2) = tr;
          let a1 = collect_gate_vars_one(f0, cm, acc);
          let a2 = collect_gate_vars_one(f1, cm, a1);
          let a3 = collect_gate_vars_one(f2, cm, a2);
          collect_gate_vars(rest, cm, a3) } ,
      }
    }

  -- Multi-term boolean (`mbool`) ID table (`id = mw + idx < 65536`) in `ColMap::Large`.
  fn mbool_lookup(entries: Lists::List<MboolEntry>, target: Lists::List<AffTerm>) -> (Field, Field) {
      match (*(entries)) {
        Lists::Node::Nil => { (0, 0) } ,
        Lists::Node::Cons(e, rest) => {
          let MboolEntry::Mk(ts, id) = e;
          match aff_terms_eq(ts, target) {
            1 => { (1, id) } ,
            _ => { mbool_lookup(rest, target) } ,
          } } ,
      }
    }

  fn resolve_bool_id(c: Field, ts: Lists::List<AffTerm>, cm: ColMap, entries: Lists::List<MboolEntry>)
        -> (Field, Field, Field) {
      match Fields::is_zero(c) {
        0 => { (0, 0, 0) } ,
        _ => {
          match (*(ts)) {
            Lists::Node::Nil => { (0, 0, 0) } ,
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(col, v) = t0;
                  match cm_is_vbool(cm, col) {
                    0 => { (0, 0, 0) } ,
                    _ => {
                      match Fields::is_zero(v - 1) {
                        1 => { (1, col, 0) } ,
                        _ => {
                          match Fields::is_zero(v + 1) {
                            1 => { (1, col, 1) } ,
                            _ => { (0, 0, 0) } ,
                          } } ,
                      } } ,
                  } } ,
                _ => {
                  let (ok1, id1) = mbool_lookup(entries, ts);
                  match ok1 {
                    1 => { (1, id1, 0) } ,
                    _ => {
                      let (ok2, id2) = mbool_lookup(entries, aff_terms_scale(ts, 0 - 1));
                      (ok2, id2, ok2) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn init_mbool_entries(mbools: Lists::List<AffNode>, cm: ColMap, next_id: Field,
        entries: Lists::List<MboolEntry>) -> (ColMap, Field, Lists::List<MboolEntry>) {
      match (*(mbools)) {
        Lists::Node::Nil => { (cm, next_id, entries) } ,
        Lists::Node::Cons(mb, rest) => {
          let AffNode::Mk(_c, ts) = mb;
          match UInt32::less_than_fields(next_id, 65536) {
            1 => {
              let cm1 = cm_mark_vbool(cm, next_id);
              let entries1 = (&(Lists::Node::Cons(MboolEntry::Mk(ts, next_id), entries)));
              init_mbool_entries(rest, cm1, next_id + 1, entries1) } ,
            _ => { (cm, next_id, entries) } ,
          } } ,
      }
    }

  fn ensure_bool_side(ts: Lists::List<AffTerm>, cm: ColMap, mbools: Lists::List<AffNode>,
        entries: Lists::List<MboolEntry>, next_id: Field)
        -> (Field, Field, ColMap, Lists::List<AffNode>, Lists::List<MboolEntry>, Field, Field) {
      let (ok_r, id_r, neg_r) = resolve_bool_id(0, ts, cm, entries);
      match ok_r * (1 - neg_r) {
        1 => { (1, id_r, cm, mbools, entries, next_id, 0) } ,
        _ => {
          match (*(ts)) {
            Lists::Node::Cons(t0, r1) => {
              match (*(r1)) {
                Lists::Node::Nil => {
                  let AffTerm::Mk(col, v) = t0;
                  match Fields::is_zero(v - 1) {
                    1 => { (1, col, cm_mark_vbool(cm, col), mbools, entries, next_id, 1) } ,
                    _ => { (0, 0, cm, mbools, entries, next_id, 0) } ,
                  } } ,
                _ => {
                  match UInt32::less_than_fields(next_id, 65536) {
                    1 => {
                      let cm1 = cm_mark_vbool(cm, next_id);
                      let mb1 = (&(Lists::Node::Cons(AffNode::Mk(0, ts), mbools)));
                      let ent1 = (&(Lists::Node::Cons(MboolEntry::Mk(ts, next_id), entries)));
                      (1, next_id, cm1, mb1, ent1, next_id + 1, 1) } ,
                    _ => { (0, 0, cm, mbools, entries, next_id, 0) } ,
                  } } ,
              } } ,
            _ => { (0, 0, cm, mbools, entries, next_id, 0) } ,
          } } ,
      }
    }

  fn try_inv_split_dir(sa: Lists::List<AffTerm>, sb: Lists::List<AffTerm>,
        cm: ColMap, mbools: Lists::List<AffNode>, entries: Lists::List<MboolEntry>, next_id: Field)
        -> (Field, ColMap, Lists::List<AffNode>, Lists::List<MboolEntry>, Field, Field) {
      let (ok_s, sum_ts) = aff_terms_add(sa, sb, 256);
      match ok_s {
        0 => { (0, cm, mbools, entries, next_id, 0) } ,
        _ => {
          let (ok_id, sid, sneg) = resolve_bool_id(0, sum_ts, cm, entries);
          match ok_id * (1 - sneg) {
            0 => { (0, cm, mbools, entries, next_id, 0) } ,
            _ => {
              let (oka, ia, cm1, mb1, ent1, nid1, add1) =
                ensure_bool_side(sa, cm, mbools, entries, next_id);
              match oka {
                0 => { (0, cm, mbools, entries, next_id, 0) } ,
                _ => {
                  let (okb, ib, cm2, mb2, ent2, nid2, add2) =
                    ensure_bool_side(sb, cm1, mb1, ent1, nid1);
                  match okb {
                    0 => { (0, cm, mbools, entries, next_id, 0) } ,
                    _ => {
                      let cm3 = cm_add_parent(cm_add_parent(cm2, ia, sid), ib, sid);
                      (1, cm3, mb2, ent2, nid2, 1 - (1 - add1) * (1 - add2)) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn try_inv_split(ta: Lists::List<AffTerm>, tb: Lists::List<AffTerm>,
        cm: ColMap, mbools: Lists::List<AffNode>, entries: Lists::List<MboolEntry>, next_id: Field)
        -> (ColMap, Lists::List<AffNode>, Lists::List<MboolEntry>, Field, Field) {
      let (ok1, cm1, mb1, ent1, nid1, add1) = try_inv_split_dir(ta, tb, cm, mbools, entries, next_id);
      match ok1 {
        1 => { (cm1, mb1, ent1, nid1, add1) } ,
        _ => {
          let ntb = aff_terms_scale(tb, 0 - 1);
          let (ok2, cm2, mb2, ent2, nid2, add2) = try_inv_split_dir(ta, ntb, cm, mbools, entries, next_id);
          match ok2 {
            1 => { (cm2, mb2, ent2, nid2, add2) } ,
            _ => {
              let nta = aff_terms_scale(ta, 0 - 1);
              let (ok3, cm3, mb3, ent3, nid3, add3) = try_inv_split_dir(nta, tb, cm, mbools, entries, next_id);
              match ok3 {
                1 => { (cm3, mb3, ent3, nid3, add3) } ,
                _ => {
                  let (_ok4, cm4, mb4, ent4, nid4, add4) = try_inv_split_dir(nta, ntb, cm, mbools, entries, next_id);
                  (cm4, mb4, ent4, nid4, add4) } ,
              } } ,
          } } ,
      }
    }

  fn close_mbool_pairs_once(rps: Lists::List<RawPair>, cm: ColMap, mbools: Lists::List<AffNode>,
        entries: Lists::List<MboolEntry>, next_id: Field, mw: Field, added: Field)
        -> (ColMap, Lists::List<AffNode>, Lists::List<MboolEntry>, Field, Field) {
      match (*(rps)) {
        Lists::Node::Nil => { (cm, mbools, entries, next_id, added) } ,
        Lists::Node::Cons(rp, rest) => {
          let RawPair::Mk(fa, fb) = rp;
          let AffNode::Mk(ca, ta) = fa;
          let AffNode::Mk(cb, tb) = fb;
          let both_c0 = Fields::is_zero(ca) * Fields::is_zero(cb);
          match both_c0 {
            0 => { close_mbool_pairs_once(rest, cm, mbools, entries, next_id, mw, added) } ,
            _ => {
              let (oka, ia, na) = resolve_bool_id(0, ta, cm, entries);
              let (okb, ib, nb) = resolve_bool_id(0, tb, cm, entries);
              match oka * okb {
                1 => {
                  let one_mb = 1 - UInt32::less_than_fields(ia, mw) * UInt32::less_than_fields(ib, mw);
                  match (1 - Fields::is_zero(ia - ib)) * one_mb {
                    0 => { close_mbool_pairs_once(rest, cm, mbools, entries, next_id, mw, added) } ,
                    _ => {
                      let pa = match na { 1 => { aff_terms_scale(ta, 0 - 1) } , _ => { ta } };
                      let pb = match nb { 1 => { aff_terms_scale(tb, 0 - 1) } , _ => { tb } };
                      let (ok_s, sum_ts) = aff_terms_add(pa, pb, 256);
                      match ok_s {
                        0 => { close_mbool_pairs_once(rest, cm, mbools, entries, next_id, mw, added) } ,
                        _ => {
                          let (ok_id, sid, sneg) = resolve_bool_id(0, sum_ts, cm, entries);
                          match ok_id * (1 - sneg) {
                            1 => {
                              let cm1 = cm_add_parent(cm_add_parent(cm, ia, sid), ib, sid);
                              close_mbool_pairs_once(rest, cm1, mbools, entries, next_id, mw, added) } ,
                            _ => {
                              match aff_terms_has_two(sum_ts) * UInt32::less_than_fields(next_id, 65536) {
                                1 => {
                                  let cm1 = cm_add_parent(cm_add_parent(cm_mark_vbool(cm, next_id), ia, next_id), ib, next_id);
                                  let mb1 = (&(Lists::Node::Cons(AffNode::Mk(0, sum_ts), mbools)));
                                  let ent1 = (&(Lists::Node::Cons(MboolEntry::Mk(sum_ts, next_id), entries)));
                                  close_mbool_pairs_once(rest, cm1, mb1, ent1, next_id + 1, mw, 1) } ,
                                _ => { close_mbool_pairs_once(rest, cm, mbools, entries, next_id, mw, added) } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
                _ => {
                  let (cm1, mb1, ent1, nid1, add1) = try_inv_split(ta, tb, cm, mbools, entries, next_id);
                  close_mbool_pairs_once(rest, cm1, mb1, ent1, nid1, mw, 1 - (1 - added) * (1 - add1)) } ,
              } } ,
          } } ,
      }
    }

  fn close_mbool_pairs(rps: Lists::List<RawPair>, cm: ColMap, mbools: Lists::List<AffNode>,
        entries: Lists::List<MboolEntry>, next_id: Field, mw: Field, fuel: Field)
        -> (ColMap, Lists::List<AffNode>, Lists::List<MboolEntry>, Field) {
      match fuel {
        0 => { (cm, mbools, entries, next_id) } ,
        _ => {
          let (cm1, mb1, ent1, nid1, added) = close_mbool_pairs_once(rps, cm, mbools, entries, next_id, mw, 0);
          match added {
            0 => { (cm1, mb1, ent1, nid1) } ,
            _ => { close_mbool_pairs(rps, cm1, mb1, ent1, nid1, mw, fuel - 1) } ,
          } } ,
      }
    }

  fn install_mbool_raw_pairs(rps: Lists::List<RawPair>, cm: ColMap,
        entries: Lists::List<MboolEntry>, mw: Field, next_id: Field) -> (ColMap, Field) {
      match (*(rps)) {
        Lists::Node::Nil => { (cm, next_id) } ,
        Lists::Node::Cons(rp, rest) => {
          let RawPair::Mk(fa, fb) = rp;
          let AffNode::Mk(ca, ta) = fa;
          let AffNode::Mk(cb, tb) = fb;
          let (oka, ia, _na) = resolve_bool_id(ca, ta, cm, entries);
          let (okb, ib, _nb) = resolve_bool_id(cb, tb, cm, entries);
          let one_mb = 1 - UInt32::less_than_fields(ia, mw) * UInt32::less_than_fields(ib, mw);
          let (cm1, nid1) = match oka * okb * (1 - Fields::is_zero(ia - ib)) * one_mb {
            1 => {
              let gid = 2 * next_id + 1;
              (cm_add_tag(cm_add_tag(cm, ia, gid, 0), ib, gid, 1), next_id + 1) } ,
            _ => { (cm, next_id) } ,
          };
          let cm2 = match oka * (1 - UInt32::less_than_fields(ia, mw)) {
            1 => {
              let (is_t, xc, val) = aff_var_minus_const(cb, tb);
              match is_t {
                1 => { cm_add_tag(cm1, ia, 2 * xc, val) } ,
                _ => { cm1 } ,
              } } ,
            _ => { cm1 } ,
          };
          let cm3 = match okb * (1 - UInt32::less_than_fields(ib, mw)) {
            1 => {
              let (is_t, xc, val) = aff_var_minus_const(ca, ta);
              match is_t {
                1 => { cm_add_tag(cm2, ib, 2 * xc, val) } ,
                _ => { cm2 } ,
              } } ,
            _ => { cm2 } ,
          };
          install_mbool_raw_pairs(rest, cm3, entries, mw, nid1) } ,
      }
    }

  -- Linear `O(N)` tag installation helpers into `ColMap` (odd `gid = 2*next_id + 1`, even `2*x_col`).
  fn cm_install_clique_tags(cm: ColMap, cols: Lists::List<Field>, gid: Field) -> ColMap {
      match (*(cols)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(c, rest) => {
          cm_install_clique_tags(cm_add_tag(cm, c, gid, c), rest, gid) } ,
      }
    }

  fn cm_install_const_tags(cm: ColMap, cols: Lists::List<Field>, gid: Field, val: Field, skip: Field) -> ColMap {
      match (*(cols)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(c, rest) => {
          let cm1 = match Fields::is_zero(c - skip) {
            1 => { cm } ,
            _ => { cm_add_tag(cm, c, gid, val) } ,
          };
          cm_install_const_tags(cm1, rest, gid, val, skip) } ,
      }
    }

  fn cm_install_const_tags_all(cm: ColMap, cols: Lists::List<Field>, gid: Field, val: Field) -> ColMap {
      match (*(cols)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(c, rest) => {
          cm_install_const_tags_all(cm_add_tag(cm, c, gid, val), rest, gid, val) } ,
      }
    }

  fn install_disj_pairs(ps: Lists::List<FieldPair>, cm: ColMap, next_id: Field) -> (ColMap, Field) {
      match (*(ps)) {
        Lists::Node::Nil => { (cm, next_id) } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(u, v) = p;
          let gid = 2 * next_id + 1;
          let cm1 = cm_add_tag(cm_add_tag(cm, u, gid, 0), v, gid, 1);
          install_disj_pairs(rest, cm1, next_id + 1) } ,
      }
    }

  fn split_lin_sb(ts: Lists::List<AffTerm>, pos_cnt: Field, pos_col: Field, negs: Lists::List<Field>,
        cm: ColMap) -> (Field, Field, Lists::List<Field>) {
      match (*(ts)) {
        Lists::Node::Nil => {  (Fields::is_zero(pos_cnt - 1), pos_col, negs) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, v) = t;
          match cm_is_vbool(cm, col) {
            0 => {  (0, 0, (&(Lists::Node::Nil))) } ,
            _ => {
              match Fields::is_zero(v - 1) {
                1 => {
                  match pos_cnt {
                    0 => {  split_lin_sb(rest, 1, col, negs, cm) } ,
                    _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                  } } ,
                _ => {
                  match Fields::is_zero(v + 1) {
                    1 => {  split_lin_sb(rest, pos_cnt, pos_col, (&(Lists::Node::Cons(col, negs))), cm) } ,
                    _ => {  (0, 0, (&(Lists::Node::Nil))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn install_lins(lins: Lists::List<AffNode>, cm: ColMap, next_id: Field,
        best_sz: Field, best_gid: Field, cgids: Lists::List<Field>)
        -> (ColMap, Field, Field, Field, Lists::List<Field>) {
      match (*(lins)) {
        Lists::Node::Nil => {  (cm, next_id, best_sz, best_gid, cgids) } ,
        Lists::Node::Cons(ln, rest) => {
          let AffNode::Mk(c, ts) = ln;
          match Fields::is_zero(c - 1) + Fields::is_zero(c + 1) {
            1 => {
              let (ok_u, cols) = aff_uniform_vars(ts, 0 - c);
              let clen = Lists::length(cols);
              match ok_u * cm_all_vbool(cm, cols) * field_le_256(clen) {
                1 => {
                  let gid = 2 * next_id + 1;
                  let cm1 = cm_install_clique_tags(cm, cols, gid);
                  let (bs1, bg1) = match UInt32::less_than_fields(best_sz, clen) {
                    1 => { (clen, gid) } ,
                    _ => { (best_sz, best_gid) } ,
                  };
                  install_lins(rest, cm1, next_id + 1, bs1, bg1, (&(Lists::Node::Cons(gid, cgids)))) } ,
                _ => {  install_lins(rest, cm, next_id, best_sz, best_gid, cgids) } ,
              } } ,
            _ => {
              match Fields::is_zero(c) {
                1 => {
                  let (ok1, s1, ns1) = split_lin_sb(ts, 0, 0, (&(Lists::Node::Nil)), cm);
                  let (ok_f, s_f, ns_f) = match ok1 {
                    1 => { (1, s1, ns1) } ,
                    _ => { split_lin_sb(aff_terms_scale(ts, 0 - 1), 0, 0, (&(Lists::Node::Nil)), cm) } ,
                  };
                  let clen = Lists::length(ns_f);
                  match ok_f * field_le_256(clen) {
                    1 => {
                      let gid = 2 * next_id + 1;
                      let cm1 = cm_add_parent_list(cm, ns_f, s_f);
                      let cm2 = cm_install_clique_tags(cm1, ns_f, gid);
                      let (bs1, bg1) = match UInt32::less_than_fields(best_sz, clen) {
                        1 => { (clen, gid) } ,
                        _ => { (best_sz, best_gid) } ,
                      };
                      install_lins(rest, cm2, next_id + 1, bs1, bg1, (&(Lists::Node::Cons(gid, cgids)))) } ,
                    _ => { install_lins(rest, cm, next_id, best_sz, best_gid, cgids) } ,
                  } } ,
                _ => {  install_lins(rest, cm, next_id, best_sz, best_gid, cgids) } ,
              } } ,
          } } ,
      }
    }

  fn install_mbools_cliques(entries: Lists::List<MboolEntry>, mw: Field, cm: ColMap, next_id: Field,
        unif_mbools: Lists::List<ColList>, best_sz: Field, best_gid: Field, cgids: Lists::List<Field>)
        -> (ColMap, Field, Lists::List<ColList>, Field, Field, Lists::List<Field>) {
      match (*(entries)) {
        Lists::Node::Nil => {  (cm, next_id, unif_mbools, best_sz, best_gid, cgids) } ,
        Lists::Node::Cons(ent, rest) => {
          let MboolEntry::Mk(ts, mb_id) = ent;
          let (ok_u, cols) = aff_uniform_vars(ts, 1);
          let clen = Lists::length(cols);
          match ok_u * all_lt_mw(cols, mw) * cm_all_vbool(cm, cols) * field_le_256(clen) {
            1 => {
              let gid = 2 * next_id + 1;
              let cm1 = cm_install_clique_tags(cm, cols, gid);
              let cm2 = cm_add_parent_list(cm1, cols, mb_id);
              let cm3 = cm_add_le_sum(cm2, mb_id, cols);
              let (bs1, bg1) = match UInt32::less_than_fields(best_sz, clen) {
                1 => { (clen, gid) } ,
                _ => { (best_sz, best_gid) } ,
              };
              install_mbools_cliques(rest, mw, cm3, next_id + 1,
                (&(Lists::Node::Cons(ColList::Mk(cols), unif_mbools))),
                bs1, bg1, (&(Lists::Node::Cons(gid, cgids)))) } ,
            _ => {  install_mbools_cliques(rest, mw, cm, next_id, unif_mbools, best_sz, best_gid, cgids) } ,
          } } ,
      }
    }

  fn install_excls(excls: Lists::List<ExclEdge>, cm: ColMap, next_id: Field) -> (ColMap, Field) {
      match (*(excls)) {
        Lists::Node::Nil => { (cm, next_id) } ,
        Lists::Node::Cons(ex, rest) => {
          let ExclEdge::Mk(u, vs) = ex;
          let ok = cm_is_vbool(cm, u) * cm_all_vbool(cm, vs) * field_le_256(Lists::length(vs));
          match ok {
            1 => {
              let gid = 2 * next_id + 1;
              let cm1 = cm_add_tag(cm, u, gid, 0);
              let cm2 = cm_install_const_tags(cm1, vs, gid, 1, u);
              install_excls(rest, cm2, next_id + 1) } ,
            _ => { install_excls(rest, cm, next_id) } ,
          } } ,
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

  fn install_m_excls(m_excls: Lists::List<ColListPair>, unif_mbools: Lists::List<ColList>,
        cm: ColMap, next_id: Field) -> (ColMap, Field) {
      match (*(m_excls)) {
        Lists::Node::Nil => { (cm, next_id) } ,
        Lists::Node::Cons(me, rest) => {
          let ColListPair::Mk(acols, rcols) = me;
          let ok = cols_in_list(unif_mbools, acols) * cm_all_vbool(cm, rcols)
                 * field_le_256(Lists::length(rcols));
          match ok {
            1 => {
              let gid = 2 * next_id + 1;
              let cm1 = cm_install_const_tags_all(cm, acols, gid, 0);
              let cm2 = cm_install_const_tags_all(cm1, rcols, gid, 1);
              install_m_excls(rest, unif_mbools, cm2, next_id + 1) } ,
            _ => { install_m_excls(rest, unif_mbools, cm, next_id) } ,
          } } ,
      }
    }

  -- `TagEq(x_col, u, val)` uses even namespace `gid = 2 * x_col` (never collides with odd `2*k + 1`).
  fn install_tags(tags: Lists::List<TagEq>, cm: ColMap) -> ColMap {
      match (*(tags)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(tg, rest) => {
          let TagEq::Mk(x_col, u, val) = tg;
          let cm1 = match cm_is_vbool(cm, u) {
            1 => { cm_add_tag(cm, u, 2 * x_col, val) } ,
            _ => { cm } ,
          };
          install_tags(rest, cm1) } ,
      }
    }

  fn install_le_sums(le_sums: Lists::List<ExclEdge>, cm: ColMap) -> ColMap {
      match (*(le_sums)) {
        Lists::Node::Nil => { cm } ,
        Lists::Node::Cons(ls, rest) => {
          let ExclEdge::Mk(u, cols) = ls;
          let ok = cm_is_vbool(cm, u) * cm_all_vbool(cm, cols) * field_le_256(Lists::length(cols));
          let cm1 = match ok {
            1 => { cm_add_le_sum(cm, u, cols) } ,
            _ => { cm } ,
          };
          install_le_sums(rest, cm1) } ,
      }
    }

  fn build_bool_facts_inner(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field,
        has_assumed: Field, assumed_s: Field) -> BoolFacts {
      -- Use `ColMap::Large` (capacity 65536) so `mbool` IDs `mw + idx` never collide with columns.
      let cm0 = col_map_empty(65536);
      let (cm1, dj0, za0, ex0, tg0, mb0, me0, ls0, lins, triples, rps0) =
        scan_zeros_facts(nodes, affs, zeros, has_assumed, assumed_s, cm0,
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)),
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)),
          (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)));
      let gvs = match has_assumed {
        0 => { collect_gate_vars(triples, cm1, (&(Lists::Node::Nil))) } ,
        _ => { (&(Lists::Node::Nil)) } ,
      };
      let cm2 = lift_zaffs_zwo(za0, cm1);
      let (cm3, dj2, za2, ex2, tg2, mb2, me2, ls2, rps2) =
        lift_triples(triples, cm2, dj0, za0, ex0, tg0, mb0, me0, ls0, rps0);
      let cm4 = lift_zaffs_zwo(za2, cm3);
      let (cm4a, mb_nid0, mb_ent0) = init_mbool_entries(mb2, cm4, mw, (&(Lists::Node::Nil)));
      let (cm4b, mb3, mb_ent1, _mb_nid1) = close_mbool_pairs(rps2, cm4a, mb2, mb_ent0, mb_nid0, mw, 4);
      let (cm5, nid1) = install_disj_pairs(dj2, cm4b, 0);
      let (cm6, nid2, bsz1, bgid1, cg1) = install_lins(lins, cm5, nid1, 0, 0, (&(Lists::Node::Nil)));
      let (cm7, nid3, um2, bsz2, bgid2, cg2) =
        install_mbools_cliques(mb_ent1, mw, cm6, nid2, (&(Lists::Node::Nil)), bsz1, bgid1, cg1);
      let (cm7b, nid3b) = install_mbool_raw_pairs(rps2, cm7, mb_ent1, mw, nid3);
      let (cm8, nid4) = install_excls(ex2, cm7b, nid3b);
      let (cm9, _nid5) = install_m_excls(me2, um2, cm8, nid4);
      let cm10 = install_tags(tg2, cm9);
      let cm11 = install_le_sums(ls2, cm10);
      let cg_final = match Fields::is_zero(bsz2) {
        1 => { cg2 } ,
        _ => { (&(Lists::Node::Cons(bgid2, cg2))) } ,
      };
      BoolFacts::Mk(cm11, za2, mb3, cg_final, mw, gvs, mb_ent1)
    }

  fn build_bool_facts(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field) -> BoolFacts {
      build_bool_facts_inner(nodes, zeros, affs, mw, 0, 0)
    }

  fn build_bool_facts_lite(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field) -> BoolFacts {
      let (cm, mbools) = scan_vbool_lite(nodes, affs, zeros, col_map_empty(mw), (&(Lists::Node::Nil)));
      BoolFacts::Mk(cm, (&(Lists::Node::Nil)), mbools, (&(Lists::Node::Nil)), mw, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)))
    }

  -- Tag-conflict check: returns 1 iff `t1` and `t2` share a `gid` with distinct values `v1 != v2`.
  fn tags_conflict_one(gid: Field, val: Field, t2: Lists::List<FieldPair>) -> Field {
      match (*(t2)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(g2, v2) = p;
          match Fields::is_zero(gid - g2) * (1 - Fields::is_zero(val - v2)) {
            1 => { 1 } ,
            _ => { tags_conflict_one(gid, val, rest) } ,
          } } ,
      }
    }

  fn tags_conflict(t1: Lists::List<FieldPair>, t2: Lists::List<FieldPair>) -> Field {
      match (*(t1)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(g1, v1) = p;
          match tags_conflict_one(g1, v1, t2) {
            1 => { 1 } ,
            _ => { tags_conflict(rest, t2) } ,
          } } ,
      }
    }

  fn ancs_tags_disj_one(cm: ColMap, ta: Lists::List<FieldPair>, bs: Lists::List<Field>) -> Field {
      match (*(bs)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(b, rest) => {
          let ColFacts::Mk(_zv, _vb, _ps, tb, _ls, _gvs) = *(col_get(cm, b));
          match tags_conflict(ta, tb) {
            1 => { 1 } ,
            _ => { ancs_tags_disj_one(cm, ta, rest) } ,
          } } ,
      }
    }

  fn ancs_tags_disj(cm: ColMap, as_: Lists::List<Field>, bs: Lists::List<Field>) -> Field {
      match (*(as_)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(a, rest) => {
          let ColFacts::Mk(_zv, _vb, _ps, ta, _ls, _gvs) = *(col_get(cm, a));
          let hit = match (*(ta)) {
            Lists::Node::Nil => { 0 } ,
            _ => { ancs_tags_disj_one(cm, ta, bs) } ,
          };
          match hit {
            1 => { 1 } ,
            _ => { ancs_tags_disj(cm, rest, bs) } ,
          } } ,
      }
    }

  fn vars_disj_direct(cm: ColMap, u: Field, v: Field) -> Field {
      match Fields::is_zero(u - v) {
        1 => { 0 } ,
        _ => {
          let au = collect_vbool_ancs(cm, u);
          let av = collect_vbool_ancs(cm, v);
          ancs_tags_disj(cm, au, av) } ,
      }
    }

  fn all_disj_direct(cm: ColMap, v: Field, cols: Lists::List<Field>, depth: Field) -> Field {
      match (*(cols)) {
        Lists::Node::Nil => { 1 } ,
        Lists::Node::Cons(c, rest) => {
          match vars_disjoint_d(cm, v, c, depth) {
            1 => { all_disj_direct(cm, v, rest, depth) } ,
            _ => { 0 } ,
          } } ,
      }
    }

  fn any_le_sum_disj(cm: ColMap, lss: Lists::List<ColList>, other: Field, depth: Field) -> Field {
      match (*(lss)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(cl, rest) => {
          let ColList::Mk(cols) = cl;
          match all_disj_direct(cm, other, cols, depth) {
            1 => { 1 } ,
            _ => { any_le_sum_disj(cm, rest, other, depth) } ,
          } } ,
      }
    }

  fn ancs_le_sum_disj(cm: ColMap, ancs: Lists::List<Field>, other: Field, depth: Field) -> Field {
      match (*(ancs)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(a, rest) => {
          let ColFacts::Mk(_zv, _vb, _ps, _ts, ls, _gvs) = *(col_get(cm, a));
          match any_le_sum_disj(cm, ls, other, depth) {
            1 => { 1 } ,
            _ => { ancs_le_sum_disj(cm, rest, other, depth) } ,
          } } ,
      }
    }

  fn vars_disjoint_d(cm: ColMap, u: Field, v: Field, depth: Field) -> Field {
      match Fields::is_zero(u - v) {
        1 => { 0 } ,
        _ => {
          let au = collect_vbool_ancs(cm, u);
          let av = collect_vbool_ancs(cm, v);
          match ancs_tags_disj(cm, au, av) {
            1 => { 1 } ,
            _ => {
              match depth {
                0 => { 0 } ,
                _ => {
                  match ancs_le_sum_disj(cm, au, v, depth - 1) {
                    1 => { 1 } ,
                    _ => { ancs_le_sum_disj(cm, av, u, depth - 1) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn vars_disjoint(facts: BoolFacts, u: Field, v: Field) -> Field {
      let BoolFacts::Mk(cm, _za, _mb, _cg, _mw, _gv, _me) = facts;
      vars_disjoint_d(cm, u, v, 2)
    }

  fn all_has_dom_d(cm: ColMap, cols: Lists::List<Field>, target: Field, depth: Field) -> Field {
      match (*(cols)) {
        Lists::Node::Nil => { 1 } ,
        Lists::Node::Cons(c, rest) => {
          match has_dom_d(cm, c, target, depth) {
            1 => { all_has_dom_d(cm, rest, target, depth) } ,
            _ => { 0 } ,
          } } ,
      }
    }

  fn any_le_sum_dom_d(cm: ColMap, lss: Lists::List<ColList>, target: Field, depth: Field) -> Field {
      match (*(lss)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(cl, rest) => {
          let ColList::Mk(cols) = cl;
          match all_has_dom_d(cm, cols, target, depth) {
            1 => { 1 } ,
            _ => { any_le_sum_dom_d(cm, rest, target, depth) } ,
          } } ,
      }
    }

  fn ancs_le_sum_dom_d(cm: ColMap, ancs: Lists::List<Field>, target: Field, depth: Field) -> Field {
      match (*(ancs)) {
        Lists::Node::Nil => { 0 } ,
        Lists::Node::Cons(a, rest) => {
          let ColFacts::Mk(_zv, _vb, _ps, _ts, ls, _gvs) = *(col_get(cm, a));
          match any_le_sum_dom_d(cm, ls, target, depth) {
            1 => { 1 } ,
            _ => { ancs_le_sum_dom_d(cm, rest, target, depth) } ,
          } } ,
      }
    }

  fn has_dom_d(cm: ColMap, col: Field, target: Field, depth: Field) -> Field {
      match has_zwo_anc(cm, col, target) {
        1 => { 1 } ,
        _ => {
          match depth {
            0 => { 0 } ,
            _ => { ancs_le_sum_dom_d(cm, collect_vbool_ancs(cm, col), target, depth - 1) } ,
          } } ,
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

  -- `O(k)` clique-bucket upper bound: if every term `(col, coeff)` in `pos_terms` has an
  -- ancestor tagged `(gid, val)` (with `gid ∈ clique_gids`, so `val < mw`), then at most
  -- one `val` can be active per row, giving sound bound `c + max_val Σ_{val} coeff`.
  fn find_tag_val(ts: Lists::List<FieldPair>, gid: Field) -> (Field, Field) {
      match (*(ts)) {
        Lists::Node::Nil => { (0, 0) } ,
        Lists::Node::Cons(p, rest) => {
          let FieldPair::Mk(g, v) = p;
          match Fields::is_zero(g - gid) {
            1 => { (1, v) } ,
            _ => { find_tag_val(rest, gid) } ,
          } } ,
      }
    }

  fn find_anc_tag_val(cm: ColMap, ancs: Lists::List<Field>, gid: Field) -> (Field, Field) {
      match (*(ancs)) {
        Lists::Node::Nil => { (0, 0) } ,
        Lists::Node::Cons(a, rest) => {
          let ColFacts::Mk(_zv, _vb, _ps, ts, _ls, _gvs) = *(col_get(cm, a));
          let (ok, val) = find_tag_val(ts, gid);
          match ok {
            1 => { (1, val) } ,
            _ => { find_anc_tag_val(cm, rest, gid) } ,
          } } ,
      }
    }

  fn gid_bucket_loop(cm: ColMap, pos_terms: Lists::List<AffTerm>, gid: Field,
        bm: BucketMap, cur_max: Field) -> (Field, Field) {
      match (*(pos_terms)) {
        Lists::Node::Nil => { (1, cur_max) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          let (ok, val) = find_anc_tag_val(cm, collect_vbool_ancs(cm, col), gid);
          match ok {
            0 => { (0, 0) } ,
            _ => {
              let (bm1, nv) = bucket_map_add(bm, val, coeff);
              match field_le_u24(nv) {
                1 => { gid_bucket_loop(cm, rest, gid, bm1, field_max(cur_max, nv)) } ,
                _ => { (0, 0) } ,
              } } ,
          } } ,
      }
    }

  fn aff_drop_zeros(ts: Lists::List<AffTerm>, cm: ColMap) -> Lists::List<AffTerm> {
      match (*(ts)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, _v) = t;
          match cm_is_zvar(cm, col) {
            1 => {  aff_drop_zeros(rest, cm) } ,
            _ => {  (&(Lists::Node::Cons(t, aff_drop_zeros(rest, cm)))) } ,
          } } ,
      }
    }

  fn push_copies(col: Field, rem: Field, tail: Lists::List<Field>) -> Lists::List<Field> {
      match rem {
        0 => {  tail } ,
        _ => {  (&(Lists::Node::Cons(col, push_copies(col, rem - 1, tail)))) } ,
      }
    }

  fn partition_aff_terms(ts: Lists::List<AffTerm>, cm: ColMap)
        -> (Field, Lists::List<AffTerm>, Lists::List<Field>, Field, Field, Field) {
      match (*(ts)) {
        Lists::Node::Nil => {  (1, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 1, 0, 1) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          match cm_is_vbool(cm, col) {
            0 => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0, 0, 0) } ,
            _ => {
              let (ok_r, pos_r, neg_r, small_r, sum_r, sum_ok_r) = partition_aff_terms(rest, cm);
              match ok_r {
                0 => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0, 0, 0) } ,
                _ => {
                  match (1 - Fields::is_zero(coeff)) * field_le_u24(coeff) {
                    1 => {
                      let sm = field_le_64(coeff) * small_r;
                      let ns = sum_r + coeff;
                      let ns_ok = sum_ok_r * field_le_u24(ns);
                      (1, (&(Lists::Node::Cons(t, pos_r))), neg_r, sm, ns_ok * ns, ns_ok) } ,
                    _ => {
                      let (is_neg, d) = field_is_neg_le_64(coeff);
                      match is_neg {
                        1 => {  (1, pos_r, push_copies(col, d, neg_r), small_r, sum_r, sum_ok_r) } ,
                        _ => {  (0, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0, 0, 0) } ,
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

  fn place_neg_in_buckets(facts: BoolFacts, cm: ColMap, buckets: Lists::List<Bucket>, n: Field)
        -> (Field, Lists::List<Bucket>) {
      match (*(buckets)) {
        Lists::Node::Nil => {  (0, (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(bk, rest) => {
          let Bucket::Mk(p, placed) = bk;
          let dom = has_dom_d(cm, n, p, 2);
          match dom * all_disj_with(facts, n, placed) {
            1 => {  (1, (&(Lists::Node::Cons(Bucket::Mk(p, (&(Lists::Node::Cons(n, placed)))), rest)))) } ,
            _ => {
              let (ok, r2) = place_neg_in_buckets(facts, cm, rest, n);
              (ok, (&(Lists::Node::Cons(bk, r2)))) } ,
          } } ,
      }
    }

  fn match_all_negs(facts: BoolFacts, cm: ColMap, buckets: Lists::List<Bucket>, negs: Lists::List<Field>) -> Field {
      match (*(negs)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(n, rest) => {
          let (ok, b2) = place_neg_in_buckets(facts, cm, buckets, n);
          match ok {
            1 => {  match_all_negs(facts, cm, b2, rest) } ,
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

  -- Compute a sound upper bound `<= 2^24` on `c + pos_terms`.
  -- When `need_tight == 0` and `c + pos_sum <= 2^24`, returns `c + pos_sum` in `O(k)`.
  -- When `need_tight == 1` (e.g. `< 16` or `<= 1`), tries the `O(k)` `gid`-bucket pass first,
  -- falling back to `build_cliques` only if needed.
  fn compute_pos_ub(facts: BoolFacts, c: Field, pos_terms: Lists::List<AffTerm>,
        pos_sum: Field, pos_sum_ok: Field, need_tight: Field, tight_cap: Field) -> (Field, Field) {
      let naive = c + pos_sum;
      let naive_ok = pos_sum_ok * field_le_u24(naive);
      let use_naive = match need_tight {
        0 => { naive_ok } ,
        _ => { naive_ok * UInt32::less_than_fields(naive, tight_cap + 1) } ,
      };
      match use_naive {
        1 => { (1, naive) } ,
        _ => {
          let BoolFacts::Mk(cm, _za, _mb, cgids, mw, _gv, _me) = facts;
          let (fast_ok, fast_ub) = match (*(cgids)) {
            Lists::Node::Cons(g0, _grest) => {
              let (ok_g, max_g) = gid_bucket_loop(cm, pos_terms, g0, bucket_map_empty(mw), 0);
              let tot = c + max_g;
              let ok_tot = ok_g * field_le_u24(tot);
              let tight_enough = match need_tight {
                0 => { ok_tot } ,
                _ => { ok_tot * UInt32::less_than_fields(tot, tight_cap + 1) } ,
              };
              (tight_enough, tight_enough * tot) } ,
            Lists::Node::Nil => { (0, 0) } ,
          };
          match fast_ok {
            1 => { (1, fast_ub) } ,
            _ => {
              let cliques = build_cliques(facts, pos_terms, (&(Lists::Node::Nil)));
              sum_cliques_ub(cliques, c) } ,
          } } ,
      }
    }

  fn aff_pos_uniform_ones(ts: Lists::List<AffTerm>) -> Field {
      match (*(ts)) {
        Lists::Node::Nil => { 1 } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(_col, v) = t;
          match Fields::is_zero(v - 1) {
            1 => { aff_pos_uniform_ones(rest) } ,
            _ => { 0 } ,
          } } ,
      }
    }

  -- Sound complement check: when `c == 0`, `pos_terms` is a uniform `+1` known `mbool` `pos_mb_id`,
  -- `neg_cols` are pairwise disjoint, and every `n ∈ neg_cols` has `has_dom_d(n, pos_mb_id, 2)`,
  -- then `Σ pos_terms - Σ neg_cols ∈ {0, 1}`.
  fn check_r2b_mbool_dom(facts: BoolFacts, cm: ColMap, entries: Lists::List<MboolEntry>,
        pos_terms: Lists::List<AffTerm>, neg_cols: Lists::List<Field>) -> Field {
      match aff_terms_has_two(pos_terms) * aff_pos_uniform_ones(pos_terms) {
        0 => { 0 } ,
        _ => {
          let (found, pos_mb_id) = mbool_lookup(entries, pos_terms);
          match found {
            0 => { 0 } ,
            _ => { all_pairs_disjoint(facts, neg_cols) * all_has_dom_d(cm, neg_cols, pos_mb_id, 2) } ,
          } } ,
      }
    }

  -- Core sound tight upper bound `M <= 2^24` without multi-var boolean peeling.
  fn aff_nonneg_ub_core(facts: BoolFacts, c: Field, ts: Lists::List<AffTerm>,
        need_tight: Field, tight_cap: Field) -> (Field, Field) {
      let BoolFacts::Mk(cm, zaffs, mbools, _cg, _mw, _gv, mb_entries) = facts;
      let ts1 = aff_drop_zeros(ts, cm);
      match (*(ts1)) {
        Lists::Node::Nil => {
          let ok = field_le_u24(c);
          (ok, ok * c) } ,
        _ => {
          -- Direct `mbool` fast path: if `c == 0` and `ts1 * (ts1 - 1) == 0`, then `ts1 ∈ {0, 1}`.
          let is_direct_mb = match Fields::is_zero(c) {
            1 => { aff_node_in_list(mbools, ts1) } ,
            _ => { 0 } ,
          };
          match is_direct_mb {
            1 => { (1, 1) } ,
            _ => {
              let (ok_p, pos_terms, neg_cols, pos_small, pos_sum, pos_sum_ok) = partition_aff_terms(ts1, cm);
              match ok_p * field_le_u24(c) {
                0 => {  (0, 0) } ,
                _ => {
                  let (ok_ub, ub) = compute_pos_ub(facts, c, pos_terms, pos_sum, pos_sum_ok, need_tight, tight_cap);
                  match ok_ub {
                    0 => {  (0, 0) } ,
                    _ => {
                      match (*(neg_cols)) {
                        Lists::Node::Nil => {  (1, ub) } ,
                        _ => {
                          match field_le_64(c) * pos_small {
                            0 => {  (0, 0) } ,
                            _ => {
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
                                            _ => {  check_r2b_mbool_dom(facts, cm, mb_entries, pos_terms, neg_cols) } ,
                                          } } ,
                                        _ => {  0 } ,
                                      } } ,
                                    _ => {  0 } ,
                                  };
                                  match r2 {
                                    1 => {  (1, 1) } ,
                                    _ => {
                                      let buckets = expand_pos_buckets(pos_terms);
                                      let ok_m = match_all_negs(facts, cm, buckets, neg_cols);
                                      (ok_m, ok_m * ub) } ,
                                  } } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  -- Score peeling `mb ∈ {0, 1}` from `cur` (`cur - mb`) via sorted merge.
  fn score_mbool_peel(cur: Lists::List<AffTerm>, mb: Lists::List<AffTerm>, cm: ColMap,
        neg_h: Field, unexp_h: Field, exact_h: Field) -> (Field, Field) {
      match (*(mb)) {
        Lists::Node::Nil => {
          let ok = 1 - Fields::is_zero(unexp_h);
          (ok, ok * (neg_h * 65536 + unexp_h * 256 + exact_h)) } ,
        Lists::Node::Cons(tm, mbr) => {
          let AffTerm::Mk(km, cm_c) = tm;
          match (*(cur)) {
            Lists::Node::Nil => {
              match Fields::is_zero(cm_c + 1) * cm_is_vbool(cm, km) {
                1 => {  score_mbool_peel(cur, mbr, cm, neg_h, unexp_h, exact_h) } ,
                _ => {  (0, 0) } ,
              } } ,
            Lists::Node::Cons(tc, curr) => {
              let AffTerm::Mk(kc, cc) = tc;
              match Fields::is_zero(kc - km) {
                1 => {
                  let is_vb = cm_is_vbool(cm, km);
                  let is_unexp = 1 - (1 - Fields::is_zero(cc)) * field_le_64(cc) * is_vb;
                  match Fields::is_zero(cc - cm_c) {
                    1 => {
                      let nh1 = neg_h + Fields::is_zero(cc + 1);
                      score_mbool_peel(curr, mbr, cm, nh1, unexp_h + is_unexp, exact_h + 1) } ,
                    _ => {
                      let can_pos = match (1 - Fields::is_zero(cm_c)) * field_le_64(cm_c) * field_le_128(cc) {
                        1 => {  UInt32::less_than_fields(cm_c, cc) } ,
                        _ => {  0 } ,
                      };
                      match can_pos {
                        1 => {  score_mbool_peel(curr, mbr, cm, neg_h, unexp_h + is_unexp, exact_h) } ,
                        _ => {
                          let can_bump = Fields::is_zero(cm_c + 1) * field_le_64(cc + 1) * is_vb;
                          match can_bump {
                            1 => {  score_mbool_peel(curr, mbr, cm, neg_h, unexp_h, exact_h) } ,
                            _ => {  (0, 0) } ,
                          } } ,
                      } } ,
                  } } ,
                _ => {
                  match UInt32::less_than_fields(kc, km) {
                    1 => {  score_mbool_peel(curr, mb, cm, neg_h, unexp_h, exact_h) } ,
                    _ => {
                      match Fields::is_zero(cm_c + 1) * cm_is_vbool(cm, km) {
                        1 => {  score_mbool_peel(cur, mbr, cm, neg_h, unexp_h, exact_h) } ,
                        _ => {  (0, 0) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn pick_best_mbool(cur: Lists::List<AffTerm>, mbools: Lists::List<AffNode>, cm: ColMap,
        best_ok: Field, best_score: Field, best_mb: Lists::List<AffTerm>) -> (Field, Lists::List<AffTerm>) {
      match (*(mbools)) {
        Lists::Node::Nil => {  (best_ok, best_mb) } ,
        Lists::Node::Cons(nd, rest) => {
          let AffNode::Mk(_c, mb) = nd;
          let (ok, sc) = score_mbool_peel(cur, mb, cm, 0, 0, 0);
          let take = match ok {
            1 => {
              match best_ok {
                0 => {  1 } ,
                _ => {  UInt32::less_than_fields(best_score, sc) } ,
              } } ,
            _ => {  0 } ,
          };
          match take {
            1 => {  pick_best_mbool(cur, rest, cm, 1, sc, mb) } ,
            _ => {  pick_best_mbool(cur, rest, cm, best_ok, best_score, best_mb) } ,
          } } ,
      }
    }

  fn peel_mbools_loop(facts: BoolFacts, c: Field, cur: Lists::List<AffTerm>,
        mbools: Lists::List<AffNode>, cm: ColMap, peeled: Field, fuel: Field,
        need_tight: Field, tight_cap: Field) -> (Field, Field) {
      match fuel {
        0 => {  (0, 0) } ,
        _ => {
          let (found, best_mb) = pick_best_mbool(cur, mbools, cm, 0, 0, (&(Lists::Node::Nil)));
          match found {
            0 => {  (0, 0) } ,
            _ => {
              let (ok_sub, cur1) = aff_terms_add(cur, aff_terms_scale(best_mb, 0 - 1), 256);
              match ok_sub {
                0 => {  (0, 0) } ,
                _ => {
                  let p1 = peeled + 1;
                  let (ok_r, ub_r) = aff_nonneg_ub_core(facts, c, cur1, need_tight, tight_cap);
                  match ok_r {
                    1 => {
                      let tot = p1 + ub_r;
                      let ok_ub = field_le_u24(tot);
                      (ok_ub, ok_ub * tot) } ,
                    _ => {  peel_mbools_loop(facts, c, cur1, mbools, cm, p1, fuel - 1, need_tight, tight_cap) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn aff_nonneg_ub(facts: BoolFacts, c: Field, ts: Lists::List<AffTerm>,
        need_tight: Field, tight_cap: Field) -> (Field, Field) {
      let (ok0, ub0) = aff_nonneg_ub_core(facts, c, ts, need_tight, tight_cap);
      match ok0 {
        1 => {  (1, ub0) } ,
        _ => {
          let BoolFacts::Mk(cm, _za, mbools, _cg, _mw, _gv, _me) = facts;
          match (*(mbools)) {
            Lists::Node::Nil => {  (0, 0) } ,
            _ => {
              match field_le_64(c) {
                1 => {
                  let ts1 = aff_drop_zeros(ts, cm);
                  peel_mbools_loop(facts, c, ts1, mbools, cm, 0, 16, need_tight, tight_cap) } ,
                _ => {  (0, 0) } ,
              } } ,
          } } ,
      }
    }

  -- O(|ts|) fast path for `sel * aff` using pre-indexed `gated_vbools[sel]` (`s * b * (b - 1) = 0`).
  fn aff_fast_gated_sum(ts: Lists::List<AffTerm>, cm: ColMap, gvs: Lists::List<Field>, acc: Field) -> (Field, Field) {
      match (*(ts)) {
        Lists::Node::Nil => { (1, acc) } ,
        Lists::Node::Cons(t, rest) => {
          let AffTerm::Mk(col, coeff) = t;
          match cm_is_zvar(cm, col) {
            1 => { aff_fast_gated_sum(rest, cm, gvs, acc) } ,
            _ => {
              let is_vb = 1 - (1 - cm_is_vbool(cm, col)) * (1 - field_in_list(gvs, col));
              let ok_c = is_vb * (1 - Fields::is_zero(coeff)) * field_le_u24(coeff);
              match ok_c {
                0 => { (0, 0) } ,
                _ => {
                  let nacc = acc + coeff;
                  match field_le_u24(nacc) {
                    1 => { aff_fast_gated_sum(rest, cm, gvs, nacc) } ,
                    _ => { (0, 0) } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn aff_fast_gated_ub(cm: ColMap, s: Field, c: Field, ts: Lists::List<AffTerm>) -> (Field, Field) {
      let gvs = cm_get_gvs(cm, s);
      let (is_om, b) = aff_one_minus_pos_var(c, ts);
      match is_om {
        1 => {
          let ok_b = 1 - (1 - cm_is_vbool(cm, b)) * (1 - field_in_list(gvs, b));
          (ok_b, ok_b) } ,
        _ => {
          match field_le_u24(c) {
            1 => { aff_fast_gated_sum(ts, cm, gvs, c) } ,
            _ => { (0, 0) } ,
          } } ,
      }
    }

  fn gcache_get(gcache: Lists::List<GatedEntry>, s: Field, fallback: BoolFacts) -> (Field, BoolFacts) {
      match (*(gcache)) {
        Lists::Node::Nil => { (0, fallback) } ,
        Lists::Node::Cons(ent, rest) => {
          let GatedEntry::Mk(gs, gbf) = ent;
          match Fields::is_zero(gs - s) {
            1 => { (1, gbf) } ,
            _ => { gcache_get(rest, s, fallback) } ,
          } } ,
      }
    }

  fn get_or_build_gated(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field,
        s: Field, fallback: BoolFacts, gcache: Lists::List<GatedEntry>)
        -> (BoolFacts, Lists::List<GatedEntry>) {
      let (hit, cached) = gcache_get(gcache, s, fallback);
      match hit {
        1 => { (cached, gcache) } ,
        _ => {
          let built = build_bool_facts_inner(nodes, zeros, affs, mw, 1, s);
          (built, (&(Lists::Node::Cons(GatedEntry::Mk(s, built), gcache)))) } ,
      }
    }

  -- Check bare affine `a` under gated specialization `s = 1` whenever `a` vanishes at `s = 0`.
  fn try_nonneg_under_gate(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>,
        facts: BoolFacts, rem_gates: Lists::List<Field>,
        c: Field, ts: Lists::List<AffTerm>, ts_drop: Lists::List<AffTerm>,
        need_tight: Field, tight_cap: Field, gcache: Lists::List<GatedEntry>)
        -> (Field, Field, Lists::List<GatedEntry>) {
      match (*(rem_gates)) {
        Lists::Node::Nil => { (0, 0, gcache) } ,
        Lists::Node::Cons(s, rest) => {
          let BoolFacts::Mk(cm, zaffs, _mb, _cg, mw, _gv, _me) = facts;
          let van_z = has_zwo_aff(zaffs, s, c, ts);
          let van_zd = match van_z {
            1 => { 1 } ,
            _ => {
              match has_zwo_aff(zaffs, s, c, ts_drop) {
                1 => { 1 } ,
                _ => { Fields::is_zero(c) * aff_terms_zwo(ts_drop, s, cm) } ,
              } } ,
          };
          match van_zd {
            0 => { try_nonneg_under_gate(nodes, zeros, affs, facts, rest, c, ts, ts_drop, need_tight, tight_cap, gcache) } ,
            _ => {
              let (sub, gc1) = get_or_build_gated(nodes, zeros, affs, mw, s, facts, gcache);
              let (ok_s, ub_s) = aff_nonneg_ub(sub, c, ts, need_tight, tight_cap);
              match ok_s {
                1 => { (1, ub_s, gc1) } ,
                _ => { try_nonneg_under_gate(nodes, zeros, affs, facts, rest, c, ts, ts_drop, need_tight, tight_cap, gc1) } ,
              } } ,
          } } ,
      }
    }

  -- Gated-factor specialization for `sel * rhs` where `sel = +1 * Main(s)` with `s ∈ vbool`:
  -- fast path uses pre-indexed `gated_vbools[s]` in O(|rhs|); slow path builds `gated(s)` when `allow_gate == 1`.
  fn try_gated_mul_dir(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>,
        facts: BoolFacts, sel_id: Field, rhs_id: Field, fuel: Field,
        need_tight: Field, tight_cap: Field, allow_gate: Field, gcache: Lists::List<GatedEntry>)
        -> (Field, Field, Lists::List<GatedEntry>) {
      match prior_aff(affs, sel_id) {
        OptAff::Some(cs, tss) => {
          let BoolFacts::Mk(cm, _za, _mb, _cg, mw, gvs, _me) = facts;
          let (is_s, s) = aff_pos_single_var(cs, tss);
          match is_s * cm_is_vbool(cm, s) {
            0 => { (0, 0, gcache) } ,
            _ => {
              let (ok_f, ub_f) = match prior_aff(affs, rhs_id) {
                OptAff::Some(cr, tsr) => {
                  let (ok0, u0) = aff_fast_gated_ub(cm, s, cr, tsr);
                  let tight_ok = match need_tight {
                    0 => { ok0 } ,
                    _ => { ok0 * UInt32::less_than_fields(u0, tight_cap + 1) } ,
                  };
                  (tight_ok, tight_ok * u0) } ,
                _ => { (0, 0) } ,
              };
              match ok_f {
                1 => { (1, ub_f, gcache) } ,
                _ => {
                  match allow_gate * field_in_list(gvs, s) {
                    0 => { (0, 0, gcache) } ,
                    _ => {
                      let (sub, gc1) = get_or_build_gated(nodes, zeros, affs, mw, s, facts, gcache);
                      let (ok_g, ub_g, _gc_inner) = node_nonneg_ub(
                        nodes, zeros, affs, sub, rhs_id, fuel, need_tight, tight_cap, 0, (&(Lists::Node::Nil)));
                      (ok_g, ub_g, gc1) } ,
                  } } ,
              } } ,
          } } ,
        _ => { (0, 0, gcache) } ,
      }
    }

  fn node_nonneg_ub(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>,
        facts: BoolFacts, id: Field, fuel: Field,
        need_tight: Field, tight_cap: Field, allow_gate: Field, gcache: Lists::List<GatedEntry>)
        -> (Field, Field, Lists::List<GatedEntry>) {
      let (ok_a, ub_a, gc0) = match prior_aff(affs, id) {
        OptAff::Some(c, ts) => {
          let (ok0, u0) = aff_nonneg_ub(facts, c, ts, need_tight, tight_cap);
          match ok0 {
            1 => { (1, u0, gcache) } ,
            _ => {
              match allow_gate {
                0 => { (0, 0, gcache) } ,
                _ => {
                  let BoolFacts::Mk(cm, _za, _mb, _cg, _mw, gvs, _me) = facts;
                  match (*(gvs)) {
                    Lists::Node::Nil => { (0, 0, gcache) } ,
                    _ => {
                      let ts_drop = aff_drop_zeros(ts, cm);
                      try_nonneg_under_gate(nodes, zeros, affs, facts, gvs, c, ts, ts_drop, need_tight, tight_cap, gcache) } ,
                  } } ,
              } } ,
          } } ,
        _ => { (0, 0, gcache) } ,
      };
      match ok_a {
        1 => {  (1, ub_a, gc0) } ,
        _ => {
          match fuel {
            0 => {  (0, 0, gc0) } ,
            _ => {
              match Lists::lookup(nodes, id) {
                SystemDeserializeV7::SysNodeV7::Add(x, y) => {
                  let (ok1, u1, gc1) = node_nonneg_ub(nodes, zeros, affs, facts, x, fuel - 1, need_tight, tight_cap, allow_gate, gc0);
                  match ok1 {
                    1 => {
                      let (ok2, u2, gc2) = node_nonneg_ub(nodes, zeros, affs, facts, y, fuel - 1, need_tight, tight_cap, allow_gate, gc1);
                      let ok = ok2 * field_le_u24(u1 + u2);
                      (ok, ok * (u1 + u2), gc2) } ,
                    _ => {  (0, 0, gc1) } ,
                  } } ,
                SystemDeserializeV7::SysNodeV7::Mul(x, y) => {
                  let (ok_g1, u_g1, gc1) = try_gated_mul_dir(nodes, zeros, affs, facts, x, y, fuel - 1, need_tight, tight_cap, allow_gate, gc0);
                  match ok_g1 {
                    1 => { (1, u_g1, gc1) } ,
                    _ => {
                      let (ok_g2, u_g2, gc2) = try_gated_mul_dir(nodes, zeros, affs, facts, y, x, fuel - 1, need_tight, tight_cap, allow_gate, gc1);
                      match ok_g2 {
                        1 => { (1, u_g2, gc2) } ,
                        _ => {
                          let (ok1, u1, gc3) = node_nonneg_ub(nodes, zeros, affs, facts, x, fuel - 1, need_tight, tight_cap, allow_gate, gc2);
                          match ok1 {
                            1 => {
                              let (ok2, u2, gc4) = node_nonneg_ub(nodes, zeros, affs, facts, y, fuel - 1, need_tight, tight_cap, allow_gate, gc3);
                              let ok = ok2 * field_le_u24(u1 * u2);
                              (ok, ok * (u1 * u2), gc4) } ,
                            _ => {  (0, 0, gc3) } ,
                          } } ,
                      } } ,
                  } } ,
                _ => {  (0, 0, gc0) } ,
              } } ,
          } } ,
      }
    }

  inline fn empty_bool_facts(mw: Field) -> BoolFacts {
      BoolFacts::Mk(col_map_empty(mw), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), mw, (&(Lists::Node::Nil)), (&(Lists::Node::Nil)))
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

  -- Bottom-up O(n) pass over `AppendTree8<Field>` marking nodes referencing any `Main` column (`src == 1`).
  fn build_refs_main(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        acc: &VkDigestV7::AppendTree8<Field>) -> &VkDigestV7::AppendTree8<Field> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let r = match nd {
            SystemDeserializeV7::SysNodeV7::Var(src, _off, _idx) => {  Fields::is_zero(src - 1) } ,
            SystemDeserializeV7::SysNodeV7::Add(a, b) => {
              1 - (1 - VkDigestV7::tree8_get(acc, a)) * (1 - VkDigestV7::tree8_get(acc, b)) } ,
            SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
              1 - (1 - VkDigestV7::tree8_get(acc, a)) * (1 - VkDigestV7::tree8_get(acc, b)) } ,
            SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
              1 - (1 - VkDigestV7::tree8_get(acc, a)) * (1 - VkDigestV7::tree8_get(acc, b)) } ,
            SystemDeserializeV7::SysNodeV7::Neg(a) => {  VkDigestV7::tree8_get(acc, a) } ,
            _ => {  0 } ,
          };
          build_refs_main(rest, VkDigestV7::tree8_push(acc, r, 0)) } ,
      }
    }

  fn args_ref_main(refs: &VkDigestV7::AppendTree8<Field>, args: Lists::List<Field>) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(a, rest) => {
          match VkDigestV7::tree8_get(refs, a) {
            1 => {  1 } ,
            _ => {  args_ref_main(refs, rest) } ,
          } } ,
      }
    }

  fn lookups_ref_main_arg(refs: &VkDigestV7::AppendTree8<Field>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(_mid, args) = lk;
          match args_ref_main(refs, args) {
            1 => {  1 } ,
            _ => {  lookups_ref_main_arg(refs, rest) } ,
          } } ,
      }
    }

  -- Prove `node[id] ∈ [0, ub]` with cached `(has_lite, fl, has_full, ff, gcache)`.
  -- When `need_tight == 1`, requires `ub <= tight_cap` to accept the lite fast path before escalating to full.
  fn prove_node_ub_cached(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field,
        id: Field, need_tight: Field, tight_cap: Field,
        has_l: Field, fl: BoolFacts, has_f: Field, ff: BoolFacts, gcache: Lists::List<GatedEntry>)
        -> (Field, Field, Field, BoolFacts, Field, BoolFacts, Lists::List<GatedEntry>) {
      match has_f {
        1 => {
          let (ok, ub, gc1) = node_nonneg_ub(nodes, zeros, affs, ff, id, 64, need_tight, tight_cap, 1, gcache);
          (ok, ub, has_l, fl, 1, ff, gc1) } ,
        _ => {
          let fl1 = match has_l {
            1 => { fl } ,
            _ => { build_bool_facts_lite(nodes, zeros, affs, mw) } ,
          };
          let (ok_l, ub_l, _gc_l) = node_nonneg_ub(nodes, zeros, affs, fl1, id, 64, need_tight, tight_cap, 0, (&(Lists::Node::Nil)));
          let accept_l = match need_tight {
            0 => { ok_l } ,
            _ => { ok_l * UInt32::less_than_fields(ub_l, tight_cap + 1) } ,
          };
          match accept_l {
            1 => { (1, ub_l, 1, fl1, 0, ff, gcache) } ,
            _ => {
              let ff1 = build_bool_facts(nodes, zeros, affs, mw);
              let (ok_f, ub_f, gc1) = node_nonneg_ub(nodes, zeros, affs, ff1, id, 64, need_tight, tight_cap, 1, gcache);
              (ok_f, ub_f, 1, fl1, 1, ff1, gc1) } ,
          } } ,
      }
    }

  -- Single fused lookup pass for a non-canonical circuit: computes `(pulls, send_sum)`,
  -- checks explicit forbidden `MEMSEG = 16`, checks dynamic `args[0] < 16` (and `<= 1`
  -- on multi-shard), detects unsegmented `ROM = 2` width, and enforces multi-shard
  -- `rom_send_sum <= 2^24`, building `BoolFacts` (lite/full) AT MOST ONCE per circuit.
  fn analyze_noncanon_lks(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        zeros: Lists::List<Field>, affs: &VkDigestV7::AppendTree8<&OptAff>, mw: Field,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>, multi_shard: Field,
        has_l: Field, fl: BoolFacts, has_f: Field, ff: BoolFacts, gcache: Lists::List<GatedEntry>,
        pulls: Field, send_sum: Field, rom_send_sum: Field,
        dyn_memseg_bad: Field, unseg_rom_ok: Field, unseg_has_w: Field, unseg_w: Field)
        -> (Field, Field, Field, Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {
          (pulls, send_sum, dyn_memseg_bad, unseg_rom_ok * unseg_has_w, unseg_rom_ok * unseg_has_w * unseg_w) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let (is_mc, mc) = aff_as_const(prior_aff(affs, mid));
          match is_mc * Fields::is_zero(mc) {
            1 => {
              -- `mConst == 0`: skip row weight, forbidden-memseg, and multi-shard ROM checks;
              -- an unsegmented ROM circuit cannot have zero-mult lookups (`circuit_unseg_rom_loop`).
              analyze_noncanon_lks(nodes, zeros, affs, mw, rest, multi_shard,
                has_l, fl, has_f, ff, gcache, pulls, send_sum, rom_send_sum, dyn_memseg_bad, 0, 0, 0) } ,
            _ => {
              -- Non-zero multiplicity MUST have non-empty `args` (explicit forbidden `MEMSEG` ban).
              let Lists::Node::Cons(a0, r1) = (*(args));
              let (is_c0, c0) = aff_as_const(prior_aff(affs, a0));
              assert_eq!(is_c0 * Fields::is_zero(c0 - 16), 0,
                "vk: forbidden non-canonical MEMSEG = 16 lookup");

              -- Dynamic `args[0]` check: prove `a0 < 16` (and check `a0 <= 1` for multi-shard receive skip).
              let (ch_ok16, ch_is_bool, has_l1, fl1, has_f1, ff1, gc1) = match is_c0 {
                1 => { (1, 0, has_l, fl, has_f, ff, gcache) } ,
                _ => {
                  -- On multi-shard with receive pull (`-Main(cur)`), try tight_cap = 1 first so `ch ∈ {0,1}` is proven!
                  let ch_cap = match multi_shard * node_is_neg_main_cur(nodes, mid) {
                    1 => { 1 } ,
                    _ => { 15 } ,
                  };
                  let (ok_ch, ub_ch, hl1, fl_n, hf1, ff_n, gc_n) = prove_node_ub_cached(
                    nodes, zeros, affs, mw, a0, 1, ch_cap, has_l, fl, has_f, ff, gcache);
                  let lt16 = ok_ch * field_lt_16(ub_ch);
                  let is_b = ok_ch * (Fields::is_zero(ub_ch) + Fields::is_zero(ub_ch - 1));
                  (lt16, is_b, hl1, fl_n, hf1, ff_n, gc_n) } ,
              };
              let dyn_bad1 = 1 - (1 - dyn_memseg_bad) * ch_ok16;
              assert_eq!(multi_shard * dyn_bad1, 0,
                "batch: multi-shard batch not allowed for unsegmented ROM / dynamic MEMSEG circuit");

              -- Row weight & non-negativity of `mid` (only needed when `a0` is dynamic, `CALL=1`, or `ROM=2`).
              let relevant_ch = (1 - is_c0) + is_c0 * (Fields::is_zero(c0 - 1) + Fields::is_zero(c0 - 2));
              let (m_ok_nn, m_ub, pulls1, send_sum1, has_l2, fl2, has_f2, ff2, gc2) = match relevant_ch {
                0 => { (0, 0, pulls, send_sum, has_l1, fl1, has_f1, ff1, gc1) } ,
                _ => {
                  match is_mc * Fields::is_zero(mc - 1) {
                    1 => { (1, 1, pulls, send_sum + 1, has_l1, fl1, has_f1, ff1, gc1) } ,
                    _ => {
                      match node_is_neg_main_cur(nodes, mid) {
                        1 => { (0, 0, pulls + 1, send_sum, has_l1, fl1, has_f1, ff1, gc1) } ,
                        _ => {
                          let (ok_m, ub_m, hl2, fl_m, hf2, ff_m, gc_m) = prove_node_ub_cached(
                            nodes, zeros, affs, mw, mid, 0, 16777216, has_l1, fl1, has_f1, ff1, gc1);
                          -- If naive sum would push `send_sum` over 2^24, retry tight!
                          let (ok_m2, ub_m2, hl3, fl_m2, hf3, ff_m2, gc_m2) = match ok_m * (1 - field_le_u24(send_sum + ub_m)) {
                            1 => {
                              prove_node_ub_cached(nodes, zeros, affs, mw, mid, 1, 16777216, hl2, fl_m, hf2, ff_m, gc_m) } ,
                            _ => { (ok_m, ub_m, hl2, fl_m, hf2, ff_m, gc_m) } ,
                          };
                          match ok_m2 {
                            1 => { (1, ub_m2, pulls, send_sum + ub_m2, hl3, fl_m2, hf3, ff_m2, gc_m2) } ,
                            _ => { (0, 0, pulls + 1, send_sum, hl3, fl_m2, hf3, ff_m2, gc_m2) } ,
                          } } ,
                      } } ,
                  } } ,
              };

              -- Unsegmented `ROM = 2` circuit width tracking (matches `circuit_unseg_rom_loop`).
              let (u_ok1, u_hw1, u_w1) = match unseg_rom_ok * is_c0 * Fields::is_zero(c0 - 2) * (1 - m_ok_nn) {
                0 => { (0, 0, 0) } ,
                _ => {
                  match (*(r1)) {
                    Lists::Node::Cons(a1, r2) => {
                      match (*(r2)) {
                        Lists::Node::Cons(_a2, r3) => {
                          let (ok1, wv) = aff_as_const(prior_aff(affs, a1));
                          let len = 3 + Lists::length(r3);
                          let hdr_ok = ok1 * Fields::is_zero(wv + 3 - len);
                          let w_match = hdr_ok * (1 - unseg_has_w * (1 - Fields::is_zero(wv - unseg_w)));
                          (w_match, w_match, w_match * wv) } ,
                        _ => { (0, 0, 0) } ,
                      } } ,
                    _ => { (0, 0, 0) } ,
                  } } ,
              };

              -- Multi-shard unsegmented ROM check (matches `circuit_unseg_rom_lks_loop`).
              let rom_send1 = match multi_shard {
                0 => { rom_send_sum } ,
                _ => {
                  let skip_rom = is_c0 * (1 - Fields::is_zero(c0 - 2)) + (1 - is_c0) * ch_is_bool;
                  match skip_rom {
                    1 => { rom_send_sum } ,
                    _ => {
                      -- If `mid` was `-Main(cur)` we didn't check `zvars` yet; check via `prove_node_ub_cached` if needed!
                      let (ok_r, ub_r) = match m_ok_nn {
                        1 => { (1, m_ub) } ,
                        _ => {
                          let (ok_z, ub_z, _hl, _fl, _hf, _ff, _gc) = prove_node_ub_cached(
                            nodes, zeros, affs, mw, mid, 0, 16777216, has_l2, fl2, has_f2, ff2, gc2);
                          (ok_z, ub_z) } ,
                      };
                      let rs1 = rom_send_sum + ub_r;
                      assert_eq!(ok_r * field_le_u24(rs1), 1,
                        "batch: multi-shard batch not allowed for unsegmented ROM circuit");
                      rs1 } ,
                  } } ,
              };

              analyze_noncanon_lks(nodes, zeros, affs, mw, rest, multi_shard,
                has_l2, fl2, has_f2, ff2, gc2, pulls1, send_sum1, rom_send1, dyn_bad1, u_ok1, u_hw1, u_w1) } ,
          } } ,
      }
    }

  -- Single-pass system circuit admission: computes `(weights, rom_widths, has_canon, has_dyn_memseg)`.
  fn analyze_circuits(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>, multi_shard: Field)
        -> (Lists::List<Field>, Lists::List<Field>, Field, Field) {
      match (*(circuits)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), 0, 0) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, _nc, zeros, _md, lks, _k, mw, _pw, ph, _s2w) = circ;
          -- Enforce `lks.len < 2^24` (`lookups_ok`).
          let lb = Goldilocks::gl_to_bytes(Lists::length(lks));
          assert_eq!(UInt8::to_field(lb[3]) + UInt8::to_field(lb[4]) + UInt8::to_field(lb[5]) +
            UInt8::to_field(lb[6]) + UInt8::to_field(lb[7]), 0);

          let (wt, is_canon, canon_w, dyn_bad) = match (*(lks)) {
            Lists::Node::Nil => { (1, 0, 0, 0) } ,
            _ => {
              let none_ref = &(OptAff::None);
              let affs = build_affs(nodes, VkDigestV7::tree8_empty(none_ref), none_ref);
              let (found_c, w_c) = circuit_memseg_width(circ, affs);
              match found_c {
                1 => {
                  let k = rom_lanes_of(w_c);
                  let lcount = Lists::length(lks);
                  let wt_c = match Fields::is_zero(lcount - (k + 2)) * Fields::is_zero(mw - (1 + k * (w_c + 2))) {
                    1 => { k } ,
                    _ => { 1 } ,
                  };
                  (wt_c, 1, w_c, 0) } ,
                _ => {
                  let _prep_ok = match multi_shard * (1 - Fields::is_zero(ph)) {
                    1 => {
                      let refs = build_refs_main(nodes, VkDigestV7::tree8_empty(0));
                      assert_eq!(lookups_ref_main_arg(refs, lks), 0,
                        "batch: multi-shard batch not allowed for witness-valued preprocessed circuit");
                      1 } ,
                    _ => { 1 } ,
                  };
                  let ef = empty_bool_facts(mw);
                  let (pulls, send_sum, d_bad, found_urom, w_urom) = analyze_noncanon_lks(
                    nodes, zeros, affs, mw, lks, multi_shard,
                    0, ef, 0, ef, (&(Lists::Node::Nil)), 0, 0, 0, 0, Fields::is_zero(ph), 0, 0);
                  let raw = pulls + overflow_weight_of(send_sum);
                  let w_fn = call_pull_weight(raw);
                  assert_eq!(Fields::is_zero(w_fn), 0, "vk: circuit exceeds max vectorization lanes (16)");
                  let wt_nc = match found_urom {
                    1 => {
                      let k = rom_lanes_of(w_urom);
                      match Fields::is_zero(Lists::length(lks) - k) * Fields::is_zero(mw - (1 + k * (w_urom + 2))) {
                        1 => { field_max(k, w_fn) } ,
                        _ => { w_fn } ,
                      } } ,
                    _ => { w_fn } ,
                  };
                  (wt_nc, 0, 0, d_bad) } ,
              } } ,
          };
          let (w_tail, rw_tail, hc_tail, db_tail) = analyze_circuits(rest, multi_shard);
          let rw_out = match is_canon {
            1 => { add_field_uniq(rw_tail, canon_w) } ,
            _ => { rw_tail } ,
          };
          ((&(Lists::Node::Cons(wt, w_tail))), rw_out,
           1 - (1 - is_canon) * (1 - hc_tail),
           1 - (1 - dyn_bad) * (1 - db_tail)) } ,
      }
    }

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

  -- Unified single-pass Protocol `v7` ROM / `MEMSEG` / `MAX_BATCH_ROWS = 2^39` admission gate,
  -- enforcing 100% of `assert_batch_bounds`, `assert_closure_pairs`, `assert_no_forbidden_memseg`,
  -- `assert_closure_widths_ok`, and `assert_unsegmented_rom_shards_ok` in ONE circuit pass.
  fn assert_system_rom_admission(sys: SystemDeserializeV7::SysV7,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        messages: Lists::List<ProofDeserializeV7::BatchMessageV7>) -> Field {
      let SystemDeserializeV7::SysV7::Mk(_params, _seed, _shape, circuits, _commit, _prep_indices) = sys;
      let n_headers = Lists::length(headers);
      let multi_shard = 1 - Fields::is_zero(n_headers - 1);
      let (weights, rom_widths, has_canon, has_dyn_memseg) = analyze_circuits(circuits, multi_shard);
      assert_eq!(has_canon * has_dyn_memseg, 0,
        "vk: forbidden non-canonical MEMSEG = 16 lookup");
      let _rows = batch_rows(weights, headers, 0);
      assert_eq!(assert_closure_pairs(messages, 0, 0), 1);
      let pairs = assert_closure_widths_loop(messages, rom_widths, 0);
      let max_pairs = n_headers * Lists::length(rom_widths);
      assert_eq!(UInt32::less_than_fields(pairs, max_pairs + 1), 1);
      1
    }
}
⟧

end MultiStark.V7

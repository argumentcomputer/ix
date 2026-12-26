import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Dense Verifying-Key Deserializer (`SystemDeserializeV7`)

Dense verifying-key layout version `8` for Protocol `v7` (`F9 00`, `Fp^5 = Fp[X]/(X^5 - 3)`,
RFC 7693 `BLAKE2b-512`, `FriBatching::Tensor`, mandatory Stage-1 pinning):
- `u16 key_layout_version = 8`
- `u16 extension_degree = 5`
- `u16 fri_batching = 1` (`Tensor`)
- `64 B vk_digest_64` (`BLAKE2b-512`, `personal = "ix/v7/vk/digest\0"`)
- `8 × u16` params (`log_blowup, cap_height, log_final_poly_len, max_log_arity,
  num_queries, commit_pow_bits, query_pow_bits, stage_1_pinning = 1`)
- `u16 circuit_count`, per-circuit compact DAG records (`Public(idx < 20)`, `s2w = gslots * 5`)
- trailer (`u8 flag`, optional `u16 cap_len = 1` + `64 B Digest64`, `u16 × circuit_count` prep indices).
Recomputes `VkDigestV7::assert_digest`, checks `V7_ROUND_BUDGET` (`432_345_563_724_251_136`) at
`V7_MAX_LIST_SIZE = 14`, and builds exact 89-byte `v7` challenger seed + `observe_shape` limbs. -/

namespace MultiStark.V7

def systemDeserializeV7 : Aiur.Modules.Program Nat := aiur⟦
module SystemDeserializeV7 {
  enum SysNodeV7 {
      Const(Field),
      Var(Field, Field, Field),
      Public(Field),
      IsFirstRow,
      IsLastRow,
      IsTransition,
      Add(Field, Field),
      Sub(Field, Field),
      Mul(Field, Field),
      Neg(Field)
    }

  enum SysLookupV7 { Mk(Field, Lists::List<Field>) }

  enum SysCircuitV7 {
      Mk(Lists::List<SysNodeV7>, Field, Lists::List<Field>, Field, Lists::List<SysLookupV7>,
         Field, Field, Field, Field, Field)
    }

  enum SysParamsV7 { Mk(Field, Field, Field, Field, Field, Field, Field, Field) }

  enum OptCommitV7 { NoCommit, SomeCommit(ProofDeserializeV7::MerkleCap64) }

  enum OptIdxV7 { NoIdx, SomeIdx(Field) }

  -- `(params, seed_bytes, shape_limbs, circuits, prep_commit, prep_indices)`
  enum SysV7 {
      Mk(SysParamsV7, Bytes::Stream, Lists::List<UInt64::U64>, Lists::List<SysCircuitV7>,
         OptCommitV7, Lists::List<OptIdxV7>)
    }

  inline fn read_vk_u8(s: Bytes::Stream) -> (UInt8::U8, Bytes::Stream) {
      match (*(s)) {
        Lists::Node::Cons(byte, rest) => {  (byte, rest) } ,
      }
    }

  inline fn read_vk_tag(s: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b, rest) = read_vk_u8(s);
      (UInt8::to_field(b), rest)
    }

  fn read_vk_u16(s: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (b0, s0) = read_vk_u8(s);
      let (b1, s1) = read_vk_u8(s0);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1), s1)
    }

  fn read_vk_u16_limb(s: Bytes::Stream) -> (Field, UInt64::U64, Bytes::Stream) {
      let (b0, s0) = read_vk_u8(s);
      let (b1, s1) = read_vk_u8(s0);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1),
       [b0, b1,
        UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0],
       s1)
    }

  fn read_vk_u32_limb(s: Bytes::Stream) -> (Field, UInt64::U64, Bytes::Stream) {
      let (b0, s0) = read_vk_u8(s); let (b1, s1) = read_vk_u8(s0);
      let (b2, s2) = read_vk_u8(s1); let (b3, s3) = read_vk_u8(s2);
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
        + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3),
       [b0, b1, b2, b3,
        UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0],
       s3)
    }

  fn read_vk_u64(s: Bytes::Stream) -> (UInt64::U64, Bytes::Stream) {
      let (b0, s0) = read_vk_u8(s); let (b1, s1) = read_vk_u8(s0);
      let (b2, s2) = read_vk_u8(s1); let (b3, s3) = read_vk_u8(s2);
      let (b4, s4) = read_vk_u8(s3); let (b5, s5) = read_vk_u8(s4);
      let (b6, s6) = read_vk_u8(s5); let (b7, s7) = read_vk_u8(s6);
      ([b0, b1, b2, b3, b4, b5, b6, b7], s7)
    }

  fn read_field(i: Bytes::Stream) -> (Field, Bytes::Stream) {
      let (u, j) = read_vk_u64(i);
      assert_eq!(Goldilocks::gl_lt_p(u), 1);
      let hi6 = UInt8::to_field(u[2]) + UInt8::to_field(u[3])
        + UInt8::to_field(u[4]) + UInt8::to_field(u[5])
        + UInt8::to_field(u[6]) + UInt8::to_field(u[7]);
      assert_eq!(Fields::is_zero(hi6), 0, "vk v7: ConstBig must exceed 0xFFFF");
      (Goldilocks::gl_val(u), j)
    }

  inline fn read_vk_digest64(i: Bytes::Stream) -> (ProofDeserializeV7::Digest64, Bytes::Stream) {
      let (w0, j0) = read_vk_u64(i);
      let (w1, j1) = read_vk_u64(j0);
      let (w2, j2) = read_vk_u64(j1);
      let (w3, j3) = read_vk_u64(j2);
      let (w4, j4) = read_vk_u64(j3);
      let (w5, j5) = read_vk_u64(j4);
      let (w6, j6) = read_vk_u64(j5);
      let (w7, j7) = read_vk_u64(j6);
      ([w0, w1, w2, w3, w4, w5, w6, w7], j7)
    }

  fn read_vk_cap_n(i: Bytes::Stream, n: Field) -> (ProofDeserializeV7::MerkleCap64, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_vk_digest64(i);
          let (rest, j2) = read_vk_cap_n(j, n - 1);
          ((&(Lists::Node::Cons((&(x)), rest))), j2) } ,
      }
    }

  fn read_nodes_n(i: Bytes::Stream, n: Field, node_idx: Field, pw: Field, mw: Field)
        -> (Lists::List<SysNodeV7>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (tag, i1) = read_vk_tag(i);
          match tag {
            0 => {
              let (c, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Const(c), rest))), i3) } ,
            1 => {
              let (c, i2) = read_field(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Const(c), rest))), i3) } ,
            2 => {
              let (idx, i2) = read_vk_tag(i1);
              -- `num_publics = 4 * 5 = 20` for `Goldilocks^5`.
              assert_eq!(UInt32::less_than_fields(idx, 20), 1,
                "vk v7: public input index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Public(idx), rest))), i3) } ,
            3 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::IsFirstRow, rest))), i3) } ,
            4 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::IsLastRow, rest))), i3) } ,
            5 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::IsTransition, rest))), i3) } ,
            6 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk v7: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk v7: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Add(a, b), rest))), i4) } ,
            7 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk v7: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk v7: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Sub(a, b), rest))), i4) } ,
            8 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk v7: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk v7: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Mul(a, b), rest))), i4) } ,
            9 => {
              let (a, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk v7: expression child must precede its parent");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Neg(a), rest))), i3) } ,
            10 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk v7: preprocessed column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(0, 0, idx), rest))), i3) } ,
            11 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk v7: preprocessed column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(0, 1, idx), rest))), i3) } ,
            12 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk v7: main column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(1, 0, idx), rest))), i3) } ,
            13 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk v7: main column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(1, 1, idx), rest))), i3) } ,
            14 => {
              let (idx, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(2, 0, idx), rest))), i3) } ,
            15 => {
              let (idx, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNodeV7::Var(2, 1, idx), rest))), i3) } ,
          } } ,
      }
    }

  fn read_node_ids_n(i: Bytes::Stream, n: Field) -> (Lists::List<Field>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (id, i1) = read_vk_u16(i);
          let (rest, i2) = read_node_ids_n(i1, n - 1);
          ((&(Lists::Node::Cons(id, rest))), i2) } ,
      }
    }

  inline fn read_sys_lookup(i: Bytes::Stream) -> (SysLookupV7, Bytes::Stream) {
      let (m, i1) = read_vk_u16(i);
      let (ac, i2) = read_vk_u16(i1);
      let (args, i3) = read_node_ids_n(i2, ac);
      (SysLookupV7::Mk(m, args), i3)
    }

  fn read_sys_lookups_n(i: Bytes::Stream, n: Field) -> (Lists::List<SysLookupV7>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_sys_lookup(i);
          let (rest, j2) = read_sys_lookups_n(j, n - 1);
          ((&(Lists::Node::Cons(x, rest))), j2) } ,
      }
    }

  fn lookup_groups_count(n: Field, rem: Field, k: Field) -> Field {
      match n {
        0 => {  0 } ,
        _ => {  match rem {
          0 => {  1 + lookup_groups_count(n - 1, k - 1, k) } ,
          _ => {  lookup_groups_count(n - 1, rem - 1, k) } ,
        } } ,
      }
    }

  inline fn byte_popcount(b: UInt8::U8) -> Field {
      let bits = UInt8::bit_decomposition(b);
      bits[0] + bits[1] + bits[2] + bits[3] + bits[4] + bits[5] + bits[6] + bits[7]
    }

  -- Content-addressed `(deg, tdeg)` pair padded to width 3 so it reuses `<ROM:3>`
  -- (zero new ROM circuits, ~20 unique pairs across an entire VK) and cuts
  -- `AppendTree8` lookups & pushes in half vs separate `degs` + `tdegs` trees.
  enum DegPair { Mk(Field, Field, Field) }

  inline fn prior_deg_pair(dt: &VkDigestV7::AppendTree8<&DegPair>, n: Field, child: Field) -> (Field, Field) {
      assert_eq!(UInt32::less_than_fields(child, n), 1, "vk v7: invalid degree reference");
      let DegPair::Mk(d, td, _pad) = *(VkDigestV7::tree8_get(dt, child));
      (d, td)
    }

  -- Single fused pass over `nodes`: computes `(deg, tdeg)` via O(1)-depth `AppendTree8<&DegPair>`,
  -- enforces `s2w` column bounds, lookup-prefix (`idx < lp`) restrictions, and tracks `plain_len`.
  fn node_deg_tdeg(nd: SysNodeV7, dt: &VkDigestV7::AppendTree8<&DegPair>,
        n: Field, s2w: Field, in_prefix: Field) -> (Field, Field, Field) {
      match nd {
        SysNodeV7::Const(_v) => {  (0, 0, 0) } ,
        SysNodeV7::Var(src, _off, col) => {
          let is_s2 = Fields::is_zero(src - 2);
          let _s2_ok = match is_s2 {
            1 => {
              assert_eq!(in_prefix, 0, "vk v7: stage-2 column in lookup prefix");
              assert_eq!(UInt32::less_than_fields(col, s2w), 1,
                "vk v7: stage-2 column index out of bounds");
              1 } ,
            _ => { 1 } ,
          };
          (1, 0, is_s2) } ,
        SysNodeV7::Public(_i) => {
          assert_eq!(in_prefix, 0, "vk v7: public input in lookup prefix");
          (0, 0, 1) } ,
        SysNodeV7::IsFirstRow => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix");
          (1, 0, 0) } ,
        SysNodeV7::IsLastRow => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix");
          (1, 0, 0) } ,
        SysNodeV7::IsTransition => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix");
          (0, 1, 0) } ,
        SysNodeV7::Add(a, b) => {
          let (da, ta) = prior_deg_pair(dt, n, a);
          let (db, tb) = prior_deg_pair(dt, n, b);
          (BatchVerifierV7::field_max(da, db), BatchVerifierV7::field_max(ta, tb), 0) } ,
        SysNodeV7::Sub(a, b) => {
          let (da, ta) = prior_deg_pair(dt, n, a);
          let (db, tb) = prior_deg_pair(dt, n, b);
          (BatchVerifierV7::field_max(da, db), BatchVerifierV7::field_max(ta, tb), 0) } ,
        SysNodeV7::Mul(a, b) => {
          let (da, ta) = prior_deg_pair(dt, n, a);
          let (db, tb) = prior_deg_pair(dt, n, b);
          let d = da + db;
          let td = ta + tb;
          UInt32::from_field(d);
          UInt32::from_field(td);
          (d, td, 0) } ,
        SysNodeV7::Neg(a) => {
          let (da, ta) = prior_deg_pair(dt, n, a);
          (da, ta, 0) } ,
      }
    }

  fn build_degs_tdegs(nodes: Lists::List<SysNodeV7>,
        dt: &VkDigestV7::AppendTree8<&DegPair>, zero_dp: &DegPair,
        idx: Field, lp: Field, s2w: Field, max_d: Field, max_t: Field,
        plain_done: Field, plain_len: Field)
        -> (&VkDigestV7::AppendTree8<&DegPair>, Field, Field, Field) {
      match (*(nodes)) {
        Lists::Node::Nil => {
          let pl = match plain_done {
            1 => { plain_len } ,
            _ => { idx } ,
          };
          (dt, max_d, max_t, pl) } ,
        Lists::Node::Cons(nd, rest) => {
          let in_pref = UInt32::less_than_fields(idx, lp);
          let (d, td, stops_plain) = node_deg_tdeg(nd, dt, idx, s2w, in_pref);
          let (pd1, pl1) = match plain_done {
            1 => { (1, plain_len) } ,
            _ => {
              match stops_plain {
                1 => { (1, idx) } ,
                _ => { (0, 0) } ,
              } } ,
          };
          let dp = &(DegPair::Mk(d, td, 0));
          build_degs_tdegs(rest,
            VkDigestV7::tree8_push(dt, dp, zero_dp),
            zero_dp,
            idx + 1, lp, s2w,
            BatchVerifierV7::field_max(max_d, d),
            BatchVerifierV7::field_max(max_t, td),
            pd1, pl1) } ,
      }
    }

  fn check_zeros(zeros: Lists::List<Field>,
        dt: &VkDigestV7::AppendTree8<&DegPair>,
        n: Field, plain_len: Field, cap: Field, acc: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(z, rest) => {
          assert_eq!(UInt32::less_than_fields(z, plain_len), 1,
            "vk v7: zero constraint outside plain prefix");
          let (d, td) = prior_deg_pair(dt, n, z);
          assert_eq!(UInt32::less_than_fields(td, cap), 1,
            "vk v7: zero constraint exceeds quotient degree");
          check_zeros(rest, dt, n, plain_len, cap, BatchVerifierV7::field_max(acc, d)) } ,
      }
    }

  fn args_max_deg(args: Lists::List<Field>, dt: &VkDigestV7::AppendTree8<&DegPair>, n: Field, acc: Field) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(a, rest) => {
          let (d, _td) = prior_deg_pair(dt, n, a);
          args_max_deg(rest, dt, n, BatchVerifierV7::field_max(acc, d)) } ,
      }
    }

  fn lookup_group_pass1(lks: Lists::List<SysLookupV7>, rem: Field, dt: &VkDigestV7::AppendTree8<&DegPair>,
        n: Field, sum: Field) -> (Lists::List<SysLookupV7>, Lists::List<Field>, Field) {
      match rem {
        0 => {  (lks, (&(Lists::Node::Nil)), sum) } ,
        _ => {
          match (*(lks)) {
            Lists::Node::Nil => {  (lks, (&(Lists::Node::Nil)), sum) } ,
            Lists::Node::Cons(lk, rest) => {
              let SysLookupV7::Mk(_m, args) = lk;
              let md_l = args_max_deg(args, dt, n, 0);
              let s1 = sum + md_l;
              UInt32::from_field(s1);
              let (after, mds, total) = lookup_group_pass1(rest, rem - 1, dt, n, s1);
              (after, (&(Lists::Node::Cons(md_l, mds))), total) } ,
          } } ,
      }
    }

  fn lookup_group_pass2(lks: Lists::List<SysLookupV7>, mds: Lists::List<Field>, dt: &VkDigestV7::AppendTree8<&DegPair>,
        n: Field, total: Field, best: Field) -> Field {
      match (*(mds)) {
        Lists::Node::Nil => {  best } ,
        Lists::Node::Cons(md_l, mrest) => {
          let Lists::Node::Cons(lk, lrest) = (*(lks));
          let SysLookupV7::Mk(m, _args) = lk;
          let (dm, _tm) = prior_deg_pair(dt, n, m);
          let term = dm + (total - md_l);
          UInt32::from_field(term);
          lookup_group_pass2(lrest, mrest, dt, n, total, BatchVerifierV7::field_max(best, term)) } ,
      }
    }

  fn derive_lookup_deg(lks: Lists::List<SysLookupV7>, k: Field, dt: &VkDigestV7::AppendTree8<&DegPair>,
        n: Field, best: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  best } ,
        Lists::Node::Cons(_lk, _rest) => {
          let (after, mds, total) = lookup_group_pass1(lks, k, dt, n, 0);
          let prod_term = total + 1;
          UInt32::from_field(prod_term);
          let b1 = BatchVerifierV7::field_max(best, prod_term);
          let b2 = lookup_group_pass2(lks, mds, dt, n, total, b1);
          derive_lookup_deg(after, k, dt, n, b2) } ,
      }
    }

  fn validate_sys_circuit(nodes: Lists::List<SysNodeV7>, ncount: Field, lp: Field, zeros: Lists::List<Field>,
        lks: Lists::List<SysLookupV7>, k: Field, md: Field, s2w: Field) -> (Field, Field, Field) {
      let qd = BatchVerifierV7::quotient_degree_of(md);
      let cap = qd + 1;
      assert_eq!(UInt32::less_than_fields(md, cap + 1), 1,
        "vk v7: max_constraint_degree exceeds quotient capacity");
      let zero_dp = &(DegPair::Mk(0, 0, 0));
      let empty = VkDigestV7::tree8_empty(zero_dp);
      let (dt, max_d, max_t, plain_len) =
        build_degs_tdegs(nodes, empty, zero_dp, 0, lp, s2w, 0, 0, 0, 0);
      let user_md = check_zeros(zeros, dt, ncount, plain_len, cap, 0);
      let lkp_md = derive_lookup_deg(lks, k, dt, ncount, 1);
      let expected_md = BatchVerifierV7::field_max(user_md, lkp_md);
      assert_eq!(md, expected_md, "vk v7: max_constraint_degree does not match derived");
      (max_d, max_t, user_md)
    }

  fn u64_max(a: UInt64::U64, b: UInt64::U64) -> UInt64::U64 {
      match BatchVerifierV7::bytes8_le(a, b) {
        1 => {  b } ,
        _ => {  a } ,
      }
    }

  fn circuit_zeta_ub(max_d: Field, max_t: Field, k: Field, qd: Field, n_val: Field) -> (UInt64::U64, Field) {
      let n64 = Goldilocks::gl_to_bytes(n_val);
      let nm1 = Goldilocks::gl_to_bytes(n_val - 1);
      let (dn, ok1) = BatchVerifierV7::checked_mul(Goldilocks::gl_to_bytes(max_d), n64);
      let (tn, ok2) = BatchVerifierV7::checked_mul(Goldilocks::gl_to_bytes(max_t), nm1);
      let (node_ub, ok3) = BatchVerifierV7::checked_add(dn, tn);
      let base_ub = u64_max(node_ub, n64);
      let (lhs, ok4) = BatchVerifierV7::checked_mul(Goldilocks::gl_to_bytes(k + 1), base_ub);
      let (rhs, ok5) = BatchVerifierV7::checked_mul(n64, Goldilocks::gl_to_bytes(qd + 1));
      (u64_max(lhs, rhs), ok1 * ok2 * ok3 * ok4 * ok5)
    }

  -- Enforce Protocol `v7` 128-bit PQ QROM-Q1 `V7_ROUND_BUDGET = 432_345_563_724_251_136`
  -- at worst-case Johnson list size `L = 14`.
  fn assert_pinning_budget_v7(zb: UInt64::U64, num_circuits: Field, max_cb: Field,
        len_bound: Field, log_blowup: Field) -> Field {
      let l64 = Goldilocks::gl_to_bytes(14);
      let cb_m1 = match max_cb {
        0 => {  0 } ,
        _ => {  max_cb - 1 } ,
      };
      let (c_term, ok1) = BatchVerifierV7::checked_mul(l64, Goldilocks::gl_to_bytes(cb_m1));
      let (z_term, ok2) = BatchVerifierV7::checked_mul(l64, zb);
      -- Conservative coset bound: `8 * num_circuits * 2^(max_log_deg + log_blowup)`
      -- (`2^31` for lb=3, `2^30` for lb=4; bounded above by `2^31 = 2147483648`).
      let coset_per_circ = match log_blowup {
        3 => { 2147483648 } ,
        _ => { 1073741824 } ,
      };
      let (coset, ok3) = BatchVerifierV7::checked_mul(
        Goldilocks::gl_to_bytes(num_circuits), Goldilocks::gl_to_bytes(coset_per_circ));
      let (z_tot, ok4) = BatchVerifierV7::checked_add(z_term, coset);
      let (len_tot, ok5) = BatchVerifierV7::checked_mul(
        Goldilocks::gl_to_bytes(393216), Goldilocks::gl_to_bytes(len_bound));
      assert_eq!(ok1 * ok2 * ok3 * ok4 * ok5
        * BatchVerifierV7::v7_budget_le(c_term)
        * BatchVerifierV7::v7_budget_le(z_tot)
        * BatchVerifierV7::v7_budget_le(len_tot), 1,
        "vk v7: system exceeds Protocol v7 QROM-Q1 V7_ROUND_BUDGET");
      1
    }

  fn assert_circuits_qd_ok(circuits: Lists::List<SysCircuitV7>, max_qd: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SysCircuitV7::Mk(_nodes, _nc, _zeros, md, _lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let qd = BatchVerifierV7::quotient_degree_of(md);
          assert_eq!(UInt32::less_than_fields(qd, max_qd + 1), 1,
            "vk v7: circuit quotient_degree exceeds 2^log_blowup");
          assert_circuits_qd_ok(rest, max_qd) } ,
      }
    }

  inline fn read_sys_circuit(base: Bytes::Stream, max_h: Field)
        -> (SysCircuitV7, [UInt64::U64; 7], Bytes::Stream, Field, Field, UInt64::U64, Field, Field) {
      let (mw, mwl, c1) = read_vk_u16_limb(base);
      assert_eq!(Fields::is_zero(mw), 0, "vk v7: main_width must be positive");
      let (pw, pwl, c2) = read_vk_u16_limb(c1);
      let (ph, phl, c3) = read_vk_u32_limb(c2);
      assert_eq!(Fields::is_zero(pw), Fields::is_zero(ph),
        "vk v7: preprocessed_width == 0 must match preprocessed_height == 0");
      let ph_pop = byte_popcount(phl[0]) + byte_popcount(phl[1])
        + byte_popcount(phl[2]) + byte_popcount(phl[3]);
      assert_eq!(ph_pop * (ph_pop - 1), 0,
        "vk v7: preprocessed_height must be zero or a power of two");
      assert_eq!(UInt32::less_than_fields(ph, max_h + 1), 1,
        "vk v7: preprocessed_height exceeds max_h");
      let (md, mdl, c4) = read_vk_u16_limb(c3);
      let (k, c4b) = read_vk_tag(c4);
      assert_eq!(Fields::is_zero(k), 0);
      assert_eq!(UInt32::less_than_fields(k, 9), 1);
      let (ncount, c5a) = read_vk_u16(c4b);
      let (lplen, c5) = read_vk_u16(c5a);
      assert_eq!(UInt32::less_than_fields(lplen, ncount + 1), 1,
        "vk v7: lookup_prefix_len exceeds node_count");
      let (nodes, c6) = read_nodes_n(c5, ncount, 0, pw, mw);
      let (zcount, c7) = read_vk_u16(c6);
      let (zeros, c8) = read_node_ids_n(c7, zcount);
      let (lcount, c9) = read_vk_u16(c8);
      let (lks, c10) = read_sys_lookups_n(c9, lcount);
      let groups = lookup_groups_count(lcount, 0, k);
      let gslots = groups + Fields::is_zero(groups);
      -- `stage_2_width = gslots * 5` for `Goldilocks^5`.
      let s2w = gslots + gslots + gslots + gslots + gslots;
      let (max_d, max_t, user_md) = validate_sys_circuit(nodes, ncount, lplen, zeros, lks, k, md, s2w);
      let qd = BatchVerifierV7::quotient_degree_of(md);
      let (zdeg, ok_z) = circuit_zeta_ub(max_d, max_t, k, qd, max_h);
      assert_eq!(ok_z, 1, "vk v7: circuit zeta degree overflow");
      let cb = zcount + s2w;
      let c_len = BatchVerifierV7::lookup_args_max(lks, 3);
      let ccl = Goldilocks::gl_to_bytes(cb);
      let s2wl = Goldilocks::gl_to_bytes(s2w);
      let kl = Goldilocks::gl_to_bytes(k);
      (SysCircuitV7::Mk(nodes, ncount, zeros, md, lks, k, mw, pw, ph, s2w),
       [ccl, mdl, phl, pwl, mwl, s2wl, kl], c10, lplen, user_md, zdeg, cb, c_len)
    }

  inline fn cons_shape7(l: [UInt64::U64; 7], tail: Lists::List<UInt64::U64>) -> Lists::List<UInt64::U64> {
      (&(Lists::Node::Cons(l[0], (&(Lists::Node::Cons(l[1], (&(Lists::Node::Cons(l[2],
      (&(Lists::Node::Cons(l[3], (&(Lists::Node::Cons(l[4], (&(Lists::Node::Cons(l[5],
      (&(Lists::Node::Cons(l[6], tail)))))))))))))))))))))
    }

  fn read_sys_circuits_n(i: Bytes::Stream, n: Field, max_h: Field)
        -> (Lists::List<SysCircuitV7>, Lists::List<UInt64::U64>, Bytes::Stream, Bytes::Stream, UInt64::U64, Field, Field) {
      match n {
        0 => {
          ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), i, (&(Lists::Node::Nil)), UInt64::ZERO, 0, 3) } ,
        _ => {
          let (x, xl, j, lp, user_md, zdeg, cb, c_len) = read_sys_circuit(i, max_h);
          let (rest, lrest, j2, tail, zb_rest, cb_rest, len_rest) = read_sys_circuits_n(j, n - 1, max_h);
          ((&(Lists::Node::Cons(x, rest))), cons_shape7(xl, lrest), j2, VkDigestV7::circuit_onto(x, lp, user_md, tail),
           u64_max(zdeg, zb_rest), BatchVerifierV7::field_max(cb, cb_rest), BatchVerifierV7::field_max(c_len, len_rest)) } ,
      }
    }

  fn read_opt_commit(i: Bytes::Stream) -> (OptCommitV7, Bytes::Stream) {
      let (tag, j) = read_vk_u8(i);
      match UInt8::to_field(tag) {
        0 => {  (OptCommitV7::NoCommit, j) } ,
        1 => {
          let (n, j1) = read_vk_u16(j);
          assert_eq!(n, 1);
          let (c, j2) = read_vk_cap_n(j1, n);
          (OptCommitV7::SomeCommit(c), j2) } ,
      }
    }

  fn read_opt_idx_n(i: Bytes::Stream, n: Field, cnt: Field, has_commit: Field)
        -> (Lists::List<OptIdxV7>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (v, j) = read_vk_u16(i);
          match v {
            65535 => {
              let (rest, j2) = read_opt_idx_n(j, n - 1, cnt, has_commit);
              ((&(Lists::Node::Cons(OptIdxV7::NoIdx, rest))), j2) } ,
            _ => {
              assert_eq!(has_commit, 1, "vk v7: preprocessed index requires preprocessed commit");
              assert_eq!(v, cnt);
              let (rest, j2) = read_opt_idx_n(j, n - 1, cnt + 1, has_commit);
              ((&(Lists::Node::Cons(OptIdxV7::SomeIdx(v), rest))), j2) } ,
          } } ,
      }
    }

  fn trailer_ranked(circuits: Lists::List<SysCircuitV7>, indices: Lists::List<OptIdxV7>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(indices));
          0 } ,
        Lists::Node::Cons(circ, crest) => {
          let &Lists::Node::Cons(oi, irest) = indices;
          let SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, _lks, _k, _mw, _pw, ph, _s2w) = circ;
          match oi {
            OptIdxV7::NoIdx => {
              assert_eq!(Fields::is_zero(ph), 1,
                "vk v7: a circuit with a fixed trace has no preprocessed index");
              trailer_ranked(crest, irest) } ,
            OptIdxV7::SomeIdx(_v) => {
              assert_eq!(Fields::is_zero(ph), 0,
                "vk v7: a preprocessed index on a circuit without a fixed trace");
              1 + trailer_ranked(crest, irest) } ,
          } } ,
      }
    }

  -- Exact 89-byte `GoldilocksBlake2b512V7Config::challenger_seed`:
  -- `"multi-stark/v7"` (14B) || `1u8` (Tensor) || `5u64_le` (D=5) || `1u8` (Binomial)
  -- || `3u64_le` (w=3) || `1u8` (stage_1_pinning=true) || 7 × `u64_le` (lb, cap, lfp, mla, nq, cpow, qpow).
  inline fn build_v7_seed(plimbs: Lists::List<UInt64::U64>) -> Bytes::Stream {
      let l_three = [UInt8::BYTE_3, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_five  = [UInt8::BYTE_5, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let tail = BatchVerifierV7::limbs_onto(plimbs, (&(Lists::Node::Nil)));
      let tail = (&(Lists::Node::Cons(UInt8::BYTE_1, tail)));
      let tail = BatchVerifierV7::b8_onto(l_three, tail);
      let tail = (&(Lists::Node::Cons(UInt8::BYTE_1, tail)));
      let tail = BatchVerifierV7::b8_onto(l_five, tail);
      let tail = (&(Lists::Node::Cons(UInt8::BYTE_1, tail)));
      -- `"multi-stark/v7"` = [109, 117, 108, 116, 105, 45, 115, 116, 97, 114, 107, 47, 118, 55]
      (&(Lists::Node::Cons(UInt8::BYTE_109, (&(Lists::Node::Cons(UInt8::BYTE_117, (&(Lists::Node::Cons(UInt8::BYTE_108,
      (&(Lists::Node::Cons(UInt8::BYTE_116, (&(Lists::Node::Cons(UInt8::BYTE_105, (&(Lists::Node::Cons(UInt8::BYTE_45,
      (&(Lists::Node::Cons(UInt8::BYTE_115, (&(Lists::Node::Cons(UInt8::BYTE_116, (&(Lists::Node::Cons(UInt8::BYTE_97,
      (&(Lists::Node::Cons(UInt8::BYTE_114, (&(Lists::Node::Cons(UInt8::BYTE_107, (&(Lists::Node::Cons(UInt8::BYTE_47,
      (&(Lists::Node::Cons(UInt8::BYTE_118, (&(Lists::Node::Cons(UInt8::BYTE_55,
      tail))))))))))))))))))))))))))))))))))))))))))
    }

  inline fn read_sys_params(i: Bytes::Stream) -> (SysParamsV7, Lists::List<UInt64::U64>, Bytes::Stream) {
      let (p0, l0, j0) = read_vk_u16_limb(i);
      let (p1, l1, j1) = read_vk_u16_limb(j0);
      let (p2, l2, j2) = read_vk_u16_limb(j1);
      let (p3, l3, j3) = read_vk_u16_limb(j2);
      let (p4, l4, j4) = read_vk_u16_limb(j3);
      let (p5, l5, j5) = read_vk_u16_limb(j4);
      let (p6, l6, j6) = read_vk_u16_limb(j5);
      let (p7, j7) = read_vk_u16(j6);
      assert_eq!(p7, 1, "vk v7: stage_1_pinning must be 1");
      (SysParamsV7::Mk(p0, p1, p2, p3, p4, p5, p6, p7),
       (&(Lists::Node::Cons(l0, (&(Lists::Node::Cons(l1, (&(Lists::Node::Cons(l2,
       (&(Lists::Node::Cons(l3, (&(Lists::Node::Cons(l4, (&(Lists::Node::Cons(l5,
       (&(Lists::Node::Cons(l6, (&(Lists::Node::Nil))))))))))))))))))))))),
       j7)
    }

  inline fn read_system(i: Bytes::Stream) -> (SysV7, Bytes::Stream) {
      let (proto_ver, i0) = read_vk_u16(i);
      assert_eq!(proto_ver, 8, "vk v7: only key layout 8 (Protocol v7 Fp^5 + BLAKE2b-512) is accepted");
      let (ext_deg, i1) = read_vk_u16(i0);
      assert_eq!(ext_deg, 5, "vk v7: only Fp^5 quintic extension (degree 5) is accepted");
      let (fri_batching, i2) = read_vk_u16(i1);
      assert_eq!(fri_batching, 1, "vk v7: only FriBatching::Tensor (tag 1) is accepted");
      let (vk_digest, i3) = read_vk_digest64(i2);
      let (params, plimbs, j) = read_sys_params(i3);
      let SysParamsV7::Mk(log_blowup, cap_height, log_final_poly_len, max_log_arity,
                          num_queries, commit_pow_bits, query_pow_bits, _pin) = params;
      -- Enforce exact CDHZ25 inner binary-folding floor:
      -- `cap=0, cpow=0, qpow=28, mla=1, lfp=0`, `(lb=3, q>=187)` or `(lb=4, q>=142)`.
      let _ = PcsFriExt5::assert_cdhz25_params(
        log_blowup, num_queries, commit_pow_bits, query_pow_bits,
        max_log_arity, log_final_poly_len, cap_height);
      assert_eq!(max_log_arity, 1, "vk v7: recursive verifier supports binary folding (mla=1)");
      assert_eq!(log_final_poly_len, 0, "vk v7: recursive verifier requires constant final_poly (lfp=0)");
      let max_log_deg = match log_blowup {
        3 => { 25 } ,
        _ => { 23 } ,
      };
      let max_h = BatchVerifierV7::pow2(max_log_deg);
      let (n, nlimb, j1) = read_vk_u16_limb(j);
      assert_eq!(Fields::is_zero(n), 0, "vk v7: system must have at least one circuit");
      let (circuits, climbs, j2, material, zb, max_cb, max_len) = read_sys_circuits_n(j1, n, max_h);
      VkDigestV7::assert_digest(vk_digest, n, material);
      assert_eq!(assert_circuits_qd_ok(circuits, BatchVerifierV7::pow2(log_blowup)), 1);
      assert_eq!(assert_pinning_budget_v7(zb, n, max_cb, max_len, log_blowup), 1);
      let (commit, j3) = read_opt_commit(j2);
      let has_commit = match commit {
        OptCommitV7::NoCommit => {  0 } ,
        OptCommitV7::SomeCommit(_c) => {  1 } ,
      };
      let (indices, j4) = read_opt_idx_n(j3, n, 0, has_commit);
      let ranked = trailer_ranked(circuits, indices);
      assert_eq!(has_commit * Fields::is_zero(ranked), 0,
        "vk v7: preprocessed commitment present with no preprocessed circuits");
      let l_one   = [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_three = [UInt8::BYTE_3, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_five  = [UInt8::BYTE_5, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let seed_bytes = build_v7_seed(plimbs);
      -- `observe_shape`: `5, 1, 3` (each u64_le), `vk_digest_64` (8 u64_le), `n`, `7 u64/circuit`.
      let shape_body =
        (&(Lists::Node::Cons(l_five, (&(Lists::Node::Cons(l_one, (&(Lists::Node::Cons(l_three,
        (&(Lists::Node::Cons(vk_digest[0], (&(Lists::Node::Cons(vk_digest[1],
        (&(Lists::Node::Cons(vk_digest[2], (&(Lists::Node::Cons(vk_digest[3],
        (&(Lists::Node::Cons(vk_digest[4], (&(Lists::Node::Cons(vk_digest[5],
        (&(Lists::Node::Cons(vk_digest[6], (&(Lists::Node::Cons(vk_digest[7],
        (&(Lists::Node::Cons(nlimb, climbs))))))))))))))))))))))))))))))))))));
      (SysV7::Mk(params, seed_bytes, shape_body, circuits, commit, indices), j4)
    }
}
⟧

end MultiStark.V7

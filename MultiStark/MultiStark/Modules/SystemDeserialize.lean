import Aiur.Modules.Frontend

/-! # MultiStark module `SystemDeserialize`

Reading the verified system's description: circuits, lookups and parameters.

Formal Aiur source, written as Lean syntax (`aiur⟦ … ⟧`). `MultiStark.recursionSource`
and `MultiStark.aggregateSource` (`MultiStark/MultiStark/Program.lean`) compose the modules. -/

namespace MultiStark.Source

def systemDeserialize : Aiur.Modules.Program Nat := aiur⟦
module SystemDeserialize {
  enum SysNode {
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

  enum SysLookup { Mk(Field, Lists::List<Field>) }

  enum SysCircuit { Mk(Lists::List<SysNode>, Field, Lists::List<Field>, Field, Lists::List<SysLookup>, Field, Field, Field, Field, Field) }

  enum SysParams { Mk(Field, Field, Field, Field, Field, Field, Field, Field) }

  enum OptCommit { NoCommit, SomeCommit(ProofDeserialize::MerkleCap) }

  enum OptIdx { NoIdx, SomeIdx(Field) }

  enum Sys { Mk(SysParams, Lists::List<UInt64::U64>, Lists::List<SysCircuit>, OptCommit, Lists::List<OptIdx>) }

  fn read_vk_u8(s: Bytes::Stream) -> (UInt8::U8, Bytes::Stream) {
      match (*(s)) {
        Lists::Node::Cons(byte, rest) => {  (byte, rest) } ,
      }
    }

  fn read_vk_tag(s: Bytes::Stream) -> (Field, Bytes::Stream) {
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
      (UInt8::to_field(b0) + 256 * UInt8::to_field(b1) + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3),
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
      assert_eq!(Fields::is_zero(hi6), 0, "vk: ConstBig must exceed 0xFFFF");
      (Goldilocks::gl_val(u), j)
    }

  inline fn read_vk_digest(i: Bytes::Stream) -> (ProofDeserialize::Digest, Bytes::Stream) {
      let (a, j0) = read_vk_u64(i);
      let (b, j1) = read_vk_u64(j0);
      let (c, j2) = read_vk_u64(j1);
      let (d, j3) = read_vk_u64(j2);
      ([a, b, c, d], j3)
    }

  fn read_vk_cap_n(i: Bytes::Stream, n: Field) -> (ProofDeserialize::MerkleCap, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, j) = read_vk_digest(i);
          let (rest, j2) = read_vk_cap_n(j, n - 1);
          ((&(Lists::Node::Cons((&(x)), rest))), j2) } ,
      }
    }

  fn read_nodes_n(i: Bytes::Stream, n: Field, node_idx: Field, pw: Field, mw: Field) -> (Lists::List<SysNode>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (tag, i1) = read_vk_tag(i);
          match tag {
            0 => {
              let (c, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Const(c), rest))), i3) } ,
            1 => {
              let (c, i2) = read_field(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Const(c), rest))), i3) } ,
            2 => {
              let (idx, i2) = read_vk_tag(i1);
              assert_eq!(UInt32::less_than_fields(idx, 12), 1,
                "vk: public input index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Public(idx), rest))), i3) } ,
            3 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::IsFirstRow, rest))), i3) } ,
            4 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::IsLastRow, rest))), i3) } ,
            5 => {
              let (rest, i3) = read_nodes_n(i1, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::IsTransition, rest))), i3) } ,
            6 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Add(a, b), rest))), i4) } ,
            7 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Sub(a, b), rest))), i4) } ,
            8 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (rest, i4) = read_nodes_n(i3, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Mul(a, b), rest))), i4) } ,
            9 => {
              let (a, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Neg(a), rest))), i3) } ,
            10 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk: preprocessed column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(0, 0, idx), rest))), i3) } ,
            11 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk: preprocessed column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(0, 1, idx), rest))), i3) } ,
            12 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk: main column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(1, 0, idx), rest))), i3) } ,
            13 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk: main column index out of bounds");
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(1, 1, idx), rest))), i3) } ,
            14 => {
              let (idx, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(2, 0, idx), rest))), i3) } ,
            15 => {
              let (idx, i2) = read_vk_u16(i1);
              let (rest, i3) = read_nodes_n(i2, n - 1, node_idx + 1, pw, mw);
              ((&(Lists::Node::Cons(SysNode::Var(2, 1, idx), rest))), i3) } ,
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

  inline fn read_sys_lookup(i: Bytes::Stream) -> (SysLookup, Bytes::Stream) {
      let (m, i1) = read_vk_u16(i);
      let (ac, i2) = read_vk_u16(i1);
      let (args, i3) = read_node_ids_n(i2, ac);
      (SysLookup::Mk(m, args), i3)
    }

  fn read_sys_lookups_n(i: Bytes::Stream, n: Field) -> (Lists::List<SysLookup>, Bytes::Stream) {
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

  fn node_deg(nd: SysNode, ds: Lists::List<Field>, n: Field, s2w: Field) -> Field {
      match nd {
        SysNode::Const(_v) => {  0 } ,
        SysNode::Var(src, _off, col) => {
          let _s2_ok = match Fields::is_zero(src - 2) {
            1 => {
              assert_eq!(UInt32::less_than_fields(col, s2w), 1,
                "vk: stage-2 column index out of bounds");
              1 } ,
            _ => { 1 } ,
          };
          1 } ,
        SysNode::Public(_i) => {  0 } ,
        SysNode::IsFirstRow => {  1 } ,
        SysNode::IsLastRow => {  1 } ,
        SysNode::IsTransition => {  0 } ,
        SysNode::Add(a, b) => {  StarkVerifier::field_max(VkDigest::prior(ds, n, a), VkDigest::prior(ds, n, b)) } ,
        SysNode::Sub(a, b) => {  StarkVerifier::field_max(VkDigest::prior(ds, n, a), VkDigest::prior(ds, n, b)) } ,
        SysNode::Mul(a, b) => {
          let d = VkDigest::prior(ds, n, a) + VkDigest::prior(ds, n, b);
          UInt32::from_field(d);
          d } ,
        SysNode::Neg(a) => {  VkDigest::prior(ds, n, a) } ,
      }
    }

  fn build_degs(nodes: Lists::List<SysNode>, ds: Lists::List<Field>, idx: Field, s2w: Field, max_d: Field)
        -> (Lists::List<Field>, Field) {
      match (*(nodes)) {
        Lists::Node::Nil => {  (ds, max_d) } ,
        Lists::Node::Cons(nd, rest) => {
          let d = node_deg(nd, ds, idx, s2w);
          build_degs(rest, (&(Lists::Node::Cons(d, ds))), idx + 1, s2w, StarkVerifier::field_max(max_d, d)) } ,
      }
    }

  fn node_tdeg(nd: SysNode, ts: Lists::List<Field>, n: Field) -> Field {
      match nd {
        SysNode::IsTransition => {  1 } ,
        SysNode::Add(a, b) => {  StarkVerifier::field_max(VkDigest::prior(ts, n, a), VkDigest::prior(ts, n, b)) } ,
        SysNode::Sub(a, b) => {  StarkVerifier::field_max(VkDigest::prior(ts, n, a), VkDigest::prior(ts, n, b)) } ,
        SysNode::Mul(a, b) => {
          let s = VkDigest::prior(ts, n, a) + VkDigest::prior(ts, n, b);
          UInt32::from_field(s);
          s } ,
        SysNode::Neg(a) => {  VkDigest::prior(ts, n, a) } ,
        _ => {  0 } ,
      }
    }

  fn build_tdegs(nodes: Lists::List<SysNode>, ts: Lists::List<Field>, idx: Field, max_t: Field)
        -> (Lists::List<Field>, Field) {
      match (*(nodes)) {
        Lists::Node::Nil => {  (ts, max_t) } ,
        Lists::Node::Cons(nd, rest) => {
          let d = node_tdeg(nd, ts, idx);
          build_tdegs(rest, (&(Lists::Node::Cons(d, ts))), idx + 1, StarkVerifier::field_max(max_t, d)) } ,
      }
    }

  -- Longest plain prefix (`Admissible.plainPrefixLen`): stops at the first
  -- `Var(Stage2, _, _)` or `Public(_)` node (Vector A).
  fn plain_prefix_len(nodes: Lists::List<SysNode>, idx: Field) -> Field {
      match (*(nodes)) {
        Lists::Node::Nil => {  idx } ,
        Lists::Node::Cons(nd, rest) => {
          match nd {
            SysNode::Var(src, _off, _col) => {
              match Fields::is_zero(src - 2) {
                1 => {  idx } ,
                _ => {  plain_prefix_len(rest, idx + 1) } ,
              } } ,
            SysNode::Public(_i) => {  idx } ,
            _ => {  plain_prefix_len(rest, idx + 1) } ,
          } } ,
      }
    }

  fn check_zeros(zeros: Lists::List<Field>, degs: Lists::List<Field>, tdegs: Lists::List<Field>,
        n: Field, plain_len: Field, cap: Field, acc: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(z, rest) => {
          assert_eq!(UInt32::less_than_fields(z, plain_len), 1,
            "vk: zero constraint outside plain prefix (reads stage-2 or public)");
          assert_eq!(UInt32::less_than_fields(VkDigest::prior(tdegs, n, z), cap), 1,
            "vk: zero constraint exceeds quotient degree");
          let d = VkDigest::prior(degs, n, z);
          check_zeros(rest, degs, tdegs, n, plain_len, cap, StarkVerifier::field_max(acc, d)) } ,
      }
    }

  fn args_max_deg(args: Lists::List<Field>, degs: Lists::List<Field>, n: Field, acc: Field) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(a, rest) => {
          args_max_deg(rest, degs, n, StarkVerifier::field_max(acc, VkDigest::prior(degs, n, a))) } ,
      }
    }

  fn lookup_group_pass1(lks: Lists::List<SysLookup>, rem: Field, degs: Lists::List<Field>,
        n: Field, sum: Field) -> (Lists::List<SysLookup>, Lists::List<Field>, Field) {
      match rem {
        0 => {  (lks, (&(Lists::Node::Nil)), sum) } ,
        _ => {
          match (*(lks)) {
            Lists::Node::Nil => {  (lks, (&(Lists::Node::Nil)), sum) } ,
            Lists::Node::Cons(lk, rest) => {
              let SysLookup::Mk(_m, args) = lk;
              let md_l = args_max_deg(args, degs, n, 0);
              let s1 = sum + md_l;
              UInt32::from_field(s1);
              let (after, mds, total) = lookup_group_pass1(rest, rem - 1, degs, n, s1);
              (after, (&(Lists::Node::Cons(md_l, mds))), total) } ,
          } } ,
      }
    }

  fn lookup_group_pass2(lks: Lists::List<SysLookup>, mds: Lists::List<Field>, degs: Lists::List<Field>,
        n: Field, total: Field, best: Field) -> Field {
      match (*(mds)) {
        Lists::Node::Nil => {  best } ,
        Lists::Node::Cons(md_l, mrest) => {
          let Lists::Node::Cons(lk, lrest) = (*(lks));
          let SysLookup::Mk(m, _args) = lk;
          let term = VkDigest::prior(degs, n, m) + (total - md_l);
          UInt32::from_field(term);
          lookup_group_pass2(lrest, mrest, degs, n, total, StarkVerifier::field_max(best, term)) } ,
      }
    }

  fn derive_lookup_deg(lks: Lists::List<SysLookup>, k: Field, degs: Lists::List<Field>,
        n: Field, best: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  best } ,
        Lists::Node::Cons(_lk, _rest) => {
          let (after, mds, total) = lookup_group_pass1(lks, k, degs, n, 0);
          let prod_term = total + 1;
          UInt32::from_field(prod_term);
          let b1 = StarkVerifier::field_max(best, prod_term);
          let b2 = lookup_group_pass2(lks, mds, degs, n, total, b1);
          derive_lookup_deg(after, k, degs, n, b2) } ,
      }
    }

  -- Recompute `expected_max_deg` from user constraints and grouped LogUp lookups,
  -- enforce `z < plain_prefix_len` (Vector A: no `Stage2` or `Public` in `zeros`),
  -- bound `Var(Stage2, _, col) < s2w` (Vector D), and enforce `quotientFits`
  -- with true `IsTransition` degree 1. Returns `(max_d, max_t)` for Vector E (`pinningOk`).
  fn validate_sys_circuit(nodes: Lists::List<SysNode>, ncount: Field, zeros: Lists::List<Field>,
        lks: Lists::List<SysLookup>, k: Field, md: Field, s2w: Field) -> (Field, Field) {
      let qd = StarkVerifier::quotient_degree_of(md);
      let cap = qd + 1;
      assert_eq!(UInt32::less_than_fields(md, cap + 1), 1,
        "vk: max_constraint_degree exceeds quotient capacity");
      let (degs, max_d) = build_degs(nodes, (&(Lists::Node::Nil)), 0, s2w, 0);
      let (tdegs, max_t) = build_tdegs(nodes, (&(Lists::Node::Nil)), 0, 0);
      let plain_len = plain_prefix_len(nodes, 0);
      let user_md = check_zeros(zeros, degs, tdegs, ncount, plain_len, cap, 0);
      let lkp_md = derive_lookup_deg(lks, k, degs, ncount, 1);
      let expected_md = StarkVerifier::field_max(user_md, lkp_md);
      assert_eq!(md, expected_md, "vk: max_constraint_degree does not match derived");
      (max_d, max_t)
    }

  fn u64_max(a: UInt64::U64, b: UInt64::U64) -> UInt64::U64 {
      match StarkVerifier::bytes8_le(a, b) {
        1 => {  b } ,
        _ => {  a } ,
      }
    }

  -- Sound upper bound on `Admissible.zetaDegree c n n` using `(max_d, max_t)`
  -- (`sweepDeg(n, n - 1, node) <= max_d * n + max_t * (n - 1)`).
  fn circuit_zeta_ub(max_d: Field, max_t: Field, k: Field, qd: Field, n_val: Field) -> (UInt64::U64, Field) {
      let n64 = Goldilocks::gl_to_bytes(n_val);
      let nm1 = Goldilocks::gl_to_bytes(n_val - 1);
      let (dn, ok1) = StarkVerifier::checked_mul(Goldilocks::gl_to_bytes(max_d), n64);
      let (tn, ok2) = StarkVerifier::checked_mul(Goldilocks::gl_to_bytes(max_t), nm1);
      let (node_ub, ok3) = StarkVerifier::checked_add(dn, tn);
      let base_ub = u64_max(node_ub, n64);
      let (lhs, ok4) = StarkVerifier::checked_mul(Goldilocks::gl_to_bytes(k + 1), base_ub);
      let (rhs, ok5) = StarkVerifier::checked_mul(n64, Goldilocks::gl_to_bytes(qd + 1));
      (u64_max(lhs, rhs), ok1 * ok2 * ok3 * ok4 * ok5)
    }

  -- Enforce `Admissible.pinningOk` at Johnson list size `list_size` (`L = 5` in `read_system`,
  -- tightened to `L = 8` / `10` in `StarkVerifierOuterHop`).
  fn assert_pinning_budget(zb: UInt64::U64, num_circuits: Field, max_cb: Field,
        len_bound: Field, list_size: Field) -> Field {
      let l64 = Goldilocks::gl_to_bytes(list_size);
      let cb_m1 = match max_cb {
        0 => {  0 } ,
        _ => {  max_cb - 1 } ,
      };
      let (c_term, ok1) = StarkVerifier::checked_mul(l64, Goldilocks::gl_to_bytes(cb_m1));
      let (z_term, ok2) = StarkVerifier::checked_mul(l64, zb);
      let (coset, ok3) = StarkVerifier::checked_mul(
        Goldilocks::gl_to_bytes(num_circuits), Goldilocks::gl_to_bytes(34359738368));
      let (z_tot, ok4) = StarkVerifier::checked_add(z_term, coset);
      let (len_tot, ok5) = StarkVerifier::checked_mul(
        Goldilocks::gl_to_bytes(393216), Goldilocks::gl_to_bytes(len_bound));
      assert_eq!(ok1 * ok2 * ok3 * ok4 * ok5
        * StarkVerifier::budget_le(c_term)
        * StarkVerifier::budget_le(z_tot)
        * StarkVerifier::budget_le(len_tot), 1,
        "vk: system exceeds Protocol v6 pinning ROUND_BUDGET");
      1
    }

  fn circuits_pinning_stats(circuits: Lists::List<SysCircuit>, n_val: Field,
        zb: UInt64::U64, max_cb: Field, max_len: Field) -> (UInt64::U64, Field, Field, Field) {
      match (*(circuits)) {
        Lists::Node::Nil => {  (zb, max_cb, max_len, 1) } ,
        Lists::Node::Cons(circ, rest) => {
          let SysCircuit::Mk(nodes, _nc, zeros, md, lks, k, _mw, _pw, _ph, s2w) = circ;
          let (_ds, max_d) = build_degs(nodes, (&(Lists::Node::Nil)), 0, s2w, 0);
          let (_ts, max_t) = build_tdegs(nodes, (&(Lists::Node::Nil)), 0, 0);
          let qd = StarkVerifier::quotient_degree_of(md);
          let (zdeg, ok1) = circuit_zeta_ub(max_d, max_t, k, qd, n_val);
          let zb1 = u64_max(zb, zdeg);
          let cb1 = StarkVerifier::field_max(max_cb, Lists::length(zeros) + s2w);
          let len1 = StarkVerifier::lookup_args_max(lks, max_len);
          let (zb2, cb2, len2, ok2) = circuits_pinning_stats(rest, n_val, zb1, cb1, len1);
          (zb2, cb2, len2, ok1 * ok2) } ,
      }
    }

  fn assert_pinning_ok(circuits: Lists::List<SysCircuit>, log_blowup: Field, list_size: Field) -> Field {
      let n_val = StarkVerifier::pow2(32 - log_blowup);
      let z64 = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                 UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let (zb, max_cb, max_len, ok) = circuits_pinning_stats(circuits, n_val, z64, 0, 3);
      assert_eq!(ok, 1, "vk: zeta degree overflow");
      assert_pinning_budget(zb, Lists::length(circuits), max_cb, max_len, list_size)
    }

  fn assert_circuits_qd_ok(circuits: Lists::List<SysCircuit>, max_qd: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SysCircuit::Mk(_nodes, _nc, _zeros, md, _lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let qd = StarkVerifier::quotient_degree_of(md);
          assert_eq!(UInt32::less_than_fields(qd, max_qd + 1), 1,
            "vk: circuit quotient_degree exceeds 2^log_blowup");
          assert_circuits_qd_ok(rest, max_qd) } ,
      }
    }

  inline fn read_sys_circuit(base: Bytes::Stream, max_h: Field)
        -> (SysCircuit, [UInt64::U64; 7], Bytes::Stream, Field, UInt64::U64, Field, Field) {
      let (mw, mwl, c1) = read_vk_u16_limb(base);
      assert_eq!(Fields::is_zero(mw), 0, "vk: main_width must be positive");
      let (pw, pwl, c2) = read_vk_u16_limb(c1);
      let (ph, phl, c3) = read_vk_u32_limb(c2);
      assert_eq!(Fields::is_zero(pw), Fields::is_zero(ph),
        "vk: preprocessed_width == 0 must match preprocessed_height == 0");
      let ph_pop = byte_popcount(phl[0]) + byte_popcount(phl[1])
        + byte_popcount(phl[2]) + byte_popcount(phl[3]);
      assert_eq!(ph_pop * (ph_pop - 1), 0,
        "vk: preprocessed_height must be zero or a power of two");
      assert_eq!(UInt32::less_than_fields(ph, max_h + 1), 1,
        "vk: preprocessed_height exceeds 2^(32 - log_blowup)");
      let (md, mdl, c4) = read_vk_u16_limb(c3);
      let (k, c4b) = read_vk_tag(c4);
      assert_eq!(Fields::is_zero(k), 0);
      assert_eq!(UInt32::less_than_fields(k, 9), 1);
      let (ncount, c5a) = read_vk_u16(c4b);
      let (lplen, c5) = read_vk_u16(c5a);
      assert_eq!(UInt32::less_than_fields(lplen, ncount + 1), 1,
        "vk: lookup_prefix_len exceeds node_count");
      let (nodes, c6) = read_nodes_n(c5, ncount, 0, pw, mw);
      let (zcount, c7) = read_vk_u16(c6);
      let (zeros, c8) = read_node_ids_n(c7, zcount);
      let (lcount, c9) = read_vk_u16(c8);
      let (lks, c10) = read_sys_lookups_n(c9, lcount);
      let groups = lookup_groups_count(lcount, 0, k);
      let gslots = groups + Fields::is_zero(groups);
      let s2w = gslots + gslots + gslots;
      let (max_d, max_t) = validate_sys_circuit(nodes, ncount, zeros, lks, k, md, s2w);
      let qd = StarkVerifier::quotient_degree_of(md);
      let (zdeg, ok_z) = circuit_zeta_ub(max_d, max_t, k, qd, max_h);
      assert_eq!(ok_z, 1, "vk: circuit zeta degree overflow");
      let cb = zcount + s2w;
      let c_len = StarkVerifier::lookup_args_max(lks, 3);
      let ccl = Goldilocks::gl_to_bytes(cb);
      let s2wl = Goldilocks::gl_to_bytes(s2w);
      let kl = Goldilocks::gl_to_bytes(k);
      (SysCircuit::Mk(nodes, ncount, zeros, md, lks, k, mw, pw, ph, s2w),
       [ccl, mdl, phl, pwl, mwl, s2wl, kl], c10, lplen, zdeg, cb, c_len)
    }

  inline fn cons_shape7(l: [UInt64::U64; 7], tail: Lists::List<UInt64::U64>) -> Lists::List<UInt64::U64> {
      (&(Lists::Node::Cons(l[0], (&(Lists::Node::Cons(l[1], (&(Lists::Node::Cons(l[2],
      (&(Lists::Node::Cons(l[3], (&(Lists::Node::Cons(l[4], (&(Lists::Node::Cons(l[5],
      (&(Lists::Node::Cons(l[6], tail)))))))))))))))))))))
    }

  fn read_sys_circuits_n(i: Bytes::Stream, n: Field, max_h: Field)
        -> (Lists::List<SysCircuit>, Lists::List<UInt64::U64>, Bytes::Stream, Bytes::Stream, UInt64::U64, Field, Field) {
      match n {
        0 => {
          let z64 = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
          ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), i, (&(Lists::Node::Nil)), z64, 0, 3) } ,
        _ => {
          let (x, xl, j, lp, zdeg, cb, c_len) = read_sys_circuit(i, max_h);
          let (rest, lrest, j2, tail, zb_rest, cb_rest, len_rest) = read_sys_circuits_n(j, n - 1, max_h);
          ((&(Lists::Node::Cons(x, rest))), cons_shape7(xl, lrest), j2, VkDigest::circuit_onto(x, lp, tail),
           u64_max(zdeg, zb_rest), StarkVerifier::field_max(cb, cb_rest), StarkVerifier::field_max(c_len, len_rest)) } ,
      }
    }

  fn read_opt_commit(i: Bytes::Stream) -> (OptCommit, Bytes::Stream) {
      let (tag, j) = read_vk_u8(i);
      match UInt8::to_field(tag) {
        0 => {  (OptCommit::NoCommit, j) } ,
        1 => {
          let (n, j1) = read_vk_u16(j);
          assert_eq!(n, 1);
          let (c, j2) = read_vk_cap_n(j1, n);
          (OptCommit::SomeCommit(c), j2) } ,
      }
    }

  fn read_opt_idx_n(i: Bytes::Stream, n: Field, cnt: Field, has_commit: Field) -> (Lists::List<OptIdx>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), i) } ,
        _ => {
          let (v, j) = read_vk_u16(i);
          match v {
            65535 => {
              let (rest, j2) = read_opt_idx_n(j, n - 1, cnt, has_commit);
              ((&(Lists::Node::Cons(OptIdx::NoIdx, rest))), j2) } ,
            _ => {
              assert_eq!(has_commit, 1, "vk: preprocessed index requires preprocessed commit");
              assert_eq!(v, cnt);
              let (rest, j2) = read_opt_idx_n(j, n - 1, cnt + 1, has_commit);
              ((&(Lists::Node::Cons(OptIdx::SomeIdx(v), rest))), j2) } ,
          } } ,
      }
    }

  -- The number of circuits with a preprocessed index. A circuit has one exactly when it has a
  -- fixed trace (`preprocessed_height > 0`), as `stark-key`, `StarkSystem.fromBytes` and
  -- CertiFRI's `Key.trailerOk` require.
  fn trailer_ranked(circuits: Lists::List<SysCircuit>, indices: Lists::List<OptIdx>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(indices));
          0 } ,
        Lists::Node::Cons(circ, crest) => {
          let &Lists::Node::Cons(oi, irest) = indices;
          let SysCircuit::Mk(_nodes, _nc, _zeros, _md, _lks, _k, _mw, _pw, ph, _s2w) = circ;
          match oi {
            OptIdx::NoIdx => {
              assert_eq!(Fields::is_zero(ph), 1,
                "vk: a circuit with a fixed trace has no preprocessed index");
              trailer_ranked(crest, irest) } ,
            OptIdx::SomeIdx(_v) => {
              assert_eq!(Fields::is_zero(ph), 0,
                "vk: a preprocessed index on a circuit without a fixed trace");
              1 + trailer_ranked(crest, irest) } ,
          } } ,
      }
    }

  inline fn read_sys_params(i: Bytes::Stream) -> (SysParams, Lists::List<UInt64::U64>, Bytes::Stream) {
      let (p0, l0, j0) = read_vk_u16_limb(i);
      let (p1, l1, j1) = read_vk_u16_limb(j0);
      let (p2, l2, j2) = read_vk_u16_limb(j1);
      let (p3, l3, j3) = read_vk_u16_limb(j2);
      let (p4, l4, j4) = read_vk_u16_limb(j3);
      let (p5, l5, j5) = read_vk_u16_limb(j4);
      let (p6, l6, j6) = read_vk_u16_limb(j5);
      -- A recursive key must pin stage 1. The matching arm binds the flag and
      -- contributes its u64 limb to the Fiat-Shamir seed.
      let (p7, j7) = read_vk_u16(j6);
      let pin_limbs = match p7 {
        1 => {
          (&(Lists::Node::Cons([UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
            UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil))))) } ,
      };
      (SysParams::Mk(p0, p1, p2, p3, p4, p5, p6, p7),
       (&(Lists::Node::Cons(l0, (&(Lists::Node::Cons(l1, (&(Lists::Node::Cons(l2,
       (&(Lists::Node::Cons(l3, (&(Lists::Node::Cons(l4, (&(Lists::Node::Cons(l5,
       (&(Lists::Node::Cons(l6, pin_limbs))))))))))))))))))))),
       j7)
    }

  inline fn read_system(i: Bytes::Stream) -> (Sys, Bytes::Stream) {
      let (proto_ver, i0) = read_vk_u16(i);
      assert_eq!(proto_ver, 7, "vk: only key layout 7 (Protocol v6 with the pinning flag) is accepted");
      let (ext_deg, i1) = read_vk_u16(i0);
      assert_eq!(ext_deg, 3, "vk: only Fp^3 cubic extension (degree 3) is accepted");
      let (fri_batching, i2) = read_vk_u16(i1);
      assert_eq!(fri_batching, 1, "vk: only FriBatching::Tensor (tag 1) is accepted");
      let (vk_digest, i3) = read_vk_digest(i2);
      let (params, plimbs, j) = read_sys_params(i3);
      let SysParams::Mk(log_blowup, _ch, _lf, _la, _nq, _cp, _qp, _pin) = params;
      assert_eq!(UInt32::less_than_fields(0, log_blowup), 1, "vk: log_blowup must be >= 1");
      assert_eq!(UInt32::less_than_fields(log_blowup, 5), 1, "vk: log_blowup must be <= 4");
      let max_h = StarkVerifier::pow2(32 - log_blowup);
      let (n, nlimb, j1) = read_vk_u16_limb(j);
      let (circuits, climbs, j2, material, zb, max_cb, max_len) = read_sys_circuits_n(j1, n, max_h);
      VkDigest::assert_digest(vk_digest, n, material);
      assert_eq!(assert_circuits_qd_ok(circuits, StarkVerifier::pow2(log_blowup)), 1);
      assert_eq!(assert_pinning_budget(zb, n, max_cb, max_len, 5), 1);
      let (commit, j3) = read_opt_commit(j2);
      let has_commit = match commit {
        OptCommit::NoCommit => {  0 } ,
        OptCommit::SomeCommit(_c) => {  1 } ,
      };
      let (indices, j4) = read_opt_idx_n(j3, n, 0, has_commit);
      let ranked = trailer_ranked(circuits, indices);
      assert_eq!(has_commit * Fields::is_zero(ranked), 0,
        "vk: preprocessed commitment present with no preprocessed circuits");
      let l_zero = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_one = [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_two = [UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_three = [UInt8::BYTE_3, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      -- Transcript limbs matching `build_v6_challenger_seed` (11 u64s, 12 under
      -- stage-1 pinning) followed by
      -- `observe_shape` (D=3, modulus_tag=2, vk_digest 32B = 4 u64s, n, 7 u64s per circuit).
      let seed_head = (&(Lists::Node::Cons(l_three, (&(Lists::Node::Cons(l_two,
        (&(Lists::Node::Cons(l_zero, (&(Lists::Node::Cons(l_one, plimbs))))))))))));
      let shape_body = (&(Lists::Node::Cons(l_three, (&(Lists::Node::Cons(l_two,
        (&(Lists::Node::Cons(vk_digest[0], (&(Lists::Node::Cons(vk_digest[1],
        (&(Lists::Node::Cons(vk_digest[2], (&(Lists::Node::Cons(vk_digest[3],
        (&(Lists::Node::Cons(nlimb, climbs)))))))))))))))))))));
      (Sys::Mk(params,
              Lists::concat(seed_head, shape_body),
              circuits, commit, indices),
       j4)
    }
}
⟧

end MultiStark.Source

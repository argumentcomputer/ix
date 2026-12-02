import Aiur.Modules.Frontend

/-! # MultiStark module `SystemDeserialize`

Reading and structurally validating the verified system's description: circuits,
lookups, parameters, compiler-context isolation, derived `max_constraint_degree`
and blowup budget, preprocessed trailer consistency, and canonical `vk_digest`
recomputation (`BLAKE3_derive_key("multi-stark/v6/vk")`).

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

  enum SysParams { Mk(Field, Field, Field, Field, Field, Field, Field) }

  enum OptCommit { NoCommit, SomeCommit(ProofDeserialize::MerkleCap) }

  enum OptIdx { NoIdx, SomeIdx(Field) }

  enum Sys { Mk(SysParams, Lists::List<UInt64::U64>, Lists::List<SysCircuit>, OptCommit, Lists::List<OptIdx>) }

  enum MetaTreeNode {
      Empty,
      Leaf(Field, Field),
      Branch(MetaTree, MetaTree, MetaTree, MetaTree)
    }
  type MetaTree = &MetaTreeNode;

  enum GroupDegNode {
      Nil,
      Cons(Field, Field, GroupDegs)
    }
  type GroupDegs = &GroupDegNode;

  -- Precomputed BLAKE3 `derive_key` context CV for `"multi-stark/v6/vk"`
  -- (matches `CertiFri.P3.v6VkKey` and `multi-stark` `V6_VK_CONTEXT`).
  inline fn v6_vk_cv() -> [UInt32::U32; 8] {
      [UInt32::from_bytes([UInt8::BYTE_101, UInt8::BYTE_150, UInt8::BYTE_8, UInt8::BYTE_215]),
       UInt32::from_bytes([UInt8::BYTE_199, UInt8::BYTE_179, UInt8::BYTE_81, UInt8::BYTE_45]),
       UInt32::from_bytes([UInt8::BYTE_51, UInt8::BYTE_28, UInt8::BYTE_55, UInt8::BYTE_30]),
       UInt32::from_bytes([UInt8::BYTE_161, UInt8::BYTE_18, UInt8::BYTE_78, UInt8::BYTE_50]),
       UInt32::from_bytes([UInt8::BYTE_255, UInt8::BYTE_251, UInt8::BYTE_85, UInt8::BYTE_179]),
       UInt32::from_bytes([UInt8::BYTE_74, UInt8::BYTE_138, UInt8::BYTE_43, UInt8::BYTE_64]),
       UInt32::from_bytes([UInt8::BYTE_137, UInt8::BYTE_108, UInt8::BYTE_37, UInt8::BYTE_216]),
       UInt32::from_bytes([UInt8::BYTE_194, UInt8::BYTE_57, UInt8::BYTE_244, UInt8::BYTE_177])]
    }

  inline fn max2(a: Field, b: Field) -> Field {
      match UInt32::less_than_fields(a, b) {
        1 => { b } ,
        _ => { a } ,
      }
    }

  inline fn meta_depth(ncount: Field) -> Field {
      match UInt32::less_than_fields(ncount, 5) {
        1 => { 1 } ,
        _ => {
          match UInt32::less_than_fields(ncount, 17) {
            1 => { 2 } ,
            _ => {
              match UInt32::less_than_fields(ncount, 65) {
                1 => { 3 } ,
                _ => {
                  match UInt32::less_than_fields(ncount, 257) {
                    1 => { 4 } ,
                    _ => {
                      match UInt32::less_than_fields(ncount, 1025) {
                        1 => { 5 } ,
                        _ => {
                          match UInt32::less_than_fields(ncount, 4097) {
                            1 => { 6 } ,
                            _ => {
                              match UInt32::less_than_fields(ncount, 16385) {
                                1 => { 7 } ,
                                _ => { 8 } ,
                              } } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  inline fn meta_digits(idx: Field) -> (Field, Field, Field, Field, Field, Field, Field, Field) {
      let b = Goldilocks::gl_to_bytes(idx);
      let lo = UInt8::bit_decomposition(b[0]);
      let hi = UInt8::bit_decomposition(b[1]);
      (lo[0] + 2 * lo[1], lo[2] + 2 * lo[3], lo[4] + 2 * lo[5], lo[6] + 2 * lo[7],
       hi[0] + 2 * hi[1], hi[2] + 2 * hi[3], hi[4] + 2 * hi[5], hi[6] + 2 * hi[7])
    }

  fn meta_insert(t: MetaTree, rem: Field, d0: Field, d1: Field, d2: Field, d3: Field,
      d4: Field, d5: Field, d6: Field, d7: Field, deg: Field, s2: Field) -> MetaTree {
      match rem {
        0 => { (&(MetaTreeNode::Leaf(deg, s2))) } ,
        _ => {
          let (c0, c1, c2, c3) = match (*(t)) {
            MetaTreeNode::Empty => {
              let e = (&(MetaTreeNode::Empty));
              (e, e, e, e) } ,
            MetaTreeNode::Branch(a0, a1, a2, a3) => { (a0, a1, a2, a3) } ,
          };
          match d0 {
            0 => { (&(MetaTreeNode::Branch(meta_insert(c0, rem - 1, d1, d2, d3, d4, d5, d6, d7, 0, deg, s2), c1, c2, c3))) } ,
            1 => { (&(MetaTreeNode::Branch(c0, meta_insert(c1, rem - 1, d1, d2, d3, d4, d5, d6, d7, 0, deg, s2), c2, c3))) } ,
            2 => { (&(MetaTreeNode::Branch(c0, c1, meta_insert(c2, rem - 1, d1, d2, d3, d4, d5, d6, d7, 0, deg, s2), c3))) } ,
            _ => { (&(MetaTreeNode::Branch(c0, c1, c2, meta_insert(c3, rem - 1, d1, d2, d3, d4, d5, d6, d7, 0, deg, s2)))) } ,
          } } ,
      }
    }

  fn meta_lookup(t: MetaTree, rem: Field, d0: Field, d1: Field, d2: Field, d3: Field,
      d4: Field, d5: Field, d6: Field, d7: Field) -> (Field, Field) {
      match rem {
        0 => {
          let MetaTreeNode::Leaf(deg, s2) = (*(t));
          (deg, s2) } ,
        _ => {
          let MetaTreeNode::Branch(c0, c1, c2, c3) = (*(t));
          let child = match d0 {
            0 => { c0 } ,
            1 => { c1 } ,
            2 => { c2 } ,
            _ => { c3 } ,
          };
          meta_lookup(child, rem - 1, d1, d2, d3, d4, d5, d6, d7, 0) } ,
      }
    }

  fn meta_set(t: MetaTree, depth: Field, idx: Field, deg: Field, s2: Field) -> MetaTree {
      let (d0, d1, d2, d3, d4, d5, d6, d7) = meta_digits(idx);
      meta_insert(t, depth, d0, d1, d2, d3, d4, d5, d6, d7, deg, s2)
    }

  fn meta_get(t: MetaTree, depth: Field, idx: Field) -> (Field, Field) {
      let (d0, d1, d2, d3, d4, d5, d6, d7) = meta_digits(idx);
      meta_lookup(t, depth, d0, d1, d2, d3, d4, d5, d6, d7)
    }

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
      let hi_sum = UInt8::to_field(u[2]) + UInt8::to_field(u[3])
        + UInt8::to_field(u[4]) + UInt8::to_field(u[5])
        + UInt8::to_field(u[6]) + UInt8::to_field(u[7]);
      assert_eq!(Fields::is_zero(hi_sum), 0, "vk: non-canonical ConstBig encoding");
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

  fn read_nodes_n(i: Bytes::Stream, n: Field, node_idx: Field, lplen: Field,
      mw: Field, pw: Field, depth: Field, mtree: MetaTree, max_s2_p1: Field)
      -> (Lists::List<SysNode>, MetaTree, Field, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), mtree, max_s2_p1, i) } ,
        _ => {
          let (tag, i1) = read_vk_tag(i);
          match tag {
            0 => {
              let (c, i2) = read_vk_u16(i1);
              let meta1 = meta_set(mtree, depth, node_idx, 0, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Const(c), rest))), mfin, s2fin, i3) } ,
            1 => {
              let (c, i2) = read_field(i1);
              let meta1 = meta_set(mtree, depth, node_idx, 0, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Const(c), rest))), mfin, s2fin, i3) } ,
            2 => {
              let (idx, i2) = read_vk_tag(i1);
              assert_eq!(UInt32::less_than_fields(idx, 12), 1,
                "vk: public index out of bounds");
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a public value");
              let meta1 = meta_set(mtree, depth, node_idx, 0, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Public(idx), rest))), mfin, s2fin, i3) } ,
            3 => {
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a row selector");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i1, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::IsFirstRow, rest))), mfin, s2fin, i3) } ,
            4 => {
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a row selector");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i1, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::IsLastRow, rest))), mfin, s2fin, i3) } ,
            5 => {
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a row selector");
              let meta1 = meta_set(mtree, depth, node_idx, 0, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i1, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::IsTransition, rest))), mfin, s2fin, i3) } ,
            6 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (da, sa) = meta_get(mtree, depth, a);
              let (db, sb) = meta_get(mtree, depth, b);
              let meta1 = meta_set(mtree, depth, node_idx, max2(da, db), sa + sb - sa * sb);
              let (rest, mfin, s2fin, i4) = read_nodes_n(i3, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Add(a, b), rest))), mfin, s2fin, i4) } ,
            7 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (da, sa) = meta_get(mtree, depth, a);
              let (db, sb) = meta_get(mtree, depth, b);
              let meta1 = meta_set(mtree, depth, node_idx, max2(da, db), sa + sb - sa * sb);
              let (rest, mfin, s2fin, i4) = read_nodes_n(i3, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Sub(a, b), rest))), mfin, s2fin, i4) } ,
            8 => {
              let (a, i2) = read_vk_u16(i1);
              let (b, i3) = read_vk_u16(i2);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              assert_eq!(UInt32::less_than_fields(b, node_idx), 1,
                "vk: expression child must precede its parent");
              let (da, sa) = meta_get(mtree, depth, a);
              let (db, sb) = meta_get(mtree, depth, b);
              let dmul = da + db;
              let _chk = UInt32::from_field(dmul);
              let meta1 = meta_set(mtree, depth, node_idx, dmul, sa + sb - sa * sb);
              let (rest, mfin, s2fin, i4) = read_nodes_n(i3, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Mul(a, b), rest))), mfin, s2fin, i4) } ,
            9 => {
              let (a, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(a, node_idx), 1,
                "vk: expression child must precede its parent");
              let (da, sa) = meta_get(mtree, depth, a);
              let meta1 = meta_set(mtree, depth, node_idx, da, sa);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Neg(a), rest))), mfin, s2fin, i3) } ,
            10 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk: preprocessed column index out of bounds");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Var(0, 0, idx), rest))), mfin, s2fin, i3) } ,
            11 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, pw), 1,
                "vk: preprocessed column index out of bounds");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Var(0, 1, idx), rest))), mfin, s2fin, i3) } ,
            12 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk: main column index out of bounds");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Var(1, 0, idx), rest))), mfin, s2fin, i3) } ,
            13 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(idx, mw), 1,
                "vk: main column index out of bounds");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 0);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max_s2_p1);
              ((&(Lists::Node::Cons(SysNode::Var(1, 1, idx), rest))), mfin, s2fin, i3) } ,
            14 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a stage-2 column");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 1);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max2(max_s2_p1, idx + 1));
              ((&(Lists::Node::Cons(SysNode::Var(2, 0, idx), rest))), mfin, s2fin, i3) } ,
            15 => {
              let (idx, i2) = read_vk_u16(i1);
              assert_eq!(UInt32::less_than_fields(node_idx, lplen), 0,
                "vk: lookup prefix node reads a stage-2 column");
              let meta1 = meta_set(mtree, depth, node_idx, 1, 1);
              let (rest, mfin, s2fin, i3) = read_nodes_n(i2, n - 1, node_idx + 1, lplen, mw, pw, depth, meta1, max2(max_s2_p1, idx + 1));
              ((&(Lists::Node::Cons(SysNode::Var(2, 1, idx), rest))), mfin, s2fin, i3) } ,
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

  fn check_zeros(zeros: Lists::List<Field>, ncount: Field, depth: Field, mtree: MetaTree, acc: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(z, rest) => {
          assert_eq!(UInt32::less_than_fields(z, ncount), 1,
            "vk: constraint root node id out of bounds");
          let (deg, has_s2) = meta_get(mtree, depth, z);
          assert_eq!(has_s2, 0,
            "vk: constraint root reaches a stage-2 column");
          check_zeros(rest, ncount, depth, mtree, max2(acc, deg)) } ,
      }
    }

  fn check_lookup_args(args: Lists::List<Field>, lplen: Field, depth: Field, mtree: MetaTree, acc: Field) -> Field {
      match (*(args)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(a, rest) => {
          assert_eq!(UInt32::less_than_fields(a, lplen), 1,
            "vk: lookup arg exceeds lookup_prefix_len");
          let (deg, _s2) = meta_get(mtree, depth, a);
          check_lookup_args(rest, lplen, depth, mtree, max2(acc, deg)) } ,
      }
    }

  fn check_group_mults(gdegs: GroupDegs, sum: Field, acc: Field) -> Field {
      match (*(gdegs)) {
        GroupDegNode::Nil => { acc } ,
        GroupDegNode::Cons(mdeg, adeg, rest) => {
          let mult_term = mdeg + (sum - adeg);
          let _chk = UInt32::from_field(mult_term);
          check_group_mults(rest, sum, max2(acc, mult_term)) } ,
      }
    }

  fn check_lookup_chunk(lks: Lists::List<SysLookup>, rem: Field, lplen: Field,
      depth: Field, mtree: MetaTree, sum: Field, gdegs: GroupDegs)
      -> (Lists::List<SysLookup>, Field, GroupDegs) {
      match rem {
        0 => { (lks, sum, gdegs) } ,
        _ => {
          match (*(lks)) {
            Lists::Node::Nil => { (lks, sum, gdegs) } ,
            Lists::Node::Cons(lk, rest) => {
              let SysLookup::Mk(m, args) = lk;
              assert_eq!(UInt32::less_than_fields(m, lplen), 1,
                "vk: lookup multiplicity exceeds lookup_prefix_len");
              let (mdeg, _s2) = meta_get(mtree, depth, m);
              let adeg = check_lookup_args(args, lplen, depth, mtree, 0);
              let sum1 = sum + adeg;
              let _chk = UInt32::from_field(sum1);
              check_lookup_chunk(rest, rem - 1, lplen, depth, mtree, sum1,
                (&(GroupDegNode::Cons(mdeg, adeg, gdegs)))) } ,
          } } ,
      }
    }

  fn check_lookup_groups(lks: Lists::List<SysLookup>, k: Field, lplen: Field,
      depth: Field, mtree: MetaTree, acc: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => { acc } ,
        Lists::Node::Cons(_hd, _tl) => {
          let (rest, sum, gdegs) = check_lookup_chunk(lks, k, lplen, depth, mtree, 0, (&(GroupDegNode::Nil)));
          let prod_term = sum + 1;
          let _chk = UInt32::from_field(prod_term);
          let acc1 = max2(acc, prod_term);
          let acc2 = check_group_mults(gdegs, sum, acc1);
          check_lookup_groups(rest, k, lplen, depth, mtree, acc2) } ,
      }
    }

  fn vk_u32_onto(x: Field, tail: Bytes::Stream) -> Bytes::Stream {
      let b = Goldilocks::gl_to_bytes(x);
      (&(Lists::Node::Cons(b[0], (&(Lists::Node::Cons(b[1], (&(Lists::Node::Cons(b[2],
      (&(Lists::Node::Cons(b[3], tail))))))))))))
    }

  fn vk_u32_list_onto(xs: Lists::List<Field>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(xs)) {
        Lists::Node::Nil => { tail } ,
        Lists::Node::Cons(x, rest) => {
          vk_u32_onto(x, vk_u32_list_onto(rest, tail)) } ,
      }
    }

  fn vk_nodes_onto(nodes: Lists::List<SysNode>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(nodes)) {
        Lists::Node::Nil => { tail } ,
        Lists::Node::Cons(nd, rest) => {
          let rest_bytes = vk_nodes_onto(rest, tail);
          match nd {
            SysNode::Const(v) => {
              (&(Lists::Node::Cons(UInt8::BYTE_0, StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(v), rest_bytes)))) } ,
            SysNode::Var(src, off, col) => {
              (&(Lists::Node::Cons(UInt8::BYTE_1, (&(Lists::Node::Cons(UInt8::from_field(src),
                (&(Lists::Node::Cons(UInt8::from_field(off), vk_u32_onto(col, rest_bytes)))))))))) } ,
            SysNode::Public(idx) => {
              (&(Lists::Node::Cons(UInt8::BYTE_2, vk_u32_onto(idx, rest_bytes)))) } ,
            SysNode::IsFirstRow => {
              (&(Lists::Node::Cons(UInt8::BYTE_3, rest_bytes))) } ,
            SysNode::IsLastRow => {
              (&(Lists::Node::Cons(UInt8::BYTE_4, rest_bytes))) } ,
            SysNode::IsTransition => {
              (&(Lists::Node::Cons(UInt8::BYTE_5, rest_bytes))) } ,
            SysNode::Add(a, b) => {
              (&(Lists::Node::Cons(UInt8::BYTE_6, vk_u32_onto(a, vk_u32_onto(b, rest_bytes))))) } ,
            SysNode::Sub(a, b) => {
              (&(Lists::Node::Cons(UInt8::BYTE_7, vk_u32_onto(a, vk_u32_onto(b, rest_bytes))))) } ,
            SysNode::Mul(a, b) => {
              (&(Lists::Node::Cons(UInt8::BYTE_8, vk_u32_onto(a, vk_u32_onto(b, rest_bytes))))) } ,
            SysNode::Neg(a) => {
              (&(Lists::Node::Cons(UInt8::BYTE_9, vk_u32_onto(a, rest_bytes)))) } ,
          } } ,
      }
    }

  fn vk_lookups_onto(lks: Lists::List<SysLookup>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(lks)) {
        Lists::Node::Nil => { tail } ,
        Lists::Node::Cons(lk, rest) => {
          let SysLookup::Mk(m, args) = lk;
          let rest_bytes = vk_lookups_onto(rest, tail);
          vk_u32_onto(m, StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(Lists::length(args)),
            vk_u32_list_onto(args, rest_bytes))) } ,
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

  inline fn read_sys_circuit(base: Bytes::Stream, max_md_plus1: Field)
      -> (SysCircuit, [UInt64::U64; 7], (Field, Field, Field, Field), Bytes::Stream) {
      let (mw, mwl, c1) = read_vk_u16_limb(base);
      let (pw, pwl, c2) = read_vk_u16_limb(c1);
      let (ph, phl, c3) = read_vk_u32_limb(c2);
      assert_eq!(Fields::is_zero(pw), Fields::is_zero(ph),
        "vk: preprocessed_width == 0 must match preprocessed_height == 0");
      let ph_pop = byte_popcount(phl[0]) + byte_popcount(phl[1])
        + byte_popcount(phl[2]) + byte_popcount(phl[3]);
      assert_eq!(ph_pop * (ph_pop - 1), 0,
        "vk: preprocessed_height must be zero or a power of two");
      let (md, mdl, c4) = read_vk_u16_limb(c3);
      let (k, c4b) = read_vk_tag(c4);
      assert_eq!(Fields::is_zero(k), 0);
      assert_eq!(UInt32::less_than_fields(k, 9), 1);
      let (ncount, c5a) = read_vk_u16(c4b);
      let (lplen, c5) = read_vk_u16(c5a);
      assert_eq!(UInt32::less_than_fields(lplen, ncount + 1), 1,
        "vk: lookup_prefix_len exceeds node_count");
      let depth = meta_depth(ncount);
      let (nodes, mtree, max_s2_p1, c6) =
        read_nodes_n(c5, ncount, 0, lplen, mw, pw, depth, (&(MetaTreeNode::Empty)), 0);
      let (zcount, c7) = read_vk_u16(c6);
      let (zeros, c8) = read_node_ids_n(c7, zcount);
      let (lcount, c9) = read_vk_u16(c8);
      let (lks, c10) = read_sys_lookups_n(c9, lcount);

      let groups = lookup_groups_count(lcount, 0, k);
      let gslots = groups + Fields::is_zero(groups);
      let s2w = gslots + gslots + gslots;
      assert_eq!(UInt32::less_than_fields(max_s2_p1, s2w + 1), 1,
        "vk: stage-2 column index out of bounds");

      let user_max_deg = check_zeros(zeros, ncount, depth, mtree, 0);
      let lookup_deg = check_lookup_groups(lks, k, lplen, depth, mtree, 1);
      let expected_md = max2(user_max_deg, lookup_deg);
      assert_eq!(md, expected_md,
        "vk: max_constraint_degree does not match derived degree");
      assert_eq!(UInt32::less_than_fields(md, max_md_plus1), 1,
        "vk: max_constraint_degree exceeds blowup budget");

      let ccl = Goldilocks::gl_to_bytes(zcount + s2w);
      let s2wl = Goldilocks::gl_to_bytes(s2w);
      let kl = Goldilocks::gl_to_bytes(k);
      (SysCircuit::Mk(nodes, ncount, zeros, md, lks, k, mw, pw, ph, s2w),
       [ccl, mdl, phl, pwl, mwl, s2wl, kl],
       (lcount, lplen, user_max_deg, zcount),
       c10)
    }

  inline fn cons_shape7(l: [UInt64::U64; 7], tail: Lists::List<UInt64::U64>) -> Lists::List<UInt64::U64> {
      (&(Lists::Node::Cons(l[0], (&(Lists::Node::Cons(l[1], (&(Lists::Node::Cons(l[2],
      (&(Lists::Node::Cons(l[3], (&(Lists::Node::Cons(l[4], (&(Lists::Node::Cons(l[5],
      (&(Lists::Node::Cons(l[6], tail)))))))))))))))))))))
    }

  fn vk_circuit_onto(circ: SysCircuit, shape7: [UInt64::U64; 7],
      meta4: (Field, Field, Field, Field), tail: Bytes::Stream) -> Bytes::Stream {
      let SysCircuit::Mk(nodes, ncount, zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
      let (lcount, lplen, user_max_deg, zcount) = meta4;
      let l_twelve = [UInt8::BYTE_12, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                      UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let lcount_b = Goldilocks::gl_to_bytes(lcount);
      let s_lks = StarkVerifier::b8_onto(lcount_b, vk_lookups_onto(lks, tail));
      let s_zeros = StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(zcount), vk_u32_list_onto(zeros, s_lks));
      let s_nodes = StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(ncount), vk_nodes_onto(nodes, s_zeros));
      StarkVerifier::b8_onto(shape7[4],
        StarkVerifier::b8_onto(shape7[3],
          StarkVerifier::b8_onto(shape7[2],
            StarkVerifier::b8_onto(lcount_b,
              StarkVerifier::b8_onto(shape7[5],
                StarkVerifier::b8_onto(l_twelve,
                  StarkVerifier::b8_onto(shape7[6],
                    StarkVerifier::b8_onto(shape7[0],
                      StarkVerifier::b8_onto(shape7[1],
                        StarkVerifier::b8_onto(Goldilocks::gl_to_bytes(lplen),
                          vk_u32_onto(user_max_deg, s_nodes)))))))))))
    }

  fn read_sys_circuits_n(i: Bytes::Stream, n: Field, max_md_plus1: Field)
      -> (Lists::List<SysCircuit>, Lists::List<UInt64::U64>, Bytes::Stream, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), (&(Lists::Node::Nil)), i) } ,
        _ => {
          let (x, xl, xm, j) = read_sys_circuit(i, max_md_plus1);
          let (rest, lrest, vk_rest, j2) = read_sys_circuits_n(j, n - 1, max_md_plus1);
          ((&(Lists::Node::Cons(x, rest))), cons_shape7(xl, lrest), vk_circuit_onto(x, xl, xm, vk_rest), j2) } ,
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

  fn read_opt_idx_n(i: Bytes::Stream, circuits: Lists::List<SysCircuit>, cnt: Field, has_commit: Field)
      -> (Lists::List<OptIdx>, Bytes::Stream) {
      match (*(circuits)) {
        Lists::Node::Nil => {
          assert_eq!(has_commit, 1 - Fields::is_zero(cnt),
            "vk: preprocessed commit presence must match preprocessed circuits");
          ((&(Lists::Node::Nil)), i) } ,
        Lists::Node::Cons(circ, crest) => {
          let SysCircuit::Mk(_nodes, _ncount, _zeros, _md, _lks, _k, _mw, _pw, ph, _s2w) = circ;
          let (v, j) = read_vk_u16(i);
          match v {
            65535 => {
              assert_eq!(ph, 0, "vk: circuit with preprocessed_height has no preprocessed index");
              let (rest, j2) = read_opt_idx_n(j, crest, cnt, has_commit);
              ((&(Lists::Node::Cons(OptIdx::NoIdx, rest))), j2) } ,
            _ => {
              assert_eq!(Fields::is_zero(ph), 0, "vk: preprocessed index for circuit with zero preprocessed_height");
              assert_eq!(has_commit, 1, "vk: preprocessed index requires preprocessed commit");
              assert_eq!(v, cnt);
              let (rest, j2) = read_opt_idx_n(j, crest, cnt + 1, has_commit);
              ((&(Lists::Node::Cons(OptIdx::SomeIdx(v), rest))), j2) } ,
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
      (SysParams::Mk(p0, p1, p2, p3, p4, p5, p6),
       (&(Lists::Node::Cons(l0, (&(Lists::Node::Cons(l1, (&(Lists::Node::Cons(l2,
       (&(Lists::Node::Cons(l3, (&(Lists::Node::Cons(l4, (&(Lists::Node::Cons(l5,
       (&(Lists::Node::Cons(l6, (&(Lists::Node::Nil))))))))))))))))))))))),
       j6)
    }

  inline fn read_system(i: Bytes::Stream) -> (Sys, Bytes::Stream) {
      let (proto_ver, i0) = read_vk_u16(i);
      assert_eq!(proto_ver, 6, "vk: only Protocol v6 is accepted");
      let (ext_deg, i1) = read_vk_u16(i0);
      assert_eq!(ext_deg, 3, "vk: only Fp^3 cubic extension (degree 3) is accepted");
      let (fri_batching, i2) = read_vk_u16(i1);
      assert_eq!(fri_batching, 1, "vk: only FriBatching::Tensor (tag 1) is accepted");
      let (vk_digest, i3) = read_vk_digest(i2);
      let (params, plimbs, j) = read_sys_params(i3);
      let SysParams::Mk(log_blowup, _cap_h, _log_fp, _max_la, _nq, _cpow, _qpow) = params;
      assert_eq!(UInt32::less_than_fields(0, log_blowup), 1,
        "vk: log_blowup must be >= 1");
      assert_eq!(UInt32::less_than_fields(log_blowup, 33), 1,
        "vk: log_blowup exceeds 32");
      let max_md_plus1 = match UInt32::less_than_fields(log_blowup, 16) {
        1 => { StarkVerifier::pow2(log_blowup) + 2 } ,
        _ => { 65536 } ,
      };
      let (n, nlimb, j1) = read_vk_u16_limb(j);
      let (circuits, climbs, vk_circuits, j2) = read_sys_circuits_n(j1, n, max_md_plus1);
      let l_zero = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_one = [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_two = [UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let l_three = [UInt8::BYTE_3, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      -- Recompute canonical `vk_digest = BLAKE3_derive_key("multi-stark/v6/vk")(vkDigestPreimage)`
      -- and enforce exact equality with the serialized header digest.
      let vk_preimage = StarkVerifier::b8_onto(l_three,
        (&(Lists::Node::Cons(UInt8::BYTE_2, StarkVerifier::b8_onto(nlimb, vk_circuits)))));
      let vk_cv = v6_vk_cv();
      let computed_vk = StarkHash::b3_to_digest(StarkHash::b3_dk_hash((&(vk_cv)), vk_preimage));
      assert_eq!(StarkHash::digest_eq((&(computed_vk)), (&(vk_digest))), 1,
        "vk: vk_digest mismatch");
      let (commit, j3) = read_opt_commit(j2);
      let has_commit = match commit {
        OptCommit::NoCommit => {  0 } ,
        OptCommit::SomeCommit(_c) => {  1 } ,
      };
      let (indices, j4) = read_opt_idx_n(j3, circuits, 0, has_commit);
      -- Transcript limbs matching `build_v6_challenger_seed` (11 u64s) followed by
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

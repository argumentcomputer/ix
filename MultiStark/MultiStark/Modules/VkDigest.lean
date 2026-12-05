import Aiur.Modules.Frontend

/-! Canonical Protocol v6 circuit-graph encoding committed by the inner key. The dense key
uses shorter tags and integers than the BLAKE3 preimage in CertiFRI's `feed_vk_digest_bytes`. -/

namespace MultiStark.Source

def vkDigest : Aiur.Modules.Program Nat := aiur⟦
module VkDigest {
  inline fn context_cv() -> [UInt32::U32; 8] {
      [UInt32::from_bytes([UInt8::BYTE_101, UInt8::BYTE_150, UInt8::BYTE_8, UInt8::BYTE_215]),
       UInt32::from_bytes([UInt8::BYTE_199, UInt8::BYTE_179, UInt8::BYTE_81, UInt8::BYTE_45]),
       UInt32::from_bytes([UInt8::BYTE_51, UInt8::BYTE_28, UInt8::BYTE_55, UInt8::BYTE_30]),
       UInt32::from_bytes([UInt8::BYTE_161, UInt8::BYTE_18, UInt8::BYTE_78, UInt8::BYTE_50]),
       UInt32::from_bytes([UInt8::BYTE_255, UInt8::BYTE_251, UInt8::BYTE_85, UInt8::BYTE_179]),
       UInt32::from_bytes([UInt8::BYTE_74, UInt8::BYTE_138, UInt8::BYTE_43, UInt8::BYTE_64]),
       UInt32::from_bytes([UInt8::BYTE_137, UInt8::BYTE_108, UInt8::BYTE_37, UInt8::BYTE_216]),
       UInt32::from_bytes([UInt8::BYTE_194, UInt8::BYTE_57, UInt8::BYTE_244, UInt8::BYTE_177])]
    }

  inline fn u32_onto(x: Field, tail: Bytes::Stream) -> Bytes::Stream {
      StarkHash::b3_w4_onto(UInt32::from_field(x), tail)
    }

  fn u64_onto(x: Field, tail: Bytes::Stream) -> Bytes::Stream {
      let b = Goldilocks::gl_to_bytes(x);
      (&(Lists::Node::Cons(b[0], (&(Lists::Node::Cons(b[1], (&(Lists::Node::Cons(b[2],
      (&(Lists::Node::Cons(b[3], (&(Lists::Node::Cons(b[4], (&(Lists::Node::Cons(b[5],
      (&(Lists::Node::Cons(b[6], (&(Lists::Node::Cons(b[7], tail))))))))))))))))))))))))
    }

  fn node_onto(nd: SystemDeserialize::SysNode, tail: Bytes::Stream) -> Bytes::Stream {
      match nd {
        SystemDeserialize::SysNode::Const(v) => (&(Lists::Node::Cons(UInt8::BYTE_0, u64_onto(v, tail)))),
        SystemDeserialize::SysNode::Var(src, off, col) => {
          let ob = (&(Lists::Node::Cons(UInt8::from_field(off), u32_onto(col, tail))));
          let sb = (&(Lists::Node::Cons(UInt8::from_field(src), ob)));
          (&(Lists::Node::Cons(UInt8::BYTE_1, sb))) },
        SystemDeserialize::SysNode::Public(i) => (&(Lists::Node::Cons(UInt8::BYTE_2, u32_onto(i, tail)))),
        SystemDeserialize::SysNode::IsFirstRow => (&(Lists::Node::Cons(UInt8::BYTE_3, tail))),
        SystemDeserialize::SysNode::IsLastRow => (&(Lists::Node::Cons(UInt8::BYTE_4, tail))),
        SystemDeserialize::SysNode::IsTransition => (&(Lists::Node::Cons(UInt8::BYTE_5, tail))),
        SystemDeserialize::SysNode::Add(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_6, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserialize::SysNode::Sub(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_7, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserialize::SysNode::Mul(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_8, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserialize::SysNode::Neg(a) => (&(Lists::Node::Cons(UInt8::BYTE_9, u32_onto(a, tail)))),
      }
    }

  inline fn max_degree(a: Field, b: Field) -> Field {
      a + UInt32::less_than_fields(a, b) * (b - a)
    }

  -- Prior degrees are stored newest first. The dense reader already requires each
  -- child index to be strictly smaller than the current index.
  inline fn prior(ds: Lists::List<Field>, n: Field, child: Field) -> Field {
      Lists::lookup(ds, n - 1 - child)
    }

  fn degree(nd: SystemDeserialize::SysNode, ds: Lists::List<Field>, n: Field,
        in_prefix: Field) -> Field {
      match nd {
        SystemDeserialize::SysNode::Const(_v) => 0,
        SystemDeserialize::SysNode::Var(src, _off, _col) => {
          assert_eq!(in_prefix * Fields::is_zero(src - 2), 0, "vk: stage-2 column in lookup prefix");
          1 },
        SystemDeserialize::SysNode::Public(_i) => {
          assert_eq!(in_prefix, 0, "vk: public input in lookup prefix"); 0 },
        SystemDeserialize::SysNode::IsFirstRow => {
          assert_eq!(in_prefix, 0, "vk: row selector in lookup prefix"); 1 },
        SystemDeserialize::SysNode::IsLastRow => {
          assert_eq!(in_prefix, 0, "vk: row selector in lookup prefix"); 1 },
        SystemDeserialize::SysNode::IsTransition => {
          assert_eq!(in_prefix, 0, "vk: row selector in lookup prefix"); 0 },
        SystemDeserialize::SysNode::Add(a, b) => max_degree(prior(ds, n, a), prior(ds, n, b)),
        SystemDeserialize::SysNode::Sub(a, b) => max_degree(prior(ds, n, a), prior(ds, n, b)),
        SystemDeserialize::SysNode::Mul(a, b) =>
          UInt32::compact_field(UInt32::compact_from_field(prior(ds, n, a) + prior(ds, n, b))),
        SystemDeserialize::SysNode::Neg(a) => prior(ds, n, a),
      }
    }

  fn nodes_onto(nodes: Lists::List<SystemDeserialize::SysNode>, ds: Lists::List<Field>,
        idx: Field, lp: Field, tail: Bytes::Stream) -> (Bytes::Stream, Lists::List<Field>) {
      match *nodes {
        Lists::Node::Nil => (tail, ds),
        Lists::Node::Cons(nd, rest) => {
          let d = degree(nd, ds, idx, UInt32::less_than_fields(idx, lp));
          let (bytes, all) = nodes_onto(rest, (&(Lists::Node::Cons(d, ds))), idx + 1, lp, tail);
          (node_onto(nd, bytes), all) },
      }
    }

  fn ids_onto(ids: Lists::List<Field>, limit: Field, tail: Bytes::Stream) -> Bytes::Stream {
      match *ids {
        Lists::Node::Nil => tail,
        Lists::Node::Cons(id, rest) => {
          assert_eq!(UInt32::less_than_fields(id, limit), 1, "vk: root outside node bound");
          u32_onto(id, ids_onto(rest, limit, tail)) },
      }
    }

  fn lookups_onto(ls: Lists::List<SystemDeserialize::SysLookup>, lp: Field,
        tail: Bytes::Stream) -> Bytes::Stream {
      match *ls {
        Lists::Node::Nil => tail,
        Lists::Node::Cons(l, rest) => {
          let SystemDeserialize::SysLookup::Mk(m, args) = l;
          assert_eq!(UInt32::less_than_fields(m, lp), 1, "vk: multiplicity outside lookup prefix");
          let next = lookups_onto(rest, lp, tail);
          u32_onto(m, u64_onto(Lists::length(args), ids_onto(args, lp, next))) },
      }
    }

  fn zero_degree(zeros: Lists::List<Field>, ds: Lists::List<Field>, n: Field,
        largest: Field) -> Field {
      match *zeros {
        Lists::Node::Nil => largest,
        Lists::Node::Cons(z, rest) => zero_degree(rest, ds, n, max_degree(largest, prior(ds, n, z))),
      }
    }

  fn circuit_onto(c: SystemDeserialize::SysCircuit, lp: Field, tail: Bytes::Stream) -> Bytes::Stream {
      let SystemDeserialize::SysCircuit::Mk(nodes, n, zeros, md, ls, k, mw, pw, ph, s2w) = c;
      let nl = Lists::length(ls);
      let nz = Lists::length(zeros);
      let lookup_bytes = u64_onto(nl, lookups_onto(ls, lp, tail));
      let zero_bytes = u64_onto(nz, ids_onto(zeros, n, lookup_bytes));
      let (node_bytes, degrees) = nodes_onto(nodes, (&(Lists::Node::Nil)), 0, lp, zero_bytes);
      let graph = u32_onto(zero_degree(zeros, degrees, n, 0), u64_onto(n, node_bytes));
      let metadata = u64_onto(nz + s2w, u64_onto(md, u64_onto(lp, graph)));
      u64_onto(mw, u64_onto(pw, u64_onto(ph, u64_onto(nl,
        u64_onto(s2w, u64_onto(12, u64_onto(k, metadata)))))))
    }

  fn assert_digest(header: ProofDeserialize::Digest, n: Field, circuits: Bytes::Stream) -> () {
      let material = u64_onto(3, (&(Lists::Node::Cons(UInt8::BYTE_2, u64_onto(n, circuits)))));
      let digest = StarkHash::b3_to_digest(StarkHash::b3_dk_hash((&(context_cv())), material));
      assert_eq!(StarkHash::digest_eq((&(header)), (&(digest))), 1, "vk: canonical circuit digest mismatch");
    }
}
⟧

end MultiStark.Source

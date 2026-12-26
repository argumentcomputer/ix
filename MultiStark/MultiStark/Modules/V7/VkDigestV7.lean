import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Canonical Verifying-Key Digest (`VkDigestV7`)

Recomputes `multi_stark::system::compute_vk_digest_v7::<Val, ExtVal5>` in-circuit
under RFC 7693 `BLAKE2b-512` (`personal = "ix/v7/vk/digest\0"`):
`u64(5) || u8(1) || u64(3) || u64(n_circuits) || per_circuit(...)`
with `num_publics = 20` (`4 * 5`), ZERO `BLAKE3` and ZERO `Fp^3`. -/

namespace MultiStark.V7

def vkDigestV7 : Aiur.Modules.Program Nat := aiur⟦
module VkDigestV7 {
  inline fn u32_onto(x: Field, tail: Bytes::Stream) -> Bytes::Stream {
      let raw = hint::<[Field; 4]>("u32.bytes", x);
      let (u0, u1) = UInt8::from_fields(raw[0], raw[1]);
      let (u2, u3) = UInt8::from_fields(raw[2], raw[3]);
      assert_eq!(UInt8::to_field(u0) + 256 * UInt8::to_field(u1)
        + 65536 * UInt8::to_field(u2) + 16777216 * UInt8::to_field(u3), x);
      (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
        (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3, tail))))))))))))
    }

  fn node_onto(nd: SystemDeserializeV7::SysNodeV7, tail: Bytes::Stream) -> Bytes::Stream {
      match nd {
        SystemDeserializeV7::SysNodeV7::Const(v) =>
          (&(Lists::Node::Cons(UInt8::BYTE_0, BatchVerifierV7::count_onto(v, tail)))),
        SystemDeserializeV7::SysNodeV7::Var(src, off, col) => {
          let ob = (&(Lists::Node::Cons(UInt8::from_field(off), u32_onto(col, tail))));
          let sb = (&(Lists::Node::Cons(UInt8::from_field(src), ob)));
          (&(Lists::Node::Cons(UInt8::BYTE_1, sb))) },
        SystemDeserializeV7::SysNodeV7::Public(i) =>
          (&(Lists::Node::Cons(UInt8::BYTE_2, u32_onto(i, tail)))),
        SystemDeserializeV7::SysNodeV7::IsFirstRow =>
          (&(Lists::Node::Cons(UInt8::BYTE_3, tail))),
        SystemDeserializeV7::SysNodeV7::IsLastRow =>
          (&(Lists::Node::Cons(UInt8::BYTE_4, tail))),
        SystemDeserializeV7::SysNodeV7::IsTransition =>
          (&(Lists::Node::Cons(UInt8::BYTE_5, tail))),
        SystemDeserializeV7::SysNodeV7::Add(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_6, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserializeV7::SysNodeV7::Sub(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_7, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserializeV7::SysNodeV7::Mul(a, b) =>
          (&(Lists::Node::Cons(UInt8::BYTE_8, u32_onto(a, u32_onto(b, tail))))),
        SystemDeserializeV7::SysNodeV7::Neg(a) =>
          (&(Lists::Node::Cons(UInt8::BYTE_9, u32_onto(a, tail)))),
      }
    }

  fn drop_power(ds: Lists::List<Field>, log: Field) -> Lists::List<Field> {
      match log {
        0 => { let Lists::Node::Cons(_d, rest) = *ds; rest },
        _ => {
          let smaller = log - 1;
          let half = drop_power(ds, smaller);
          drop_power(half, smaller) },
      }
    }

  fn lookup_jumps(ds: Lists::List<Field>, distance: Field, rounds: Field) -> Field {
      match UInt32::less_than_fields(distance, 16) {
        1 => Lists::lookup(ds, distance),
        0 => match rounds {
          0 => Lists::lookup(ds, distance),
          _ => {
            let log = rounds + 3;
            let step = BatchVerifierV7::pow2(log);
            match UInt32::less_than_fields(distance, step) {
              1 => lookup_jumps(ds, distance, rounds - 1),
              0 => lookup_jumps(drop_power(ds, log), distance - step, rounds - 1),
            } },
        },
      }
    }

  inline fn prior(ds: Lists::List<Field>, n: Field, child: Field) -> Field {
      assert_eq!(UInt32::less_than_fields(child, n), 1, "vk v7: invalid degree reference");
      lookup_jumps(ds, n - 1 - child, 12)
    }

  fn degree(nd: SystemDeserializeV7::SysNodeV7, ds: Lists::List<Field>, n: Field,
        in_prefix: Field) -> Field {
      match nd {
        SystemDeserializeV7::SysNodeV7::Const(_v) => 0,
        SystemDeserializeV7::SysNodeV7::Var(src, _off, _col) => {
          assert_eq!(in_prefix * Fields::is_zero(src - 2), 0, "vk v7: stage-2 column in lookup prefix");
          1 },
        SystemDeserializeV7::SysNodeV7::Public(_i) => {
          assert_eq!(in_prefix, 0, "vk v7: public input in lookup prefix"); 0 },
        SystemDeserializeV7::SysNodeV7::IsFirstRow => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix"); 1 },
        SystemDeserializeV7::SysNodeV7::IsLastRow => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix"); 1 },
        SystemDeserializeV7::SysNodeV7::IsTransition => {
          assert_eq!(in_prefix, 0, "vk v7: row selector in lookup prefix"); 0 },
        SystemDeserializeV7::SysNodeV7::Add(a, b) =>
          BatchVerifierV7::field_max(prior(ds, n, a), prior(ds, n, b)),
        SystemDeserializeV7::SysNodeV7::Sub(a, b) =>
          BatchVerifierV7::field_max(prior(ds, n, a), prior(ds, n, b)),
        SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
          let d = prior(ds, n, a) + prior(ds, n, b);
          UInt32::from_field(d);
          d },
        SystemDeserializeV7::SysNodeV7::Neg(a) => prior(ds, n, a),
      }
    }

  fn nodes_onto(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, ds: Lists::List<Field>,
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
          assert_eq!(UInt32::less_than_fields(id, limit), 1, "vk v7: root outside node bound");
          u32_onto(id, ids_onto(rest, limit, tail)) },
      }
    }

  fn lookups_onto(ls: Lists::List<SystemDeserializeV7::SysLookupV7>, lp: Field,
        tail: Bytes::Stream) -> Bytes::Stream {
      match *ls {
        Lists::Node::Nil => tail,
        Lists::Node::Cons(l, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(m, args) = l;
          assert_eq!(UInt32::less_than_fields(m, lp), 1, "vk v7: multiplicity outside lookup prefix");
          let next = lookups_onto(rest, lp, tail);
          u32_onto(m, BatchVerifierV7::count_onto(Lists::length(args), ids_onto(args, lp, next))) },
      }
    }

  fn zero_degree(zeros: Lists::List<Field>, ds: Lists::List<Field>, n: Field,
        largest: Field) -> Field {
      match *zeros {
        Lists::Node::Nil => largest,
        Lists::Node::Cons(z, rest) =>
          zero_degree(rest, ds, n, BatchVerifierV7::field_max(largest, prior(ds, n, z))),
      }
    }

  fn circuit_onto(c: SystemDeserializeV7::SysCircuitV7, lp: Field, tail: Bytes::Stream) -> Bytes::Stream {
      let SystemDeserializeV7::SysCircuitV7::Mk(nodes, n, zeros, md, ls, k, mw, pw, ph, s2w) = c;
      let nl = Lists::length(ls);
      let nz = Lists::length(zeros);
      let lookup_bytes = BatchVerifierV7::count_onto(nl, lookups_onto(ls, lp, tail));
      let zero_bytes = BatchVerifierV7::count_onto(nz, ids_onto(zeros, n, lookup_bytes));
      let (node_bytes, degrees) = nodes_onto(nodes, (&(Lists::Node::Nil)), 0, lp, zero_bytes);
      let graph = u32_onto(zero_degree(zeros, degrees, n, 0), BatchVerifierV7::count_onto(n, node_bytes));
      let metadata = BatchVerifierV7::count_onto(nz + s2w,
        BatchVerifierV7::count_onto(md, BatchVerifierV7::count_onto(lp, graph)));
      -- `num_publics = 4 * 5 = 20` for `Goldilocks^5`.
      BatchVerifierV7::count_onto(mw, BatchVerifierV7::count_onto(pw, BatchVerifierV7::count_onto(ph,
        BatchVerifierV7::count_onto(nl, BatchVerifierV7::count_onto(s2w,
          BatchVerifierV7::count_onto(20, BatchVerifierV7::count_onto(k, metadata)))))))
    }

  -- `BLAKE2b-512` (`personal = "ix/v7/vk/digest\0"`) over
  -- `u64(5) || u8(1) || u64(3) || u64(n) || circuits`.
  fn assert_digest(header: ProofDeserializeV7::Digest64, n: Field, circuits: Bytes::Stream) -> () {
      let with_w = BatchVerifierV7::count_onto(3, BatchVerifierV7::count_onto(n, circuits));
      let material = BatchVerifierV7::count_onto(5, (&(Lists::Node::Cons(UInt8::BYTE_1, with_w))));
      let digest = ChallengerV7::hash_stream(TranscriptV7::init_v7_vk(), material);
      assert_eq!(V7Primitives::digest64_eq(header, digest), 1, "vk v7: canonical circuit digest mismatch");
    }
}
⟧

end MultiStark.V7

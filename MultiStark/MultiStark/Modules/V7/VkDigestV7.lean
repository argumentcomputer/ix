import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Canonical Verifying-Key Digest & Radix-8 Array (`VkDigestV7`)

Recomputes `multi_stark::system::compute_vk_digest_v7::<Val, ExtVal5>` in-circuit
under RFC 7693 `BLAKE2b-512` (`personal = "ix/v7/vk/digest\0"`):
`u64(5) || u8(1) || u64(3) || u64(n_circuits) || per_circuit(...)`
with `num_publics = 20` (`4 * 5`), ZERO `BLAKE3` and ZERO `Fp^3`.

Also provides the non-recursive `O(1)`-depth (depth <= 5, 65,536-capacity) persistent
append-only radix-8 tree `AppendTree8<T>` over `<ROM:8>` used across `SystemDeserializeV7`
and `RomAdmissionV7` (eliminating `O(log^2 N)` `drop_power`/`lookup_jumps` scans). -/

namespace MultiStark.V7

def vkDigestV7 : Aiur.Modules.Program Nat := aiur⟦
module VkDigestV7 {
  -- Nominal zero-tag-overhead wrapper over `&[T; 8]` (1 wire word, `<ROM:8>` storage,
  -- `O(depth)` type-AST size instead of `9^depth`).
  enum Arr8<T> { Mk(&[T; 8]) }

  inline fn arr8_fill<T>(v: T) -> Arr8<T> {
      Arr8::Mk(&([v, v, v, v, v, v, v, v]))
    }

  -- Persistent append-only 8-ary radix tree covering all `u16` indices `0..65535`.
  -- Every internal & leaf block is a width-8 array sharing 4-lane vectorized `<ROM:8>`.
  enum AppendTree8<T> {
      Mk(
        Field, Field, Field, Field, Field, Field,
        Arr8<T>,
        Arr8<Arr8<T>>,
        Arr8<Arr8<Arr8<T>>>,
        Arr8<Arr8<Arr8<Arr8<T>>>>,
        Arr8<Arr8<Arr8<Arr8<Arr8<T>>>>>,
        Arr8<Arr8<Arr8<Arr8<Arr8<T>>>>>
      )
    }

  fn get8<T>(arr: Arr8<T>, d: Field) -> T {
      let Arr8::Mk(p) = arr;
      let a = *(p);
      match d {
        0 => { a[0] } ,
        1 => { a[1] } ,
        2 => { a[2] } ,
        3 => { a[3] } ,
        4 => { a[4] } ,
        5 => { a[5] } ,
        6 => { a[6] } ,
        _ => { a[7] } ,
      }
    }

  fn set8<T>(arr: Arr8<T>, d: Field, v: T) -> Arr8<T> {
      let Arr8::Mk(p) = arr;
      let a = *(p);
      let out = match d {
        0 => { [v, a[1], a[2], a[3], a[4], a[5], a[6], a[7]] } ,
        1 => { [a[0], v, a[2], a[3], a[4], a[5], a[6], a[7]] } ,
        2 => { [a[0], a[1], v, a[3], a[4], a[5], a[6], a[7]] } ,
        3 => { [a[0], a[1], a[2], v, a[4], a[5], a[6], a[7]] } ,
        4 => { [a[0], a[1], a[2], a[3], v, a[5], a[6], a[7]] } ,
        5 => { [a[0], a[1], a[2], a[3], a[4], v, a[6], a[7]] } ,
        6 => { [a[0], a[1], a[2], a[3], a[4], a[5], v, a[7]] } ,
        _ => { [a[0], a[1], a[2], a[3], a[4], a[5], a[6], v] } ,
      };
      Arr8::Mk(&(out))
    }

  -- Sound canonical `u16` decomposition into octal digits `(d0, d1, d2, d3, d4, d5)`
  -- satisfying `d0 + 8*d1 + 64*d2 + 512*d3 + 4096*d4 + 32768*d5 == x` and `0 <= x < 65536`.
  inline fn u16_to_octal(x: Field) -> (Field, Field, Field, Field, Field, Field) {
      let raw = hint::<[Field; 4]>("u32.bytes", x);
      let (u0, u1) = UInt8::from_fields(raw[0], raw[1]);
      assert_eq!(UInt8::to_field(u0) + 256 * UInt8::to_field(u1), x);
      let b0 = UInt8::bit_decomposition(u0);
      let b1 = UInt8::bit_decomposition(u1);
      (b0[0] + 2 * b0[1] + 4 * b0[2],
       b0[3] + 2 * b0[4] + 4 * b0[5],
       b0[6] + 2 * b0[7] + 4 * b1[0],
       b1[1] + 2 * b1[2] + 4 * b1[3],
       b1[4] + 2 * b1[5] + 4 * b1[6],
       b1[7])
    }

  fn tree8_empty<T>(zero: T) -> &AppendTree8<T> {
      let e0 = arr8_fill(zero);
      let e1 = arr8_fill(e0);
      let e2 = arr8_fill(e1);
      let e3 = arr8_fill(e2);
      let e4 = arr8_fill(e3);
      &(AppendTree8::Mk(0, 0, 0, 0, 0, 0, e0, e1, e2, e3, e4, e4))
    }

  fn tree8_push<T>(t: &AppendTree8<T>, val: T, zero: T) -> &AppendTree8<T> {
      let AppendTree8::Mk(i0, i1, i2, i3, i4, i5, b0, b1, b2, b3, b4, h0) = *(t);
      let nb0 = set8(b0, i0, val);
      match Fields::is_zero(i0 - 7) {
        0 => { &(AppendTree8::Mk(i0 + 1, i1, i2, i3, i4, i5, nb0, b1, b2, b3, b4, h0)) } ,
        _ => {
          let e0 = arr8_fill(zero);
          let nb1 = set8(b1, i1, nb0);
          match Fields::is_zero(i1 - 7) {
            0 => { &(AppendTree8::Mk(0, i1 + 1, i2, i3, i4, i5, e0, nb1, b2, b3, b4, h0)) } ,
            _ => {
              let e1 = arr8_fill(e0);
              let nb2 = set8(b2, i2, nb1);
              match Fields::is_zero(i2 - 7) {
                0 => { &(AppendTree8::Mk(0, 0, i2 + 1, i3, i4, i5, e0, e1, nb2, b3, b4, h0)) } ,
                _ => {
                  let e2 = arr8_fill(e1);
                  let nb3 = set8(b3, i3, nb2);
                  match Fields::is_zero(i3 - 7) {
                    0 => { &(AppendTree8::Mk(0, 0, 0, i3 + 1, i4, i5, e0, e1, e2, nb3, b4, h0)) } ,
                    _ => {
                      let e3 = arr8_fill(e2);
                      let nb4 = set8(b4, i4, nb3);
                      match Fields::is_zero(i4 - 7) {
                        0 => { &(AppendTree8::Mk(0, 0, 0, 0, i4 + 1, i5, e0, e1, e2, e3, nb4, h0)) } ,
                        _ => {
                          let e4 = arr8_fill(e3);
                          match i5 {
                            0 => { &(AppendTree8::Mk(0, 0, 0, 0, 0, 1, e0, e1, e2, e3, e4, nb4)) } ,
                            _ => { &(AppendTree8::Mk(0, 0, 0, 0, 0, 1, e0, e1, e2, e3, nb4, h0)) } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

  fn tree8_get<T>(t: &AppendTree8<T>, child: Field) -> T {
      let (d0, d1, d2, d3, d4, d5) = u16_to_octal(child);
      let AppendTree8::Mk(_i0, i1, i2, i3, i4, i5, b0, b1, b2, b3, b4, h0) = *(t);
      match Fields::is_zero(d5 - i5) {
        0 => {
          let n3 = get8(h0, d4);
          let n2 = get8(n3, d3);
          let n1 = get8(n2, d2);
          let n0 = get8(n1, d1);
          get8(n0, d0) } ,
        _ => {
          match Fields::is_zero(d4 - i4) {
            0 => {
              let n2 = get8(get8(b4, d4), d3);
              let n1 = get8(n2, d2);
              get8(get8(n1, d1), d0) } ,
            _ => {
              match Fields::is_zero(d3 - i3) {
                0 => {
                  let n1 = get8(get8(b3, d3), d2);
                  get8(get8(n1, d1), d0) } ,
                _ => {
                  match Fields::is_zero(d2 - i2) {
                    0 => { get8(get8(get8(b2, d2), d1), d0) } ,
                    _ => {
                      match Fields::is_zero(d1 - i1) {
                        0 => { get8(get8(b1, d1), d0) } ,
                        _ => { get8(b0, d0) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }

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

  fn nodes_onto(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, tail: Bytes::Stream) -> Bytes::Stream {
      match *nodes {
        Lists::Node::Nil => tail,
        Lists::Node::Cons(nd, rest) => node_onto(nd, nodes_onto(rest, tail)),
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

  -- Reuses `user_md` (identical to `zero_degree`) computed in `SystemDeserializeV7::validate_sys_circuit`,
  -- eliminating duplicate degree computation while keeping `ids_onto` & `lookups_onto` bounds intact.
  fn circuit_onto(c: SystemDeserializeV7::SysCircuitV7, lp: Field, user_md: Field,
        tail: Bytes::Stream) -> Bytes::Stream {
      let SystemDeserializeV7::SysCircuitV7::Mk(nodes, n, zeros, md, ls, k, mw, pw, ph, s2w) = c;
      let nl = Lists::length(ls);
      let nz = Lists::length(zeros);
      let lookup_bytes = BatchVerifierV7::count_onto(nl, lookups_onto(ls, lp, tail));
      let zero_bytes = BatchVerifierV7::count_onto(nz, ids_onto(zeros, n, lookup_bytes));
      let node_bytes = nodes_onto(nodes, zero_bytes);
      let graph = u32_onto(user_md, BatchVerifierV7::count_onto(n, node_bytes));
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

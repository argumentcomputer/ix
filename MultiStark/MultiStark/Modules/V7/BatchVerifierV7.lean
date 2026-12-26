import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Batch STARK Verifier (`BatchVerifierV7`)

Complete in-circuit batch verifier for Protocol `v7` (`F9 00`, `GoldilocksExt5 = Fp[X]/(X^5 - 3)`
+ RFC 7693 `BLAKE2b-512` + Stage-1 pinning `z0`):
- ZERO `Fp^3`, ZERO `BLAKE3`.
- Full OOD constraint evaluation (`from_ext5_basis`, 14-mul `quint_mul` in `Ext5[Y]/(Y^5 - 3)`,
  grouped LogUp with 5 stage-2 columns/group and 20 public inputs, quotient evaluation).
- Mandatory `CDHZ25` inner floor (`cap=0, cpow=0, qpow=28, mla=1, lfp=0`, `lb=3 q>=187` or
  `lb=4 q>=142`), `1 <= num_shards <= 4096`, `V7_ROUND_BUDGET`, `MAX_BATCH_ROWS = 2^39`,
  `fixedActiveOk`, and full ROM/closure admission (`RomAdmissionV7`). -/

namespace MultiStark.V7

set_option maxRecDepth 16384 in
def batchVerifierV7 : Aiur.Modules.Program Nat := aiur⟦
module BatchVerifierV7 {
  type U64 = UInt64::U64;
  type Ext5 = ProofDeserializeV7::Ext5;
  type Digest64 = ProofDeserializeV7::Digest64;
  type MerkleCap64 = ProofDeserializeV7::MerkleCap64;
  type OpenedRound5 = ProofDeserializeV7::OpenedRound5;

  inline fn ext5_is_zero(e: Ext5) -> Field {
      GoldilocksExt5::eg5_is_zero(e)
    }

  inline fn ext5_is_one(e: Ext5) -> Field {
      GoldilocksExt5::eg5_eq(e, [1, 0, 0, 0, 0])
    }

  fn b8_onto(b: U64, tail: Bytes::Stream) -> Bytes::Stream {
      (&(Lists::Node::Cons(b[0], (&(Lists::Node::Cons(b[1], (&(Lists::Node::Cons(b[2],
      (&(Lists::Node::Cons(b[3], (&(Lists::Node::Cons(b[4], (&(Lists::Node::Cons(b[5],
      (&(Lists::Node::Cons(b[6], (&(Lists::Node::Cons(b[7], tail))))))))))))))))))))))))
    }

  inline fn digest64_onto(d: Digest64, tail: Bytes::Stream) -> Bytes::Stream {
      b8_onto(d[0], b8_onto(d[1], b8_onto(d[2], b8_onto(d[3],
        b8_onto(d[4], b8_onto(d[5], b8_onto(d[6], b8_onto(d[7], tail))))))))
    }

  fn cap64_onto(cap: MerkleCap64, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(cap)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(d, rest) => {
          let Lists::Node::Nil = (*(rest));
          digest64_onto((*(d)), tail) } ,
      }
    }

  fn log_degrees_onto(lds: Lists::List<UInt8::U8>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(lds)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(ld, rest) => {
          b8_onto([ld, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                   UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0],
                  log_degrees_onto(rest, tail)) } ,
      }
    }

  fn cons8(d: [Field; 8], tail: Lists::List<Field>) -> Lists::List<Field> {
      (&(Lists::Node::Cons(d[0], (&(Lists::Node::Cons(d[1], (&(Lists::Node::Cons(d[2],
      (&(Lists::Node::Cons(d[3], (&(Lists::Node::Cons(d[4], (&(Lists::Node::Cons(d[5],
      (&(Lists::Node::Cons(d[6], (&(Lists::Node::Cons(d[7], tail))))))))))))))))))))))))
    }

  fn take_bits(bits: Lists::List<Field>, n: Field) -> Lists::List<Field> {
      match n {
        0 => {  (&(Lists::Node::Nil)) } ,
        _ => {
          let &Lists::Node::Cons(b, rest) = bits;
          (&(Lists::Node::Cons(b, take_bits(rest, n - 1)))) } ,
      }
    }

  fn accs5_onto(accs: Lists::List<Ext5>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(accs)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(e, rest) => {
          b8_onto(Goldilocks::gl_to_bytes(e[0]),
            b8_onto(Goldilocks::gl_to_bytes(e[1]),
              b8_onto(Goldilocks::gl_to_bytes(e[2]),
                b8_onto(Goldilocks::gl_to_bytes(e[3]),
                  b8_onto(Goldilocks::gl_to_bytes(e[4]), accs5_onto(rest, tail)))))) } ,
      }
    }

  fn limbs_onto(ls: Lists::List<U64>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(ls)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(l, rest) => {  b8_onto(l, limbs_onto(rest, tail)) } ,
      }
    }

  inline fn opt_commit_cap(commit: SystemDeserializeV7::OptCommitV7) -> MerkleCap64 {
      match commit {
        SystemDeserializeV7::OptCommitV7::NoCommit => {  (&(Lists::Node::Nil)) } ,
        SystemDeserializeV7::OptCommitV7::SomeCommit(c) => {  c } ,
      }
    }

  fn active_onto(active: Lists::List<Field>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(active)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(b, rest) => {
          b8_onto([UInt8::from_field(b), UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                   UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0],
                  active_onto(rest, tail)) } ,
      }
    }

  fn ext5_exp_pow2(e: Ext5, k: Field) -> Ext5 {
      match k {
        0 => {  e } ,
        _ => {  ext5_exp_pow2(GoldilocksExt5::eg5_mul(e, e), k - 1) } ,
      }
    }

  fn two_adic_gen(bits: Field) -> Goldilocks::Goldilocks {
      match bits {
        0  => {  1 } ,
        32 => {  1753635133440165772 } ,
        _  => {
          let g = two_adic_gen(bits + 1);
          Goldilocks::gl_mul(g, g) } ,
      }
    }

  fn pow2(l: Field) -> Field {
      match l {
        0 => {  1 } ,
        _ => {  2 * pow2(l - 1) } ,
      }
    }

  inline fn trace_selectors(zeta: Ext5, l: Field) -> (Ext5, Ext5, Ext5, Ext5, Goldilocks::Goldilocks, Ext5) {
      let zeta_pow_n = ext5_exp_pow2(zeta, l);
      let zh = GoldilocksExt5::eg5_sub(zeta_pow_n, [1, 0, 0, 0, 0]);
      let g = two_adic_gen(l);
      let ginv = Goldilocks::gl_inv_nonzero(g);
      let is_first = PcsV7::eg5_div_nonzero(zh, GoldilocksExt5::eg5_sub(zeta, [1, 0, 0, 0, 0]));
      let is_last = PcsV7::eg5_div_nonzero(zh, GoldilocksExt5::eg5_sub(zeta, [ginv, 0, 0, 0, 0]));
      let is_trans = GoldilocksExt5::eg5_sub(zeta, [ginv, 0, 0, 0, 0]);
      let inv_van = PcsV7::eg5_inv_nonzero(zh);
      (is_first, is_last, is_trans, inv_van, g, zeta_pow_n)
    }

  fn ood_fold(acc: Ext5, alpha: Ext5, x: Ext5) -> Ext5 {
      GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_mul(acc, alpha), x)
    }

  -- Reassemble `c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4` in `Fp[X] / (X^5 - 3)` (`X^5 = 3`).
  fn from_ext5_basis(c0: Ext5, c1: Ext5, c2: Ext5, c3: Ext5, c4: Ext5) -> Ext5 {
      [c0[0] + 3 * (c1[4] + c2[3] + c3[2] + c4[1]),
       c0[1] + c1[0] + 3 * (c2[4] + c3[3] + c4[2]),
       c0[2] + c1[1] + c2[0] + 3 * (c3[4] + c4[3]),
       c0[3] + c1[2] + c2[1] + c3[0] + 3 * c4[4],
       c0[4] + c1[3] + c2[2] + c3[1] + c4[0]]
    }

  fn reconstruct_ext5_row(raw: Lists::List<Ext5>) -> Lists::List<Ext5> {
      match (*(raw)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(c0, t1) => {
          let Lists::Node::Cons(c1, t2) = (*(t1));
          let Lists::Node::Cons(c2, t3) = (*(t2));
          let Lists::Node::Cons(c3, t4) = (*(t3));
          let Lists::Node::Cons(c4, t5) = (*(t4));
          (&(Lists::Node::Cons(from_ext5_basis(c0, c1, c2, c3, c4), reconstruct_ext5_row(t5)))) } ,
      }
    }

  fn eval_at(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, i: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>, publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      let nd = Lists::lookup(nodes, i);
      match nd {
        SystemDeserializeV7::SysNodeV7::Const(c) => {  [c, 0, 0, 0, 0] } ,
        SystemDeserializeV7::SysNodeV7::Var(src, off, idx) => {
          let sel = src + src + off;
          match sel {
            0 => {  Lists::lookup(prep, idx) } ,
            1 => {  Lists::lookup(prep_next, idx) } ,
            2 => {  Lists::lookup(main, idx) } ,
            3 => {  Lists::lookup(main_next, idx) } ,
            4 => {  Lists::lookup(s2, idx) } ,
            _ => {  Lists::lookup(s2next, idx) } ,
          } } ,
        SystemDeserializeV7::SysNodeV7::Public(idx) => {  Lists::lookup(publics, idx) } ,
        SystemDeserializeV7::SysNodeV7::IsFirstRow => {  isf } ,
        SystemDeserializeV7::SysNodeV7::IsLastRow => {  isl } ,
        SystemDeserializeV7::SysNodeV7::IsTransition => {  ist } ,
        SystemDeserializeV7::SysNodeV7::Add(a, b) => {
          GoldilocksExt5::eg5_add(
            eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
          GoldilocksExt5::eg5_sub(
            eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
          GoldilocksExt5::eg5_mul(
            eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Neg(a) => {
          GoldilocksExt5::eg5_neg(
            eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
      }
    }

  fn fold_roots(acc: Ext5, alpha: Ext5, zeros: Lists::List<Field>,
        nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>, publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      match (*(zeros)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(z, rest) => {
          let v = eval_at(nodes, z, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          fold_roots(ood_fold(acc, alpha, v), alpha, rest, nodes,
                     main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  -- Coordinate-wise product in `Ext5[Y] / (Y^5 - 3)` via 14-mul split-Karatsuba over `Ext5`.
  fn quint_mul(a0: Ext5, a1: Ext5, a2: Ext5, a3: Ext5, a4: Ext5,
               b0: Ext5, b1: Ext5, b2: Ext5, b3: Ext5, b4: Ext5) -> (Ext5, Ext5, Ext5, Ext5, Ext5) {
      let p0 = GoldilocksExt5::eg5_mul(a0, b0);
      let p1 = GoldilocksExt5::eg5_mul(a1, b1);
      let p01 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(a0, a1), GoldilocksExt5::eg5_add(b0, b1)), p0), p1);
      let q0 = GoldilocksExt5::eg5_mul(a2, b2);
      let q1 = GoldilocksExt5::eg5_mul(a3, b3);
      let q2 = GoldilocksExt5::eg5_mul(a4, b4);
      let q01 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(a2, a3), GoldilocksExt5::eg5_add(b2, b3)), q0), q1);
      let q02 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(a2, a4), GoldilocksExt5::eg5_add(b2, b4)), q0), q2);
      let q12 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(a3, a4), GoldilocksExt5::eg5_add(b3, b4)), q1), q2);
      let s0 = GoldilocksExt5::eg5_add(a0, a2);
      let s1 = GoldilocksExt5::eg5_add(a1, a3);
      let s2 = a4;
      let t0 = GoldilocksExt5::eg5_add(b0, b2);
      let t1 = GoldilocksExt5::eg5_add(b1, b3);
      let t2 = b4;
      let r0 = GoldilocksExt5::eg5_mul(s0, t0);
      let r1 = GoldilocksExt5::eg5_mul(s1, t1);
      let r01 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(s0, s1), GoldilocksExt5::eg5_add(t0, t1)), r0), r1);
      let r02 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(s0, s2), GoldilocksExt5::eg5_add(t0, t2)), r0), q2);
      let r12 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_add(s1, s2), GoldilocksExt5::eg5_add(t1, t2)), r1), q2);
      let m0 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(r0, p0), q0);
      let m1 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(r01, p01), q01);
      let m2 = GoldilocksExt5::eg5_sub(GoldilocksExt5::eg5_sub(
        GoldilocksExt5::eg5_add(r02, r1), p1), GoldilocksExt5::eg5_add(q02, q1));
      let m3 = GoldilocksExt5::eg5_sub(r12, q12);
      let c0 = p0;
      let c1 = p01;
      let c2 = GoldilocksExt5::eg5_add(p1, m0);
      let c3 = m1;
      let c4 = GoldilocksExt5::eg5_add(m2, q0);
      let c5 = GoldilocksExt5::eg5_add(m3, q01);
      let c6 = GoldilocksExt5::eg5_add(q02, q1);
      let c7 = q12;
      let c8 = q2;
      (GoldilocksExt5::eg5_add(c0, GoldilocksExt5::eg5_scale(3, c5)),
       GoldilocksExt5::eg5_add(c1, GoldilocksExt5::eg5_scale(3, c6)),
       GoldilocksExt5::eg5_add(c2, GoldilocksExt5::eg5_scale(3, c7)),
       GoldilocksExt5::eg5_add(c3, GoldilocksExt5::eg5_scale(3, c8)),
       c4)
    }

  fn logup_fingerprint_v7(args: Lists::List<Field>,
        g0: Ext5, g1: Ext5, g2: Ext5, g3: Ext5, g4: Ext5,
        nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>, publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> (Ext5, Ext5, Ext5, Ext5, Ext5) {
      match (*(args)) {
        Lists::Node::Nil => {
          ([0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]) } ,
        Lists::Node::Cons(a, rest) => {
          let (f0, f1, f2, f3, f4) = logup_fingerprint_v7(rest, g0, g1, g2, g3, g4, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let (m0, m1, m2, m3, m4) = quint_mul(f0, f1, f2, f3, f4, g0, g1, g2, g3, g4);
          let av = eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next,
                           publics, isf, isl, ist);
          (GoldilocksExt5::eg5_add(m0, av), m1, m2, m3, m4) } ,
      }
    }

  fn logup_steps_fold_v7(acc: Ext5, alpha: Ext5, lks: Lists::List<SystemDeserializeV7::SysLookupV7>,
        j: Field, lcount: Field, g: Field, rem: Field, k: Field,
        p0: Ext5, p1: Ext5, p2: Ext5, p3: Ext5, p4: Ext5,
        r0: Ext5, r1: Ext5, r2: Ext5, r3: Ext5, r4: Ext5,
        inj0: Ext5, inj1: Ext5, inj2: Ext5, inj3: Ext5, inj4: Ext5,
        b0: Ext5, b1: Ext5, b2: Ext5, b3: Ext5, b4: Ext5,
        g0: Ext5, g1: Ext5, g2: Ext5, g3: Ext5, g4: Ext5,
        nodes: Lists::List<SystemDeserializeV7::SysNodeV7>,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>, publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      match (*(lks)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(mid, args) = lk;
          let (f0, f1, f2, f3, f4) = logup_fingerprint_v7(args, g0, g1, g2, g3, g4, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let m0 = GoldilocksExt5::eg5_add(f0, b0);
          let m1 = GoldilocksExt5::eg5_add(f1, b1);
          let m2 = GoldilocksExt5::eg5_add(f2, b2);
          let m3 = GoldilocksExt5::eg5_add(f3, b3);
          let m4 = GoldilocksExt5::eg5_add(f4, b4);
          let mv = eval_at(nodes, mid, main, main_next, prep, prep_next, s2, s2next,
                           publics, isf, isl, ist);
          let (rm0, rm1, rm2, rm3, rm4) = quint_mul(r0, r1, r2, r3, r4, m0, m1, m2, m3, m4);
          let nr0 = GoldilocksExt5::eg5_add(rm0, GoldilocksExt5::eg5_mul(mv, p0));
          let nr1 = GoldilocksExt5::eg5_add(rm1, GoldilocksExt5::eg5_mul(mv, p1));
          let nr2 = GoldilocksExt5::eg5_add(rm2, GoldilocksExt5::eg5_mul(mv, p2));
          let nr3 = GoldilocksExt5::eg5_add(rm3, GoldilocksExt5::eg5_mul(mv, p3));
          let nr4 = GoldilocksExt5::eg5_add(rm4, GoldilocksExt5::eg5_mul(mv, p4));
          let (np0, np1, np2, np3, np4) = quint_mul(p0, p1, p2, p3, p4, m0, m1, m2, m3, m4);
          match (j + 1 - lcount) {
            0 => {
              let g5 = 5 * g;
              let s0 = Lists::lookup(s2, g5);
              let s1 = Lists::lookup(s2, g5 + 1);
              let s2v = Lists::lookup(s2, g5 + 2);
              let s3 = Lists::lookup(s2, g5 + 3);
              let s4 = Lists::lookup(s2, g5 + 4);
              let t0 = GoldilocksExt5::eg5_add(Lists::lookup(s2next, 0), inj0);
              let t1 = GoldilocksExt5::eg5_add(Lists::lookup(s2next, 1), inj1);
              let t2 = GoldilocksExt5::eg5_add(Lists::lookup(s2next, 2), inj2);
              let t3 = GoldilocksExt5::eg5_add(Lists::lookup(s2next, 3), inj3);
              let t4 = GoldilocksExt5::eg5_add(Lists::lookup(s2next, 4), inj4);
              let (c0, c1, c2, c3, c4) = quint_mul(np0, np1, np2, np3, np4,
                GoldilocksExt5::eg5_sub(t0, s0), GoldilocksExt5::eg5_sub(t1, s1),
                GoldilocksExt5::eg5_sub(t2, s2v), GoldilocksExt5::eg5_sub(t3, s3),
                GoldilocksExt5::eg5_sub(t4, s4));
              let acc = ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c0, nr0));
              let acc = ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c1, nr1));
              let acc = ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c2, nr2));
              let acc = ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c3, nr3));
              ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c4, nr4)) } ,
            _ => {  match rem - 1 {
              0 => {
                let g5 = 5 * g;
                let s0 = Lists::lookup(s2, g5);
                let s1 = Lists::lookup(s2, g5 + 1);
                let s2v = Lists::lookup(s2, g5 + 2);
                let s3 = Lists::lookup(s2, g5 + 3);
                let s4 = Lists::lookup(s2, g5 + 4);
                let t0 = Lists::lookup(s2, g5 + 5);
                let t1 = Lists::lookup(s2, g5 + 6);
                let t2 = Lists::lookup(s2, g5 + 7);
                let t3 = Lists::lookup(s2, g5 + 8);
                let t4 = Lists::lookup(s2, g5 + 9);
                let (c0, c1, c2, c3, c4) = quint_mul(np0, np1, np2, np3, np4,
                  GoldilocksExt5::eg5_sub(t0, s0), GoldilocksExt5::eg5_sub(t1, s1),
                  GoldilocksExt5::eg5_sub(t2, s2v), GoldilocksExt5::eg5_sub(t3, s3),
                  GoldilocksExt5::eg5_sub(t4, s4));
                let acc1 = ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c0, nr0));
                let acc1 = ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c1, nr1));
                let acc1 = ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c2, nr2));
                let acc1 = ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c3, nr3));
                let acc1 = ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c4, nr4));
                let z5: Ext5 = [0, 0, 0, 0, 0];
                logup_steps_fold_v7(acc1, alpha, rest, j + 1, lcount,
                  g + 1, k, k, [1, 0, 0, 0, 0], z5, z5, z5, z5, z5, z5, z5, z5, z5,
                  inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, nodes,
                  main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
              _ => {
                logup_steps_fold_v7(acc, alpha, rest, j + 1, lcount,
                  g, rem - 1, k, np0, np1, np2, np3, np4, nr0, nr1, nr2, nr3, nr4,
                  inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, nodes,
                  main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
            } } ,
          } } ,
      }
    }

  inline fn ood_composition_v7(nodes: Lists::List<SystemDeserializeV7::SysNodeV7>, zeros: Lists::List<Field>,
        lks: Lists::List<SystemDeserializeV7::SysLookupV7>, k: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>, publics: Lists::List<Ext5>,
        lch: Ext5, fch: Ext5, accp: Ext5, naccp: Ext5,
        isf: Ext5, isl: Ext5, ist: Ext5, alpha: Ext5, inorm: Field) -> Ext5 {
      let base = fold_roots([0, 0, 0, 0, 0], alpha, zeros, nodes,
                 main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
      let b0: Ext5 = [lch[0], 0, 0, 0, 0]; let b1: Ext5 = [lch[1], 0, 0, 0, 0];
      let b2: Ext5 = [lch[2], 0, 0, 0, 0]; let b3: Ext5 = [lch[3], 0, 0, 0, 0];
      let b4: Ext5 = [lch[4], 0, 0, 0, 0];
      let g0: Ext5 = [fch[0], 0, 0, 0, 0]; let g1: Ext5 = [fch[1], 0, 0, 0, 0];
      let g2: Ext5 = [fch[2], 0, 0, 0, 0]; let g3: Ext5 = [fch[3], 0, 0, 0, 0];
      let g4: Ext5 = [fch[4], 0, 0, 0, 0];
      let inj0 = GoldilocksExt5::eg5_scale(Goldilocks::gl_mul(Goldilocks::gl_sub(naccp[0], accp[0]), inorm), isl);
      let inj1 = GoldilocksExt5::eg5_scale(Goldilocks::gl_mul(Goldilocks::gl_sub(naccp[1], accp[1]), inorm), isl);
      let inj2 = GoldilocksExt5::eg5_scale(Goldilocks::gl_mul(Goldilocks::gl_sub(naccp[2], accp[2]), inorm), isl);
      let inj3 = GoldilocksExt5::eg5_scale(Goldilocks::gl_mul(Goldilocks::gl_sub(naccp[3], accp[3]), inorm), isl);
      let inj4 = GoldilocksExt5::eg5_scale(Goldilocks::gl_mul(Goldilocks::gl_sub(naccp[4], accp[4]), inorm), isl);
      match (*(lks)) {
        Lists::Node::Nil => {
          let acc = ood_fold(base, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 0), Lists::lookup(s2, 0)), inj0));
          let acc = ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 1), Lists::lookup(s2, 1)), inj1));
          let acc = ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 2), Lists::lookup(s2, 2)), inj2));
          let acc = ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 3), Lists::lookup(s2, 3)), inj3));
          ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 4), Lists::lookup(s2, 4)), inj4)) } ,
        Lists::Node::Cons(_h, _t) => {
          let z5: Ext5 = [0, 0, 0, 0, 0];
          logup_steps_fold_v7(base, alpha, lks, 0, Lists::length(lks),
            0, k, k, [1, 0, 0, 0, 0], z5, z5, z5, z5, z5, z5, z5, z5, z5,
            inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  inline fn build_publics_v7(lch: Ext5, fch: Ext5, accp: Ext5, naccp: Ext5) -> Lists::List<Ext5> {
      (&(Lists::Node::Cons([lch[0], 0, 0, 0, 0], (&(Lists::Node::Cons([lch[1], 0, 0, 0, 0],
      (&(Lists::Node::Cons([lch[2], 0, 0, 0, 0], (&(Lists::Node::Cons([lch[3], 0, 0, 0, 0],
      (&(Lists::Node::Cons([lch[4], 0, 0, 0, 0], (&(Lists::Node::Cons([fch[0], 0, 0, 0, 0],
      (&(Lists::Node::Cons([fch[1], 0, 0, 0, 0], (&(Lists::Node::Cons([fch[2], 0, 0, 0, 0],
      (&(Lists::Node::Cons([fch[3], 0, 0, 0, 0], (&(Lists::Node::Cons([fch[4], 0, 0, 0, 0],
      (&(Lists::Node::Cons([accp[0], 0, 0, 0, 0], (&(Lists::Node::Cons([accp[1], 0, 0, 0, 0],
      (&(Lists::Node::Cons([accp[2], 0, 0, 0, 0], (&(Lists::Node::Cons([accp[3], 0, 0, 0, 0],
      (&(Lists::Node::Cons([accp[4], 0, 0, 0, 0], (&(Lists::Node::Cons([naccp[0], 0, 0, 0, 0],
      (&(Lists::Node::Cons([naccp[1], 0, 0, 0, 0], (&(Lists::Node::Cons([naccp[2], 0, 0, 0, 0],
      (&(Lists::Node::Cons([naccp[3], 0, 0, 0, 0], (&(Lists::Node::Cons([naccp[4], 0, 0, 0, 0],
      (&(Lists::Node::Nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    }

  fn quotient_eval_v7(slices: Lists::List<Ext5>, zeta_pow_n: Ext5, pow: Ext5) -> Ext5 {
      match (*(slices)) {
        Lists::Node::Nil => {  [0, 0, 0, 0, 0] } ,
        Lists::Node::Cons(c, rest) => {
          GoldilocksExt5::eg5_add(
            GoldilocksExt5::eg5_mul(pow, c),
            quotient_eval_v7(rest, zeta_pow_n, GoldilocksExt5::eg5_mul(pow, zeta_pow_n))) } ,
      }
    }

  fn quotient_degree_of(md: Field) -> Field {
      match md {
        0 => {  1 } , 1 => {  1 } , 2 => {  1 } ,
        3 => {  2 } ,
        4 => {  4 } , 5 => {  4 } ,
        6 => {  8 } , 7 => {  8 } , 8 => {  8 } , 9 => {  8 } ,
        10 => {  16 } , 11 => {  16 } , 12 => {  16 } , 13 => {  16 } , 14 => {  16 } , 15 => {  16 } , 16 => {  16 } , 17 => {  16 } ,
        _ => {  32 } ,
      }
    }

  inline fn ood_prep_rows(prep_opt: ProofDeserializeV7::PreprocessedOptV7, oi: SystemDeserializeV7::OptIdxV7)
        -> (Lists::List<Ext5>, Lists::List<Ext5>, ProofDeserializeV7::PreprocessedOptV7) {
      match oi {
        SystemDeserializeV7::OptIdxV7::NoIdx => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), prep_opt) } ,
        SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => {
          match prep_opt {
            ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {
              ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), prep_opt) } ,
            ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(round) => {
              let &Lists::Node::Cons(pr, round_rest) = round;
              let &Lists::Node::Cons(p0, pr1) = pr;
              let &Lists::Node::Cons(p1, pr2) = pr1;
              let Lists::Node::Nil = (*(pr2));
              (p0, p1, ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(round_rest)) } ,
          } } ,
      }
    }

  fn ood_loop_v7(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        log_degrees: Lists::List<UInt8::U8>, accs: Lists::List<Ext5>,
        stage1: OpenedRound5, stage2: OpenedRound5, prep_opt: ProofDeserializeV7::PreprocessedOptV7,
        q_opened: OpenedRound5, accp: Ext5,
        lch: Ext5, fch: Ext5, alpha: Ext5, zeta: Ext5, max_log_deg: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(log_degrees));
          let Lists::Node::Nil = (*(accs));
          let Lists::Node::Nil = (*(stage1));
          let Lists::Node::Nil = (*(stage2));
          let Lists::Node::Nil = (*(q_opened));
          let _prep_done = match prep_opt {
            ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => {  1 } ,
            ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(rem) => {
              let Lists::Node::Nil = (*(rem));
              1 } ,
          };
          1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(nodes, _nc, zeros, md, lks, k, mw, pw, ph, s2w) = circ;
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          let &Lists::Node::Cons(ld8, ld_rest) = log_degrees;
          let l = UInt8::to_field(ld8);
          assert_eq!(UInt32::less_than_fields(l, max_log_deg + 1), 1,
            "v7: trace log_degree exceeds proved QROM-Q1 cap");
          let qd = quotient_degree_of(md);
          let &Lists::Node::Cons(naccp, acc_rest) = accs;
          let &Lists::Node::Cons(s1, s1_rest) = stage1;
          let &Lists::Node::Cons(main, s1_1) = s1;
          let &Lists::Node::Cons(main_next, s1_2) = s1_1;
          let Lists::Node::Nil = (*(s1_2));
          let &Lists::Node::Cons(s2, s2_rest) = stage2;
          let &Lists::Node::Cons(s2row, s2_1) = s2;
          let &Lists::Node::Cons(s2next, s2_2) = s2_1;
          let Lists::Node::Nil = (*(s2_2));
          let (prep, prep_next, prep_opt2) = ood_prep_rows(prep_opt, pi);

          assert_eq!(Fields::is_zero(Lists::length(main) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(main_next) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2row) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2next) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep) - pw), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep_next) - pw), 1);
          let (isf, isl, ist, invv, g, zeta_pow_n) = trace_selectors(zeta, l);
          let publics = build_publics_v7(lch, fch, accp, naccp);
          let height = pow2(l);
          assert_eq!((1 - Fields::is_zero(ph)) * (height - ph), 0);
          let inorm = Goldilocks::gl_inv_nonzero(Goldilocks::gl_mul(height, g));
          let comp = ood_composition_v7(nodes, zeros, lks, k,
                                        main, main_next, prep, prep_next, s2row, s2next,
                                        publics, lch, fch, accp, naccp,
                                        isf, isl, ist, alpha, inorm);

          let &Lists::Node::Cons(qmat, q_rest) = q_opened;
          let &Lists::Node::Cons(qrow, qmat_rest) = qmat;
          let Lists::Node::Nil = (*(qmat_rest));
          let slices = reconstruct_ext5_row(qrow);
          assert_eq!(Fields::is_zero(Lists::length(slices) - qd), 1);
          let quot = quotient_eval_v7(slices, zeta_pow_n, [1, 0, 0, 0, 0]);
          assert_eq!(GoldilocksExt5::eg5_eq(GoldilocksExt5::eg5_mul(comp, invv), quot), 1);
          ood_loop_v7(rest, pi_rest, ld_rest, acc_rest, s1_rest, s2_rest, prep_opt2,
                      q_rest, naccp, lch, fch, alpha, zeta, max_log_deg) } ,
      }
    }

  fn fingerprint_vals_v7(fch: Ext5, vals: Lists::List<U64>) -> Ext5 {
      match (*(vals)) {
        Lists::Node::Nil => {  [0, 0, 0, 0, 0] } ,
        Lists::Node::Cons(v, rest) => {
          assert_eq!(Goldilocks::gl_lt_p(v), 1);
          GoldilocksExt5::eg5_add(
            [Goldilocks::gl_val(v), 0, 0, 0, 0],
            GoldilocksExt5::eg5_mul(fch, fingerprint_vals_v7(fch, rest))) } ,
      }
    }

  fn claims_acc_v7(acc: Ext5, claims: Lists::List<Lists::List<U64>>, lch: Ext5, fch: Ext5) -> Ext5 {
      match (*(claims)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(c, rest) => {
          let msg = GoldilocksExt5::eg5_add(lch, fingerprint_vals_v7(fch, c));
          claims_acc_v7(GoldilocksExt5::eg5_add(acc, PcsV7::eg5_inv_nonzero(msg)), rest, lch, fch) } ,
      }
    }

  fn assert_bits(l: Lists::List<Field>) -> Field {
      match (*(l)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(b, rest) => {
          assert_eq!(b * (b - 1), 0);
          assert_bits(rest) } ,
      }
    }

  -- Enforces `fixedActiveOk`: inactive circuit MUST have `ph == 0`.
  fn select_active_circuits(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>, active: Lists::List<Field>)
        -> Lists::List<SystemDeserializeV7::SysCircuitV7> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(c, crest) => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {
              let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, _lks, _k, _mw, _pw, ph, _s2w) = c;
              assert_eq!(ph, 0, "v7: inactive circuit has a fixed/preprocessed table");
              select_active_circuits(crest, arest) } ,
            _ => {  (&(Lists::Node::Cons(c, select_active_circuits(crest, arest)))) } ,
          } } ,
      }
    }

  fn select_active_prep(prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>, active: Lists::List<Field>)
        -> Lists::List<SystemDeserializeV7::OptIdxV7> {
      match (*(prep_indices)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(p, prest) => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {
              let SystemDeserializeV7::OptIdxV7::NoIdx = p;
              select_active_prep(prest, arest) } ,
            _ => {  (&(Lists::Node::Cons(p, select_active_prep(prest, arest)))) } ,
          } } ,
      }
    }

  fn count_onto(n: Field, tail: Bytes::Stream) -> Bytes::Stream {
      b8_onto(Goldilocks::gl_to_bytes(n), tail)
    }

  fn claims_onto(claims: Lists::List<Lists::List<U64>>, tail: Bytes::Stream) -> Bytes::Stream {
      count_onto(Lists::length(claims), claims_onto_each(claims, tail))
    }

  fn claims_onto_each(claims: Lists::List<Lists::List<U64>>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(claims)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(c, rest) => {
          count_onto(Lists::length(c), limbs_onto(c, claims_onto_each(rest, tail))) } ,
      }
    }

  fn header_onto(h: ProofDeserializeV7::ShardHeaderV7, tail: Bytes::Stream) -> Bytes::Stream {
      let ProofDeserializeV7::ShardHeaderV7::Mk(active, cap, lds, claims) = h;
      let &Lists::Node::Cons(d, cap_rest) = cap;
      let Lists::Node::Nil = (*(cap_rest));
      active_onto(active,
        digest64_onto((*(d)),
          count_onto(Lists::length(lds),
            log_degrees_onto(lds, claims_onto(claims, tail)))))
    }

  fn headers_onto(hs: Lists::List<ProofDeserializeV7::ShardHeaderV7>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(hs)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(h, rest) => {  header_onto(h, headers_onto(rest, tail)) } ,
      }
    }

  fn messages_onto(ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, tail: Bytes::Stream) -> Bytes::Stream {
      count_onto(Lists::length(ms), messages_onto_each(ms, tail))
    }

  fn messages_onto_each(ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(ms)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(m, rest) => {
          let ProofDeserializeV7::BatchMessageV7::Mk(args, mult) = m;
          count_onto(Lists::length(args),
            limbs_onto(args, b8_onto(mult, messages_onto_each(rest, tail)))) } ,
      }
    }

  fn assert_same_bits(a: Lists::List<Field>, b: Lists::List<Field>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, ra) => {
          let Lists::Node::Cons(y, rb) = (*(b));
          assert_eq!(x, y);
          assert_same_bits(ra, rb) } ,
      }
    }

  fn assert_same_u8s(a: Lists::List<UInt8::U8>, b: Lists::List<UInt8::U8>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, ra) => {
          let Lists::Node::Cons(y, rb) = (*(b));
          assert_eq!(UInt8::to_field(x), UInt8::to_field(y));
          assert_same_u8s(ra, rb) } ,
      }
    }

  fn assert_same_limbs(a: Lists::List<U64>, b: Lists::List<U64>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, ra) => {
          let Lists::Node::Cons(y, rb) = (*(b));
          assert_eq!(UInt64::eq(x, y), 1);
          assert_same_limbs(ra, rb) } ,
      }
    }

  fn assert_same_claims(a: Lists::List<Lists::List<U64>>, b: Lists::List<Lists::List<U64>>) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(x, ra) => {
          let Lists::Node::Cons(y, rb) = (*(b));
          assert_eq!(assert_same_limbs(x, y), 1);
          assert_same_claims(ra, rb) } ,
      }
    }

  fn assert_same_cap64(a: MerkleCap64, b: MerkleCap64) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(d, ra) => {
          let Lists::Node::Cons(e, rb) = (*(b));
          assert_eq!(V7Primitives::digest64_eq(*(d), *(e)), 1);
          assert_same_cap64(ra, rb) } ,
      }
    }

  fn last_acc(accs: Lists::List<Ext5>) -> Ext5 {
      let Lists::Node::Cons(e, rest) = (*(accs));
      match (*(rest)) {
        Lists::Node::Nil => {  e } ,
        _ => {  last_acc(rest) } ,
      }
    }

  fn messages_acc_v7(acc: Ext5, ms: Lists::List<ProofDeserializeV7::BatchMessageV7>, lch: Ext5, fch: Ext5) -> Ext5 {
      match (*(ms)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(m, rest) => {
          let ProofDeserializeV7::BatchMessageV7::Mk(args, mult) = m;
          let msg = GoldilocksExt5::eg5_add(lch, fingerprint_vals_v7(fch, args));
          let term = GoldilocksExt5::eg5_scale(Goldilocks::gl_val(mult), PcsV7::eg5_inv_nonzero(msg));
          messages_acc_v7(GoldilocksExt5::eg5_add(acc, term), rest, lch, fch) } ,
      }
    }

  fn log_degree_ok(ld: UInt8::U8) -> Field {
      UInt8::less_than(ld, UInt8::BYTE_33)
    }

  fn assert_log_degrees_ok(lds: Lists::List<UInt8::U8>) -> Field {
      match (*(lds)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(ld, rest) => {
          assert_eq!(log_degree_ok(ld), 1);
          assert_log_degrees_ok(rest) } ,
      }
    }

  fn count_ones(bits: Lists::List<Field>) -> Field {
      match (*(bits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(b, rest) => {  b + count_ones(rest) } ,
      }
    }

  -- Enforce `1 <= num_shards <= 4096` (`CDHZ25` `Fp^5` harmonized shard cap).
  fn assert_shard_count_ok_v7(k: Field) -> Field {
      PcsFriExt5::assert_max_shards_v7(k)
    }

  -- `x <= V7_ROUND_BUDGET = 432_345_563_724_251_136 = 0x05ffffffe2000000`.
  fn v7_budget_le(x: U64) -> Field {
      let budget = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_226,
                    UInt8::BYTE_255, UInt8::BYTE_255, UInt8::BYTE_255, UInt8::BYTE_5];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  -- `x <= floor(V7_ROUND_BUDGET / 91) = 4_751_050_150_815_946 = 0x0010e10e108ca8ca`.
  fn v7_rows_budget_le(x: U64) -> Field {
      let budget = [UInt8::BYTE_202, UInt8::BYTE_168, UInt8::BYTE_140, UInt8::BYTE_16,
                    UInt8::BYTE_14, UInt8::BYTE_225, UInt8::BYTE_16, UInt8::BYTE_0];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  fn checked_mul(a: U64, b: U64) -> (U64, Field) {
      let (lo, hi) = UInt64::mul(a, b);
      (lo, UInt64::is_zero(hi))
    }

  fn checked_add(a: U64, b: U64) -> (U64, Field) {
      let (s, carry) = UInt64::add(a, b);
      (s, 1 - UInt8::to_field(carry))
    }

  fn field_max(a: Field, b: Field) -> Field {
      a + UInt32::less_than_fields(a, b) * (b - a)
    }

  fn le_step(xi: UInt8::U8, yi: UInt8::U8, rest: Field) -> Field {
      UInt8::less_than(xi, yi) + Fields::is_zero(UInt8::to_field(xi) - UInt8::to_field(yi)) * rest
    }

  fn bytes8_le(x: U64, y: U64) -> Field {
      le_step(x[7], y[7], le_step(x[6], y[6], le_step(x[5], y[5],
        le_step(x[4], y[4], le_step(x[3], y[3], le_step(x[2], y[2],
          le_step(x[1], y[1], le_step(x[0], y[0], 1))))))))
    }

  fn lookup_args_max(lks: Lists::List<SystemDeserializeV7::SysLookupV7>, acc: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserializeV7::SysLookupV7::Mk(_m, args) = lk;
          lookup_args_max(rest, field_max(acc, Lists::length(args))) } ,
      }
    }

  fn message_len_max(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>, acc: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          message_len_max(rest, lookup_args_max(lks, acc)) } ,
      }
    }

  fn shard_budget_rows(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>, active: Lists::List<Field>,
        lds: Lists::List<UInt8::U8>, rows: U64, lrows: U64) -> (U64, U64, Field) {
      match (*(circuits)) {
        Lists::Node::Nil => {  (rows, lrows, 1) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {  shard_budget_rows(rest, arest, lds, rows, lrows) } ,
            _ => {
              let &Lists::Node::Cons(ld, lrest) = lds;
              let h = pow2(UInt8::to_field(ld));
              let (r, ok_r) = checked_add(rows, UInt64::from_field(h));
              let (l, ok_l) = checked_add(lrows, UInt64::from_field(h * Lists::length(lks)));
              let (r2, l2, ok) = shard_budget_rows(rest, arest, lrest, r, l);
              (r2, l2, ok_r * ok_l * ok) } ,
          } } ,
      }
    }

  fn batch_budget_rows(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>, rows: U64, lrows: U64) -> (U64, U64, Field) {
      match (*(headers)) {
        Lists::Node::Nil => {  (rows, lrows, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserializeV7::ShardHeaderV7::Mk(active, _cap, lds, _claims) = h;
          let (r, l, ok) = shard_budget_rows(circuits, active, lds, rows, lrows);
          let (r2, l2, ok2) = batch_budget_rows(circuits, rest, r, l);
          (r2, l2, ok * ok2) } ,
      }
    }

  fn claims_stats(claims: Lists::List<Lists::List<U64>>, count: U64, max_len: Field) -> (U64, Field, Field) {
      match (*(claims)) {
        Lists::Node::Nil => {  (count, max_len, 1) } ,
        Lists::Node::Cons(c, rest) => {
          let (c1, ok1) = checked_add(count, UInt64::ONE);
          let ml1 = field_max(max_len, Lists::length(c));
          let (c2, ml2, ok2) = claims_stats(rest, c1, ml1);
          (c2, ml2, ok1 * ok2) } ,
      }
    }

  fn headers_claims_stats(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>, count: U64, max_len: Field)
        -> (U64, Field, Field) {
      match (*(headers)) {
        Lists::Node::Nil => {  (count, max_len, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserializeV7::ShardHeaderV7::Mk(_active, _cap, _lds, claims) = h;
          let (c1, ml1, ok1) = claims_stats(claims, count, max_len);
          let (c2, ml2, ok2) = headers_claims_stats(rest, c1, ml1);
          (c2, ml2, ok1 * ok2) } ,
      }
    }

  fn assert_row_budget_v7(sys: SystemDeserializeV7::SysV7,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      let SystemDeserializeV7::SysV7::Mk(_params, _seed, _shape, circuits, _commit, _prep_indices) = sys;
      let (total_claims, max_claim_len, ok_c) = headers_claims_stats(headers, UInt64::ZERO, 3);
      let len = message_len_max(circuits, 3);
      let eff_len = field_max(len, max_claim_len);
      let claims_bound = SystemDeserializeV7::u64_max(total_claims, Goldilocks::gl_to_bytes(65536));
      let (fixed_items, ok_fi) = checked_add(claims_bound, Goldilocks::gl_to_bytes(131072));
      let (rows, lrows, ok) = batch_budget_rows(circuits, headers, UInt64::ZERO, UInt64::ZERO);
      let (items, ok_a) = checked_add(lrows, fixed_items);
      let (beta, ok_b1) = checked_mul(items, Goldilocks::gl_to_bytes(2));
      let (gamma, ok_b2) = checked_mul(beta, Goldilocks::gl_to_bytes(eff_len));
      assert_eq!(ok_c * ok_fi * ok * ok_a * ok_b1 * ok_b2
        * v7_rows_budget_le(rows) * v7_budget_le(beta) * v7_budget_le(gamma), 1,
        "batch v7: over Protocol v7 QROM-Q1 row/lookup budget");
      1
    }

  fn assert_u64s_zero(ws: Lists::List<U64>) -> Field {
      match (*(ws)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(w, rest) => {
          UInt64::is_zero(w) * assert_u64s_zero(rest) } ,
      }
    }

  fn pinned_width(circ: SystemDeserializeV7::SysCircuitV7, prep: SystemDeserializeV7::OptIdxV7) -> Field {
      let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, _lks, _k, mw, pw, _ph, _s2w) = circ;
      match prep {
        SystemDeserializeV7::OptIdxV7::NoIdx => {  mw } ,
        SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => {  pw + mw } ,
      }
    }

  fn shard_pins_ok(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        active: Lists::List<Field>, pins: Lists::List<Lists::List<Ext5>>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pins));
          1 } ,
        Lists::Node::Cons(circ, crest) => {
          let &Lists::Node::Cons(prep, prest) = prep_indices;
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {  shard_pins_ok(crest, prest, arest, pins) } ,
            _ => {
              let &Lists::Node::Cons(row, rows) = pins;
              assert_eq!(Lists::length(row), pinned_width(circ, prep),
                "pinning v7: claimed values at z0 do not match circuit width");
              shard_pins_ok(crest, prest, arest, rows) } ,
          } } ,
      }
    }

  fn pins_ok(circuits: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>, pinned: OpenedRound5) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pinned));
          1 } ,
        Lists::Node::Cons(h, hrest) => {
          let &Lists::Node::Cons(pins, prest) = pinned;
          let ProofDeserializeV7::ShardHeaderV7::Mk(active, _cap, _lds, _claims) = h;
          assert_eq!(shard_pins_ok(circuits, prep_indices, active, pins), 1);
          pins_ok(circuits, prep_indices, hrest, prest) } ,
      }
    }

  fn split_pins(acirc: Lists::List<SystemDeserializeV7::SysCircuitV7>,
        aprep: Lists::List<SystemDeserializeV7::OptIdxV7>,
        pins: Lists::List<Lists::List<Ext5>>)
        -> (Lists::List<Lists::List<Ext5>>, Lists::List<Lists::List<Ext5>>) {
      match (*(acirc)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(circ, crest) => {
          let &Lists::Node::Cons(prep, prest) = aprep;
          let &Lists::Node::Cons(row, rows) = pins;
          let (mains, fixeds) = split_pins(crest, prest, rows);
          let SystemDeserializeV7::SysCircuitV7::Mk(_nodes, _nc, _zeros, _md, _lks, _k, _mw, pw, _ph, _s2w) = circ;
          match prep {
            SystemDeserializeV7::OptIdxV7::NoIdx => {
              ((&(Lists::Node::Cons(row, mains))), fixeds) } ,
            SystemDeserializeV7::OptIdxV7::SomeIdx(_j) => {
              ((&(Lists::Node::Cons(Lists::drop(row, pw), mains))),
               (&(Lists::Node::Cons(PcsV7::take_ext5_list(row, pw), fixeds)))) } ,
          } } ,
      }
    }

  fn pinning_heights_ok(z0: Ext5, lds: Lists::List<Field>, log_blowup: Field) -> Field {
      match (*(lds)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(k, rest) => {
          assert_eq!(ext5_is_one(ext5_exp_pow2(z0, k)), 0,
            "pinning v7: z0 lies on a trace domain");
          -- `7^-1 mod p = 2635249152773512046`
          let unshifted = GoldilocksExt5::eg5_scale(2635249152773512046, z0);
          assert_eq!(ext5_is_one(ext5_exp_pow2(unshifted, k + log_blowup)), 0,
            "pinning v7: z0 lies on a committed coset");
          pinning_heights_ok(z0, rest, log_blowup) } ,
      }
    }

  inline fn pinning_point_ok(z0: Ext5, log_degrees: Lists::List<UInt8::U8>, log_blowup: Field) -> Field {
      assert_eq!(ext5_is_zero(z0), 0, "pinning v7: z0 is zero");
      pinning_heights_ok(z0, PcsV7::collect_heights_desc(log_degrees, 0, (&(Lists::Node::Nil))), log_blowup)
    }

  fn verify_shard_v7(sys: SystemDeserializeV7::SysV7, header: ProofDeserializeV7::ShardHeaderV7,
        shard: Field, proof: ProofDeserializeV7::ProofV7, ch: ChallengerV7::V7Ch,
        lch: Ext5, fch: Ext5, z0: Ext5, pins: Lists::List<Lists::List<Ext5>>) -> Ext5 {
      let SystemDeserializeV7::SysV7::Mk(params, _seed, _shape, circuits, commit, prep_indices) = sys;
      let SystemDeserializeV7::SysParamsV7::Mk(log_blowup, cap_height, log_final_poly_len,
        max_log_arity, num_queries, commit_pow_bits, query_pow_bits, _pinning) = params;
      let _ = PcsFriExt5::assert_cdhz25_params(
        log_blowup, num_queries, commit_pow_bits, query_pow_bits,
        max_log_arity, log_final_poly_len, cap_height);
      assert_eq!(max_log_arity, 1);
      assert_eq!(log_final_poly_len, 0);
      let max_log_deg = match log_blowup {
        3 => { 25 } ,
        _ => { 23 } ,
      };
      let ProofDeserializeV7::ShardHeaderV7::Mk(h_active, h_cap, h_lds, h_claims) = header;
      let ProofDeserializeV7::ProofV7::Mk(active, commitments, accs, log_degrees, opening,
                   q_opened, prep_opt, stage1, stage2) = proof;
      let ProofDeserializeV7::FriProofV7::Mk(_f_commits, commit_pow_witnesses, _f_io, _f_cpo, _f_fp, query_pow_witness) = opening;
      let _cpow_zero_ok = match commit_pow_bits {
        0 => {
          assert_eq!(assert_u64s_zero(commit_pow_witnesses), 1,
            "v7 fri: nonzero commit PoW witness when commit_pow_bits == 0");
          1 } ,
        _ => {  1 } ,
      };
      let _qpow_zero_ok = match query_pow_bits {
        0 => {
          assert_eq!(UInt64::is_zero(query_pow_witness), 1,
            "v7 fri: nonzero query PoW witness when query_pow_bits == 0");
          1 } ,
        _ => {  1 } ,
      };
      let num_circuits = Lists::length(accs);
      assert_eq!(Fields::is_zero(num_circuits), 0);
      assert_eq!(Lists::length(stage1), num_circuits);
      assert_eq!(Lists::length(stage2), num_circuits);
      assert_eq!(Lists::length(q_opened), num_circuits);
      assert_eq!(assert_bits(active), 1);
      assert_eq!(Fields::is_zero(Lists::length(active) - Lists::length(circuits)), 1);
      let acirc = select_active_circuits(circuits, active);
      let aprep = select_active_prep(prep_indices, active);
      assert_eq!(Fields::is_zero(Lists::length(acirc) - Lists::length(accs)), 1);
      let ProofDeserializeV7::CommitmentsV7::Mk(s1c, s2c, qc) = commitments;
      assert_eq!(assert_same_bits(h_active, active), 1);
      assert_eq!(assert_same_cap64(h_cap, s1c), 1);
      assert_eq!(assert_same_u8s(h_lds, log_degrees), 1);
      assert_eq!(assert_log_degrees_ok(log_degrees), 1);
      assert_eq!(count_ones(active), Lists::length(log_degrees));
      let prep_cap = opt_commit_cap(commit);
      let _prep_match = match commit {
        SystemDeserializeV7::OptCommitV7::NoCommit => {
          let ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed = prep_opt;
          1 } ,
        SystemDeserializeV7::OptCommitV7::SomeCommit(_c) => {
          let ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(_r) = prep_opt;
          1 } ,
      };
      let (alpha, zeta, post_zeta_ch) = ChallengerV7::shard_fiat_shamir_v7(ch, shard, s2c, qc, accs);
      assert_eq!(ext5_is_zero(zeta), 0);
      let acc0 = claims_acc_v7([0, 0, 0, 0, 0], h_claims, lch, fch);
      assert_eq!(SystemDeserializeV7::assert_circuits_qd_ok(acirc, pow2(log_blowup)), 1);
      let _ood = ood_loop_v7(acirc, aprep, log_degrees, accs, stage1, stage2,
               prep_opt, q_opened, acc0, lch, fch, alpha, zeta, max_log_deg);
      assert_eq!(pinning_point_ok(z0, log_degrees, log_blowup), 1);
      let (main_pins, fixed_pins) = split_pins(acirc, aprep, pins);
      assert_eq!(PcsV7::pcs_fri_verify_v7(post_zeta_ch, stage1, stage2, q_opened, prep_opt, opening,
        s1c, s2c, qc, prep_cap, aprep, log_degrees, zeta,
        num_circuits, log_blowup, num_queries, commit_pow_bits,
        query_pow_bits, z0, main_pins, fixed_pins), 1);
      last_acc(accs)
    }

  fn next_pins(pinned: OpenedRound5) -> (Lists::List<Lists::List<Ext5>>, OpenedRound5) {
      let Lists::Node::Cons(pins, rest) = (*(pinned));
      (pins, rest)
    }

  fn verify_shards_v7(sys: SystemDeserializeV7::SysV7,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        proofs: Lists::List<ProofDeserializeV7::ProofV7>,
        pinned: OpenedRound5, shard: Field, ch: ChallengerV7::V7Ch,
        lch: Ext5, fch: Ext5, z0: Ext5, acc: Ext5) -> Ext5 {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(proofs));
          acc } ,
        Lists::Node::Cons(h, hrest) => {
          let Lists::Node::Cons(p, prest) = (*(proofs));
          let (pins, pinned_rest) = next_pins(pinned);
          let r = verify_shard_v7(sys, h, shard, p, ch, lch, fch, z0, pins);
          verify_shards_v7(sys, hrest, prest, pinned_rest, shard + 1, ch, lch, fch, z0,
            GoldilocksExt5::eg5_add(acc, r)) } ,
      }
    }

  fn batch_challenges_v7(sys: SystemDeserializeV7::SysV7,
        headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        messages: Lists::List<ProofDeserializeV7::BatchMessageV7>,
        pinned: OpenedRound5) -> (Ext5, Ext5, Ext5, ChallengerV7::V7Ch) {
      let SystemDeserializeV7::SysV7::Mk(_params, seed, shape, circuits, commit, prep_indices) = sys;
      let prep_cap = opt_commit_cap(commit);
      assert_eq!(pins_ok(circuits, prep_indices, headers, pinned), 1);
      ChallengerV7::pinned_fiat_shamir_v7(seed, shape, prep_cap, headers, messages, pinned)
    }

  fn batch_claims(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Lists::List<Lists::List<U64>> {
      match (*(headers)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserializeV7::ShardHeaderV7::Mk(_active, _cap, _lds, claims) = h;
          Lists::concat(claims, batch_claims(rest)) } ,
      }
    }

  fn verify_batch_v7(sys: SystemDeserializeV7::SysV7, batch: ProofDeserializeV7::BatchV7)
        -> Lists::List<Lists::List<U64>> {
      let ProofDeserializeV7::BatchV7::Mk(headers, messages, proofs, pinned) = batch;
      assert_eq!(assert_shard_count_ok_v7(Lists::length(headers)), 1);
      assert_eq!(RomAdmissionV7::assert_batch_bounds(sys, headers), 1);
      assert_eq!(assert_row_budget_v7(sys, headers), 1);
      assert_eq!(Lists::length(proofs), Lists::length(headers));
      assert_eq!(RomAdmissionV7::assert_closure_pairs(messages, 0, 0), 1);
      let SystemDeserializeV7::SysV7::Mk(_params, _seed, _shape, circuits, _commit, _prep_indices) = sys;
      assert_eq!(RomAdmissionV7::assert_no_forbidden_memseg(circuits), 1);
      assert_eq!(RomAdmissionV7::assert_closure_widths_ok(circuits, headers, messages), 1);
      assert_eq!(RomAdmissionV7::assert_unsegmented_rom_shards_ok(circuits, headers), 1);
      let (z0, lch, fch, ch) = batch_challenges_v7(sys, headers, messages, pinned);
      let acc = messages_acc_v7([0, 0, 0, 0, 0], messages, lch, fch);
      let total = verify_shards_v7(sys, headers, proofs, pinned, 0, ch, lch, fch, z0, acc);
      assert_eq!(ext5_is_zero(total), 1);
      batch_claims(headers)
    }

  inline fn verify_batch_at_v7(sys: SystemDeserializeV7::SysV7, idx: Field, len: Field,
        claims: Lists::List<Lists::List<U64>>) -> Field {
      let (batch, stop) = ProofDeserializeV7::read_batch(idx);
      assert_eq!(stop, idx + len);
      let found = verify_batch_v7(sys, batch);
      assert_eq!(assert_same_claims(found, claims), 1);
      1
    }

  inline fn read_claims(stream: Bytes::Stream) -> (Lists::List<Lists::List<U64>>, Bytes::Stream) {
      let (n, s) = ProofDeserializeV7::read_count(stream);
      read_claims_n(s, n)
    }

  fn read_claims_n(stream: Bytes::Stream, n: Field) -> (Lists::List<Lists::List<U64>>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (c, s) = read_one_claim(stream);
          let (rest, s2) = read_claims_n(s, n - 1);
          ((&(Lists::Node::Cons(c, rest))), s2) } ,
      }
    }

  inline fn read_one_claim(stream: Bytes::Stream) -> (Lists::List<U64>, Bytes::Stream) {
      let (m, s) = ProofDeserializeV7::read_count(stream);
      read_claim_vals_n(s, m)
    }

  fn read_claim_vals_n(stream: Bytes::Stream, n: Field) -> (Lists::List<U64>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (x, s) = ProofDeserializeV7::read_u64(stream);
          assert_eq!(Goldilocks::gl_lt_p(x), 1);
          let (rest, s2) = read_claim_vals_n(s, n - 1);
          ((&(Lists::Node::Cons(x, rest))), s2) } ,
      }
    }
}
⟧

end MultiStark.V7

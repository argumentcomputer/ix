import Aiur.Modules.Frontend

/-! # MultiStark outer-hop module `StarkVerifier` (`StarkVerifierOuterHop`)

Dedicated multi-arity outer-hop multi-stark verifier for Hop 3 / Hop 4 of the
4-hop `<500 KiB` shrinker (`MultiStark.StarkShrinkNarrow`).

Leaves `StarkVerifier.lean` untouched so pinned `ixvm` / `aggregation` keys stay
byte-identical. Enforces:
* the exact CertiFRI-proved pinned parameter presets (`CertiFri.Stark.Preset.pinned`):
  - inner binary preset (`Preset.binary`, `L = 5`):
    `lb = 2`, `lfp = 0`, `mla = 1`, `q >= 128`, `cpow <= 32`, `qpow = 20`,
  - outer pinned multi-arity presets (`Preset.balanced`, `L = 8` and `Preset.ultraZk`, `L = 10`):
    `lb = 4`, `lfp = 8`, `mla = 3`, `cpow = 0`, `(q, qpow) ∈ {(58, 28), (55, 30)}`
    (explicitly rejecting `Preset.fast` `(4, 8, 3, 62, 0, 24)` and all off-preset tuples),
* preset-specific pinned row budgets `floor(ROUND_BUDGET / C(L, 2))` for `L ∈ {5, 8, 10}`,
* the unified unsegmented-ROM 1-shard gate (`headers.len == 1` whenever any circuit without
  `MEMSEG = 16` has either a `ROM = 2` receive pull or `preprocessed_height > 0` with a lookup
  whose `args` transitively reference any `Main` column),

dispatching FRI verification to `PcsMultiArity` (`Pcs::pcs_fri_verify` with
`log_final_poly_len` and `max_log_arity`). -/

namespace MultiStark.Source

def starkVerifierOuterHop : Aiur.Modules.Program Nat := aiur⟦
module StarkVerifier {
  inline fn ext_is_zero(e: ProofDeserialize::Ext) -> Field {
      Goldilocks::gl_is_zero(e[0]) * Goldilocks::gl_is_zero(e[1]) * Goldilocks::gl_is_zero(e[2])
    }

  fn b8_onto(b: [UInt8::U8; 8], tail: Bytes::Stream) -> Bytes::Stream {
      (&(Lists::Node::Cons(b[0], (&(Lists::Node::Cons(b[1], (&(Lists::Node::Cons(b[2],
      (&(Lists::Node::Cons(b[3], (&(Lists::Node::Cons(b[4], (&(Lists::Node::Cons(b[5],
      (&(Lists::Node::Cons(b[6], (&(Lists::Node::Cons(b[7], tail))))))))))))))))))))))))
    }

  inline fn digest_onto(d: ProofDeserialize::Digest, tail: Bytes::Stream) -> Bytes::Stream {
      b8_onto(d[0], b8_onto(d[1], b8_onto(d[2], b8_onto(d[3], tail))))
    }

  fn cap_onto(cap: ProofDeserialize::MerkleCap, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(cap)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(d, rest) => {
          let Lists::Node::Nil = (*(rest));
          digest_onto((*(d)), tail) } ,
      }
    }

  fn log_degrees_onto(lds: Lists::List<UInt8::U8>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(lds)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(ld, rest) => {
          b8_onto([ld, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], log_degrees_onto(rest, tail)) } ,
      }
    }

  fn rev_onto(l: Bytes::Stream, acc: Bytes::Stream) -> Bytes::Stream {
      match (*(l)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(b, rest) => {  rev_onto(rest, (&(Lists::Node::Cons(b, acc)))) } ,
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

  fn snoc_b8(input: Bytes::Stream, b: [UInt8::U8; 8]) -> Bytes::Stream {
      Lists::concat(input, b8_onto(b, (&(Lists::Node::Nil))))
    }

  fn snoc_cap(input: Bytes::Stream, cap: ProofDeserialize::MerkleCap) -> Bytes::Stream {
      let &Lists::Node::Cons(d, cap_rest) = cap;
      let Lists::Node::Nil = (*(cap_rest));
      Lists::concat(input, digest_onto((*(d)), (&(Lists::Node::Nil))))
    }

  fn accs_onto(accs: Lists::List<ProofDeserialize::Ext>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(accs)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(e, rest) => {
          b8_onto(Goldilocks::gl_to_bytes(e[0]),
            b8_onto(Goldilocks::gl_to_bytes(e[1]),
              b8_onto(Goldilocks::gl_to_bytes(e[2]), accs_onto(rest, tail)))) } ,
      }
    }

  inline fn seed_tag_onto(tail: Bytes::Stream) -> Bytes::Stream {
      (&(Lists::Node::Cons(UInt8::BYTE_109, (&(Lists::Node::Cons(UInt8::BYTE_117, (&(Lists::Node::Cons(UInt8::BYTE_108,
      (&(Lists::Node::Cons(UInt8::BYTE_116, (&(Lists::Node::Cons(UInt8::BYTE_105, (&(Lists::Node::Cons(UInt8::BYTE_45,
      (&(Lists::Node::Cons(UInt8::BYTE_115, (&(Lists::Node::Cons(UInt8::BYTE_116, (&(Lists::Node::Cons(UInt8::BYTE_97,
      (&(Lists::Node::Cons(UInt8::BYTE_114, (&(Lists::Node::Cons(UInt8::BYTE_107, (&(Lists::Node::Cons(UInt8::BYTE_47,
      (&(Lists::Node::Cons(UInt8::BYTE_118, (&(Lists::Node::Cons(UInt8::BYTE_54,
      tail))))))))))))))))))))))))))))))))))))))))))
    }

  fn limbs_onto(ls: Lists::List<UInt64::U64>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(ls)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(l, rest) => {  b8_onto(l, limbs_onto(rest, tail)) } ,
      }
    }

  inline fn opt_commit_cap(commit: SystemDeserialize::OptCommit) -> ProofDeserialize::MerkleCap {
      match commit {
        SystemDeserialize::OptCommit::NoCommit => {  (&(Lists::Node::Nil)) } ,
        SystemDeserialize::OptCommit::SomeCommit(c) => {  c } ,
      }
    }

  fn active_onto(active: Lists::List<Field>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(active)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(b, rest) => {
          b8_onto([UInt8::from_field(b), UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0],
                  active_onto(rest, tail)) } ,
      }
    }

  fn ext_exp_pow2(e: ProofDeserialize::Ext, k: Field) -> ProofDeserialize::Ext {
      match k {
        0 => {  e } ,
        _ => {  ext_exp_pow2(Pcs::eg3_mul(e, e), k - 1) } ,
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

  inline fn trace_vanishing(zeta: ProofDeserialize::Ext, l: Field) -> ProofDeserialize::Ext {
      Pcs::eg3_sub(ext_exp_pow2(zeta, l), [1, 0, 0])
    }

  fn pow2(l: Field) -> Field {
      match l {
        0 => {  1 } ,
        _ => {  2 * pow2(l - 1) } ,
      }
    }

  inline fn trace_selectors(zeta: ProofDeserialize::Ext, l: Field) -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, Goldilocks::Goldilocks, ProofDeserialize::Ext) {
      let zeta_pow_n = ext_exp_pow2(zeta, l);
      let zh = Pcs::eg3_sub(zeta_pow_n, [1, 0, 0]);
      let g = two_adic_gen(l);
      let ginv = Goldilocks::gl_inv_nonzero(g);
      let is_first = Pcs::eg3_div_nonzero(zh, Pcs::eg3_sub(zeta, [1, 0, 0]));
      let is_last = Pcs::eg3_div_nonzero(zh, Pcs::eg3_sub(zeta, [ginv, 0, 0]));
      let is_trans = Pcs::eg3_sub(zeta, [ginv, 0, 0]);
      let inv_van = Pcs::eg3_inv_nonzero(zh);
      (is_first, is_last, is_trans, inv_van, g, zeta_pow_n)
    }

  fn ood_fold(acc: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, x: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      Pcs::eg3_add(Pcs::eg3_mul(acc, alpha), x)
    }

  -- Reassemble `c0 + c1*X + c2*X^2` in $\mathbb{F}_p[X]/(X^3 - X - 1)$ (`X^3 = 1 + X`, `X^4 = X + X^2`).
  fn from_ext_basis(c0: ProofDeserialize::Ext, c1: ProofDeserialize::Ext, c2: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      [Goldilocks::gl_add(Goldilocks::gl_add(c0[0], c1[2]), c2[1]),
       Goldilocks::gl_add(Goldilocks::gl_add(Goldilocks::gl_add(Goldilocks::gl_add(c0[1], c1[0]), c1[2]), c2[1]), c2[2]),
       Goldilocks::gl_add(Goldilocks::gl_add(Goldilocks::gl_add(c0[2], c1[1]), c2[0]), c2[2])]
    }

  fn reconstruct_ext_row(raw: Lists::List<ProofDeserialize::Ext>) -> Lists::List<ProofDeserialize::Ext> {
      match (*(raw)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(c0, t1) => {
          let Lists::Node::Cons(c1, t2) = (*(t1));
          let Lists::Node::Cons(c2, t3) = (*(t2));
          (&(Lists::Node::Cons(from_ext_basis(c0, c1, c2), reconstruct_ext_row(t3)))) } ,
      }
    }

  fn eval_at(nodes: Lists::List<SystemDeserialize::SysNode>, i: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>, prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>, publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      let nd = Lists::lookup(nodes, i);
      match nd {
        SystemDeserialize::SysNode::Const(c) => {  [c, 0, 0] } ,
        SystemDeserialize::SysNode::Var(src, off, idx) => {

          let sel = src + src + off;
          match sel {
            0 => {  Lists::lookup(prep, idx) } ,
            1 => {  Lists::lookup(prep_next, idx) } ,
            2 => {  Lists::lookup(main, idx) } ,
            3 => {  Lists::lookup(main_next, idx) } ,
            4 => {  Lists::lookup(s2, idx) } ,
            _ => {  Lists::lookup(s2next, idx) } ,
          } } ,
        SystemDeserialize::SysNode::Public(idx) => {  Lists::lookup(publics, idx) } ,
        SystemDeserialize::SysNode::IsFirstRow => {  isf } ,
        SystemDeserialize::SysNode::IsLastRow => {  isl } ,
        SystemDeserialize::SysNode::IsTransition => {  ist } ,
        SystemDeserialize::SysNode::Add(a, b) => {
          Pcs::eg3_add(eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
                 eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Sub(a, b) => {
          Pcs::eg3_sub(eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
                 eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Mul(a, b) => {
          Pcs::eg3_mul(eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
                 eval_at(nodes, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Neg(a) => {
          Pcs::eg3_neg(eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
      }
    }

  fn fold_roots(acc: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, zeros: Lists::List<Field>, nodes: Lists::List<SystemDeserialize::SysNode>,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>, prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>, publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(zeros)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(z, rest) => {
          let v = eval_at(nodes, z, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          fold_roots(ood_fold(acc, alpha, v), alpha, rest, nodes,
                     main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  -- Coordinate-wise multiplication in `Ext3[Y] / (Y^3 - Y - 1)` via Karatsuba (6 `eg3_mul`s).
  fn triple_mul(a0: ProofDeserialize::Ext, a1: ProofDeserialize::Ext, a2: ProofDeserialize::Ext,
        b0: ProofDeserialize::Ext, b1: ProofDeserialize::Ext, b2: ProofDeserialize::Ext)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext) {
      let v0 = Pcs::eg3_mul(a0, b0);
      let v1 = Pcs::eg3_mul(a1, b1);
      let v2 = Pcs::eg3_mul(a2, b2);
      let m01 = Pcs::eg3_sub(Pcs::eg3_sub(Pcs::eg3_mul(Pcs::eg3_add(a0, a1), Pcs::eg3_add(b0, b1)), v0), v1);
      let m02 = Pcs::eg3_sub(Pcs::eg3_sub(Pcs::eg3_mul(Pcs::eg3_add(a0, a2), Pcs::eg3_add(b0, b2)), v0), v2);
      let m12 = Pcs::eg3_sub(Pcs::eg3_sub(Pcs::eg3_mul(Pcs::eg3_add(a1, a2), Pcs::eg3_add(b1, b2)), v1), v2);
      (Pcs::eg3_add(v0, m12),
       Pcs::eg3_add(Pcs::eg3_add(m01, m12), v2),
       Pcs::eg3_add(Pcs::eg3_add(m02, v1), v2))
    }

  fn logup_fingerprint(args: Lists::List<Field>, g0: ProofDeserialize::Ext, g1: ProofDeserialize::Ext, g2: ProofDeserialize::Ext, nodes: Lists::List<SystemDeserialize::SysNode>,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>, prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>, publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext) {
      match (*(args)) {
        Lists::Node::Nil => {  ([0, 0, 0], [0, 0, 0], [0, 0, 0]) } ,
        Lists::Node::Cons(a, rest) => {
          let (f0, f1, f2) = logup_fingerprint(rest, g0, g1, g2, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let (m0, m1, m2) = triple_mul(f0, f1, f2, g0, g1, g2);
          let av = eval_at(nodes, a, main, main_next, prep, prep_next, s2, s2next,
                           publics, isf, isl, ist);
          (Pcs::eg3_add(m0, av), m1, m2) } ,
      }
    }

  fn logup_steps_fold(acc: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, lks: Lists::List<SystemDeserialize::SysLookup>, j: Field, lcount: Field,
        g: Field, rem: Field, k: Field,
        p0: ProofDeserialize::Ext, p1: ProofDeserialize::Ext, p2: ProofDeserialize::Ext,
        r0: ProofDeserialize::Ext, r1: ProofDeserialize::Ext, r2: ProofDeserialize::Ext,
        inj0: ProofDeserialize::Ext, inj1: ProofDeserialize::Ext, inj2: ProofDeserialize::Ext,
        b0: ProofDeserialize::Ext, b1: ProofDeserialize::Ext, b2: ProofDeserialize::Ext,
        g0: ProofDeserialize::Ext, g1: ProofDeserialize::Ext, g2: ProofDeserialize::Ext,
        nodes: Lists::List<SystemDeserialize::SysNode>,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>, prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>, publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(lks)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
          let (f0, f1, f2) = logup_fingerprint(args, g0, g1, g2, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let m0 = Pcs::eg3_add(f0, b0);
          let m1 = Pcs::eg3_add(f1, b1);
          let m2 = Pcs::eg3_add(f2, b2);
          let mv = eval_at(nodes, mid, main, main_next, prep, prep_next, s2, s2next,
                           publics, isf, isl, ist);

          let (rm0, rm1, rm2) = triple_mul(r0, r1, r2, m0, m1, m2);
          let nr0 = Pcs::eg3_add(rm0, Pcs::eg3_mul(mv, p0));
          let nr1 = Pcs::eg3_add(rm1, Pcs::eg3_mul(mv, p1));
          let nr2 = Pcs::eg3_add(rm2, Pcs::eg3_mul(mv, p2));
          let (np0, np1, np2) = triple_mul(p0, p1, p2, m0, m1, m2);
          match (j + 1 - lcount) {
            0 => {
              let g3 = g + g + g;
              let s0 = Lists::lookup(s2, g3);
              let s1 = Lists::lookup(s2, g3 + 1);
              let s2v = Lists::lookup(s2, g3 + 2);
              let t0 = Pcs::eg3_add(Lists::lookup(s2next, 0), inj0);
              let t1 = Pcs::eg3_add(Lists::lookup(s2next, 1), inj1);
              let t2 = Pcs::eg3_add(Lists::lookup(s2next, 2), inj2);
              let (c0, c1, c2) = triple_mul(np0, np1, np2, Pcs::eg3_sub(t0, s0), Pcs::eg3_sub(t1, s1), Pcs::eg3_sub(t2, s2v));
              ood_fold(ood_fold(ood_fold(acc, alpha, Pcs::eg3_sub(c0, nr0)), alpha, Pcs::eg3_sub(c1, nr1)), alpha, Pcs::eg3_sub(c2, nr2)) } ,
            _ => {  match rem - 1 {
              0 => {
                let g3 = g + g + g;
                let s0 = Lists::lookup(s2, g3);
                let s1 = Lists::lookup(s2, g3 + 1);
                let s2v = Lists::lookup(s2, g3 + 2);
                let t0 = Lists::lookup(s2, g3 + 3);
                let t1 = Lists::lookup(s2, g3 + 4);
                let t2 = Lists::lookup(s2, g3 + 5);
                let (c0, c1, c2) = triple_mul(np0, np1, np2, Pcs::eg3_sub(t0, s0), Pcs::eg3_sub(t1, s1), Pcs::eg3_sub(t2, s2v));
                let acc1 = ood_fold(ood_fold(ood_fold(acc, alpha, Pcs::eg3_sub(c0, nr0)), alpha,
                                    Pcs::eg3_sub(c1, nr1)), alpha, Pcs::eg3_sub(c2, nr2));
                logup_steps_fold(acc1, alpha, rest, j + 1, lcount,
                  g + 1, k, k, [1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
                  inj0, inj1, inj2, b0, b1, b2, g0, g1, g2, nodes,
                  main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
              _ => {
                logup_steps_fold(acc, alpha, rest, j + 1, lcount,
                  g, rem - 1, k, np0, np1, np2, nr0, nr1, nr2,
                  inj0, inj1, inj2, b0, b1, b2, g0, g1, g2, nodes,
                  main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
            } } ,
          } } ,
      }
    }

  inline fn ood_composition(nodes: Lists::List<SystemDeserialize::SysNode>, zeros: Lists::List<Field>, lks: Lists::List<SystemDeserialize::SysLookup>,
        k: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>, prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>, publics: Lists::List<ProofDeserialize::Ext>,
        lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext, accp: ProofDeserialize::Ext, naccp: ProofDeserialize::Ext,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, inorm: Field) -> ProofDeserialize::Ext {
      let base = fold_roots([0, 0, 0], alpha, zeros, nodes,
                 main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);

      let b0 = [lch[0], 0, 0]; let b1 = [lch[1], 0, 0]; let b2 = [lch[2], 0, 0];
      let g0 = [fch[0], 0, 0]; let g1 = [fch[1], 0, 0]; let g2 = [fch[2], 0, 0];
      let a0 = [accp[0], 0, 0]; let a1 = [accp[1], 0, 0]; let a2 = [accp[2], 0, 0];
      let na0 = [naccp[0], 0, 0]; let na1 = [naccp[1], 0, 0]; let na2 = [naccp[2], 0, 0];

      let inj0 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na0, a0), [inorm, 0, 0]));
      let inj1 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na1, a1), [inorm, 0, 0]));
      let inj2 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na2, a2), [inorm, 0, 0]));
      match (*(lks)) {

        Lists::Node::Nil => {
          let acc = ood_fold(base, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 0), Lists::lookup(s2, 0)), inj0));
          let acc = ood_fold(acc, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 1), Lists::lookup(s2, 1)), inj1));
          ood_fold(acc, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 2), Lists::lookup(s2, 2)), inj2)) } ,
        Lists::Node::Cons(_h, _t) => {
          logup_steps_fold(base, alpha, lks, 0, Lists::length(lks),
            0, k, k, [1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], inj0, inj1, inj2,
            b0, b1, b2, g0, g1, g2, nodes,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  inline fn build_publics(lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext, accp: ProofDeserialize::Ext, naccp: ProofDeserialize::Ext) -> Lists::List<ProofDeserialize::Ext> {
      (&(Lists::Node::Cons([lch[0], 0, 0], (&(Lists::Node::Cons([lch[1], 0, 0], (&(Lists::Node::Cons([lch[2], 0, 0],
      (&(Lists::Node::Cons([fch[0], 0, 0], (&(Lists::Node::Cons([fch[1], 0, 0], (&(Lists::Node::Cons([fch[2], 0, 0],
      (&(Lists::Node::Cons([accp[0], 0, 0], (&(Lists::Node::Cons([accp[1], 0, 0], (&(Lists::Node::Cons([accp[2], 0, 0],
      (&(Lists::Node::Cons([naccp[0], 0, 0], (&(Lists::Node::Cons([naccp[1], 0, 0], (&(Lists::Node::Cons([naccp[2], 0, 0],
      (&(Lists::Node::Nil))))))))))))))))))))))))))))))))))))))
    }

  fn quotient_eval(slices: Lists::List<ProofDeserialize::Ext>, zeta_pow_n: ProofDeserialize::Ext, pow: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(slices)) {
        Lists::Node::Nil => {  [0, 0, 0] } ,
        Lists::Node::Cons(c, rest) => {
          Pcs::eg3_add(Pcs::eg3_mul(pow, c), quotient_eval(rest, zeta_pow_n, Pcs::eg3_mul(pow, zeta_pow_n))) } ,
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

  inline fn ood_prep_rows(prep_opt: ProofDeserialize::PreprocessedOpt, oi: SystemDeserialize::OptIdx)
        -> (Lists::List<ProofDeserialize::Ext>, Lists::List<ProofDeserialize::Ext>, ProofDeserialize::PreprocessedOpt) {
      match oi {
        SystemDeserialize::OptIdx::NoIdx => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), prep_opt) } ,
        SystemDeserialize::OptIdx::SomeIdx(_j) => {
          match prep_opt {
            ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil)), prep_opt) } ,
            ProofDeserialize::PreprocessedOpt::SomePreprocessed(round) => {
              let &Lists::Node::Cons(pr, round_rest) = round;
              let &Lists::Node::Cons(p0, pr1) = pr;
              let &Lists::Node::Cons(p1, pr2) = pr1;
              let Lists::Node::Nil = (*(pr2));
              (p0, p1, ProofDeserialize::PreprocessedOpt::SomePreprocessed(round_rest)) } ,
          } } ,
      }
    }

  fn ood_loop(circuits: Lists::List<SystemDeserialize::SysCircuit>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        log_degrees: Lists::List<UInt8::U8>, accs: Lists::List<ProofDeserialize::Ext>,
        stage1: ProofDeserialize::OpenedRound, stage2: ProofDeserialize::OpenedRound, prep_opt: ProofDeserialize::PreprocessedOpt,
        q_opened: ProofDeserialize::OpenedRound, accp: ProofDeserialize::Ext,
        lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, zeta: ProofDeserialize::Ext) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(log_degrees));
          let Lists::Node::Nil = (*(accs));
          let Lists::Node::Nil = (*(stage1));
          let Lists::Node::Nil = (*(stage2));
          let Lists::Node::Nil = (*(q_opened));
          let _prep_done = match prep_opt {
            ProofDeserialize::PreprocessedOpt::NoPreprocessed => {  1 } ,
            ProofDeserialize::PreprocessedOpt::SomePreprocessed(rem) => {
              let Lists::Node::Nil = (*(rem));
              1 } ,
          };
          1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, _node_count, zeros, md, lks, k, mw, pw, ph, s2w) = circ;
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          let &Lists::Node::Cons(ld8, ld_rest) = log_degrees;
          assert_eq!(UInt8::less_than(ld8, UInt8::BYTE_32), 1);
          let l = UInt8::to_field(ld8);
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
          let publics = build_publics(lch, fch, accp, naccp);
          let height = pow2(l);
          assert_eq!((1 - Fields::is_zero(ph)) * (height - ph), 0);
          let inorm = Goldilocks::gl_inv_nonzero(Goldilocks::gl_mul(height, g));
          let comp = ood_composition(nodes, zeros, lks, k,
                                     main, main_next, prep, prep_next, s2row, s2next,
                                     publics, lch, fch, accp, naccp,
                                     isf, isl, ist, alpha, inorm);

          let &Lists::Node::Cons(qmat, q_rest) = q_opened;
          let &Lists::Node::Cons(qrow, qmat_rest) = qmat;
          let Lists::Node::Nil = (*(qmat_rest));
          let slices = reconstruct_ext_row(qrow);
          assert_eq!(Fields::is_zero(Lists::length(slices) - qd), 1);
          let quot = quotient_eval(slices, zeta_pow_n, [1, 0, 0]);
          assert_eq!(Pcs::eg3_eq(Pcs::eg3_mul(comp, invv), quot), 1);
          ood_loop(rest, pi_rest, ld_rest, acc_rest, s1_rest, s2_rest, prep_opt2,
                   q_rest, naccp, lch, fch, alpha, zeta) } ,
      }
    }

  fn fingerprint_vals(fch: ProofDeserialize::Ext, vals: Lists::List<UInt64::U64>) -> ProofDeserialize::Ext {
      match (*(vals)) {
        Lists::Node::Nil => {  [0, 0, 0] } ,
        Lists::Node::Cons(v, rest) => {
          assert_eq!(Goldilocks::gl_lt_p(v), 1);
          Pcs::eg3_add([Goldilocks::gl_val(v), 0, 0], Pcs::eg3_mul(fch, fingerprint_vals(fch, rest))) } ,
      }
    }

  fn claims_acc(acc: ProofDeserialize::Ext, claims: Lists::List<Lists::List<UInt64::U64>>, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(claims)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(c, rest) => {
          let msg = Pcs::eg3_add(lch, fingerprint_vals(fch, c));
          claims_acc(Pcs::eg3_add(acc, Pcs::eg3_inv_nonzero(msg)), rest, lch, fch) } ,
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

  fn select_active_circuits(circuits: Lists::List<SystemDeserialize::SysCircuit>, active: Lists::List<Field>) -> Lists::List<SystemDeserialize::SysCircuit> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(c, crest) => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {
              let SystemDeserialize::SysCircuit::Mk(_nodes, _node_count, _zeros, _md, _lks, _k, _mw, _pw, ph, _s2w) = c;
              assert_eq!(ph, 0);
              select_active_circuits(crest, arest) } ,
            _ => {  (&(Lists::Node::Cons(c, select_active_circuits(crest, arest)))) } ,
          } } ,
      }
    }

  fn select_active_prep(prep_indices: Lists::List<SystemDeserialize::OptIdx>, active: Lists::List<Field>) -> Lists::List<SystemDeserialize::OptIdx> {
      match (*(prep_indices)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(p, prest) => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => {
              let SystemDeserialize::OptIdx::NoIdx = p;
              select_active_prep(prest, arest) } ,
            _ => {  (&(Lists::Node::Cons(p, select_active_prep(prest, arest)))) } ,
          } } ,
      }
    }

  fn count_onto(n: Field, tail: Bytes::Stream) -> Bytes::Stream {
      b8_onto(Goldilocks::gl_to_bytes(n), tail)
    }

  fn claims_onto(claims: Lists::List<Lists::List<UInt64::U64>>, tail: Bytes::Stream) -> Bytes::Stream {
      count_onto(Lists::length(claims), claims_onto_each(claims, tail))
    }

  fn claims_onto_each(claims: Lists::List<Lists::List<UInt64::U64>>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(claims)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(c, rest) => {
          count_onto(Lists::length(c), limbs_onto(c, claims_onto_each(rest, tail))) } ,
      }
    }

  fn header_onto(h: ProofDeserialize::ShardHeader, tail: Bytes::Stream) -> Bytes::Stream {
      let ProofDeserialize::ShardHeader::Mk(active, cap, lds, claims) = h;
      let &Lists::Node::Cons(d, cap_rest) = cap;
      let Lists::Node::Nil = (*(cap_rest));
      active_onto(active,
        digest_onto((*(d)),
          count_onto(Lists::length(lds),
            log_degrees_onto(lds, claims_onto(claims, tail)))))
    }

  fn headers_onto(hs: Lists::List<ProofDeserialize::ShardHeader>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(hs)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(h, rest) => {  header_onto(h, headers_onto(rest, tail)) } ,
      }
    }

  fn messages_onto(ms: Lists::List<ProofDeserialize::BatchMessage>, tail: Bytes::Stream) -> Bytes::Stream {
      count_onto(Lists::length(ms), messages_onto_each(ms, tail))
    }

  fn messages_onto_each(ms: Lists::List<ProofDeserialize::BatchMessage>, tail: Bytes::Stream) -> Bytes::Stream {
      match (*(ms)) {
        Lists::Node::Nil => {  tail } ,
        Lists::Node::Cons(m, rest) => {
          let ProofDeserialize::BatchMessage::Mk(args, mult) = m;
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

  fn assert_same_limbs(a: Lists::List<UInt64::U64>, b: Lists::List<UInt64::U64>) -> Field {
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

  fn assert_same_claims(a: Lists::List<Lists::List<UInt64::U64>>, b: Lists::List<Lists::List<UInt64::U64>>) -> Field {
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

  fn assert_same_cap(a: ProofDeserialize::MerkleCap, b: ProofDeserialize::MerkleCap) -> Field {
      match (*(a)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(b));
          1 } ,
        Lists::Node::Cons(d, ra) => {
          let Lists::Node::Cons(e, rb) = (*(b));
          let x = (*(d));
          let y = (*(e));
          assert_eq!(UInt64::eq(x[0], y[0]), 1);
          assert_eq!(UInt64::eq(x[1], y[1]), 1);
          assert_eq!(UInt64::eq(x[2], y[2]), 1);
          assert_eq!(UInt64::eq(x[3], y[3]), 1);
          assert_same_cap(ra, rb) } ,
      }
    }

  fn last_acc(accs: Lists::List<ProofDeserialize::Ext>) -> ProofDeserialize::Ext {
      let Lists::Node::Cons(e, rest) = (*(accs));
      match (*(rest)) {
        Lists::Node::Nil => {  e } ,
        _ => {  last_acc(rest) } ,
      }
    }

  fn messages_acc(acc: ProofDeserialize::Ext, ms: Lists::List<ProofDeserialize::BatchMessage>, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(ms)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(m, rest) => {
          let ProofDeserialize::BatchMessage::Mk(args, mult) = m;
          let msg = Pcs::eg3_add(lch, fingerprint_vals(fch, args));
          let term = Pcs::eg3_mul(Pcs::eg3_inv_nonzero(msg), [Goldilocks::gl_val(mult), 0, 0]);
          messages_acc(Pcs::eg3_add(acc, term), rest, lch, fch) } ,
      }
    }

  fn log_degree_ok(ld: UInt8::U8) -> Field {
      match UInt8::to_field(ld) {
        0 => {  1 } , 1 => {  1 } , 2 => {  1 } , 3 => {  1 } , 4 => {  1 } , 5 => {  1 } , 6 => {  1 } , 7 => {  1 } , 8 => {  1 } ,
        9 => {  1 } , 10 => {  1 } , 11 => {  1 } , 12 => {  1 } , 13 => {  1 } , 14 => {  1 } , 15 => {  1 } , 16 => {  1 } ,
        17 => {  1 } , 18 => {  1 } , 19 => {  1 } , 20 => {  1 } , 21 => {  1 } , 22 => {  1 } , 23 => {  1 } , 24 => {  1 } ,
        25 => {  1 } , 26 => {  1 } , 27 => {  1 } , 28 => {  1 } , 29 => {  1 } , 30 => {  1 } , 31 => {  1 } , 32 => {  1 } ,
        _ => {  0 } ,
      }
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

  fn assert_shard_count_ok(k: Field) -> Field {
      assert_eq!(Fields::is_zero(k), 0);
      let b = Goldilocks::gl_to_bytes(k);
      assert_eq!(UInt8::to_field(b[3]) + UInt8::to_field(b[4]) + UInt8::to_field(b[5]) + UInt8::to_field(b[6]) + UInt8::to_field(b[7]), 0);
      let hi = UInt8::to_field(b[2]);
      assert_eq!(hi * (hi - 1), 0);
      assert_eq!(hi * (UInt8::to_field(b[0]) + UInt8::to_field(b[1])), 0);
      1
    }

  -- `x <= ROUND_BUDGET = floor(3 p^3 / 2^130)`: a round of `x` points is within
  -- the per-query budget (`Ix.Cert.MultiStark.securityOk_iff`).
  fn budget_le(x: UInt64::U64) -> Field {
      let budget = [UInt8::BYTE_4, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_192,
                    UInt8::BYTE_253, UInt8::BYTE_255, UInt8::BYTE_255, UInt8::BYTE_191];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  fn checked_mul(a: UInt64::U64, b: UInt64::U64) -> (UInt64::U64, Field) {
      let (lo, hi) = UInt64::mul(a, b);
      (lo, UInt64::is_zero(hi))
    }

  fn checked_add(a: UInt64::U64, b: UInt64::U64) -> (UInt64::U64, Field) {
      let (s, carry) = UInt64::add(a, b);
      (s, 1 - UInt8::to_field(carry))
    }

  fn lookups_total(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(_nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          Lists::length(lks) + lookups_total(rest) } ,
      }
    }

  fn field_max(a: Field, b: Field) -> Field {
      a + UInt32::less_than_fields(a, b) * (b - a)
    }

  fn lookup_args_max(lks: Lists::List<SystemDeserialize::SysLookup>, acc: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(_m, args) = lk;
          lookup_args_max(rest, field_max(acc, Lists::length(args))) } ,
      }
    }

  fn message_len_max(circuits: Lists::List<SystemDeserialize::SysCircuit>, acc: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(_nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          message_len_max(rest, lookup_args_max(lks, acc)) } ,
      }
    }

  -- `x <= floor(ROUND_BUDGET / 10) = 1383505804561848730`, the row budget of
  -- binary pinned keys (`L = 5`, `C(5, 2) = 10`, `Ix.Cert.MultiStark.rowsBudget`).
  fn rows_budget_le(x: UInt64::U64) -> Field {
      let budget = [UInt8::BYTE_154, UInt8::BYTE_153, UInt8::BYTE_153, UInt8::BYTE_249,
                    UInt8::BYTE_50, UInt8::BYTE_51, UInt8::BYTE_51, UInt8::BYTE_19];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  -- `x <= floor(ROUND_BUDGET / 28) = 494109215914945975`, the row budget of
  -- `Preset.balanced` pinned keys (`L = 8`, `C(8, 2) = 28`).
  fn rows_budget_le_8(x: UInt64::U64) -> Field {
      let budget = [UInt8::BYTE_183, UInt8::BYTE_109, UInt8::BYTE_219, UInt8::BYTE_198,
                    UInt8::BYTE_182, UInt8::BYTE_109, UInt8::BYTE_219, UInt8::BYTE_6];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  -- `x <= floor(ROUND_BUDGET / 45) = 307445734347077495`, the row budget of
  -- `Preset.ultraZk` pinned keys (`L = 10`, `C(10, 2) = 45`).
  fn rows_budget_le_10(x: UInt64::U64) -> Field {
      let budget = [UInt8::BYTE_119, UInt8::BYTE_119, UInt8::BYTE_119, UInt8::BYTE_55,
                    UInt8::BYTE_68, UInt8::BYTE_68, UInt8::BYTE_68, UInt8::BYTE_4];
      let (_d, borrow) = UInt64::sub_with_borrow(budget, x);
      1 - borrow
    }

  -- Preset-specific pinned row budget:
  -- * `lb = 2` (`Preset.binary`, `L = 5`, `C(5, 2) = 10`),
  -- * `lb = 4, nq = 58` (`Preset.balanced`, `L = 8`, `C(8, 2) = 28`),
  -- * `lb = 4, nq = 55` (`Preset.ultraZk`, `L = 10`, `C(10, 2) = 45`),
  -- failing closed (`0`) on any other `(lb, nq)`.
  fn rows_budget_le_preset(x: UInt64::U64, lb: Field, nq: Field) -> Field {
      match lb {
        2 => {  rows_budget_le(x) } ,
        4 => {
          match nq {
            58 => {  rows_budget_le_8(x) } ,
            55 => {  rows_budget_le_10(x) } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }

  -- The row sums of one shard added to `(rows, lrows)`: `2^ld` and
  -- `2^ld * lookups` for every active circuit, in checked `u64` sums (the
  -- flag is `0` on an overflow). Each term is below `2^32 * 2^24` (`ld <= 32`
  -- and fewer than `2^24` lookups, checked by `assert_batch_bounds`), so it is
  -- exact in the field; `UInt64::from_field` of it is the term or the term
  -- plus `p`, never less, so a forged word only raises the sums.
  fn shard_budget_rows(circuits: Lists::List<SystemDeserialize::SysCircuit>, active: Lists::List<Field>,
        lds: Lists::List<UInt8::U8>, rows: UInt64::U64, lrows: UInt64::U64) -> (UInt64::U64, UInt64::U64, Field) {
      match (*(circuits)) {
        Lists::Node::Nil => {  (rows, lrows, 1) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(_nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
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

  fn batch_budget_rows(circuits: Lists::List<SystemDeserialize::SysCircuit>,
        headers: Lists::List<ProofDeserialize::ShardHeader>, rows: UInt64::U64,
        lrows: UInt64::U64) -> (UInt64::U64, UInt64::U64, Field) {
      match (*(headers)) {
        Lists::Node::Nil => {  (rows, lrows, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserialize::ShardHeader::Mk(active, _cap, lds, _claims) = h;
          let (r, l, ok) = shard_budget_rows(circuits, active, lds, rows, lrows);
          let (r2, l2, ok2) = batch_budget_rows(circuits, rest, r, l);
          (r2, l2, ok * ok2) } ,
      }
    }

  -- The row budgets of the key (`Ix.Cert.MultiStark.aiurBoundsOf`,
  -- `stark_key::admission`), after `assert_batch_bounds`. Under pinning, over
  -- the pairs (shard, active circuit) of the headers, `rows = sum 2^ld` and
  -- `lrows = sum 2^ld * lookups` must satisfy `rows <= floor(ROUND_BUDGET / 10)`
  -- and `(lrows + 2^16 + 2^17) * 2 * len <= ROUND_BUDGET`, `len` the longest
  -- message (at least `3`) and `2^16 + 2^17` the claims of `2^16` shards and the
  -- closure messages. The second is `lrows <= floor(ROUND_BUDGET / (2 len)) -
  -- (2^16 + 2^17)` without a division (`Ix.Cert.MultiStark.circuitBudgetOk_iff`).
  -- The sums are checked `u64` sums and the products checked `u64` products;
  -- both budgets are below `2^64`, so an overflow is over the budget. Without
  -- pinning see `assert_unpinned_shards`.
  fn assert_row_budget(sys: SystemDeserialize::Sys, headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      let SystemDeserialize::Sys::Mk(params, _tlimbs, circuits, _commit, _prep_indices) = sys;
      let SystemDeserialize::SysParams::Mk(lb, _ch, _lf, _la, nq, _cp, _qp, pinning) = params;
      match pinning {
        0 => {
          match Fields::is_zero(Lists::length(headers) - 1) {
            1 => {  1 } ,
            _ => {  assert_unpinned_shards(params, circuits) } ,
          } } ,
        1 => {
          let len = message_len_max(circuits, 3);
          let z64 = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
          let (rows, lrows, ok) = batch_budget_rows(circuits, headers, z64, z64);
          let (items, ok_a) = checked_add(lrows, UInt64::from_field(196608));
          let (gamma, ok_b) = checked_mul(items, UInt64::from_field(2 * len));
          assert_eq!(ok * ok_a * ok_b * rows_budget_le_preset(rows, lb, nq) * budget_le(gamma), 1,
            "batch: over the key's row budget");
          1 } ,
      }
    }

  -- A batch of several shards under a key without stage-1 pinning. A batch of
  -- one shard needs nothing more (`soundness_verifyBatchTensorPrunedSpongeJ1_v6_569`);
  -- with several, the shards' transcripts fork after `β`, `γ` and each shard
  -- may follow any codeword close to its stage-1 matrices, so the key must
  -- reach unique decoding: `ud_millibits(log_blowup) * num_queries +
  -- 1000 * query_pow_bits >= 128000` (`stark_key::security`). The key's lookup
  -- rounds must also hold at `2^16` shards with `L = 1` (`Admissible.numericOk`):
  -- `2 * (2^16 * a + 2^17)` and `2 * (2^16 * a + 2^17) * len` points,
  -- `a = 1 + 2^maxLogDegree * lookups`.
  fn assert_unpinned_shards(params: SystemDeserialize::SysParams,
        circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
      let SystemDeserialize::SysParams::Mk(log_blowup, _ch, _lf, _la, num_queries, _cp, query_pow_bits, _pinning) = params;
      let ud_millibits = match log_blowup {
        1 => {  415 } ,
        2 => {  678 } ,
        3 => {  830 } ,
        4 => {  912 } ,
      };
      assert_eq!(UInt32::less_than_fields(127999, ud_millibits * num_queries + 1000 * query_pow_bits), 1,
        "batch: several shards without stage-1 pinning need 128-bit unique-decoding query soundness");
      let len = message_len_max(circuits, 3);
      let rows = match log_blowup {
        1 => {  2147483648 } ,
        2 => {  1073741824 } ,
        3 => {  536870912 } ,
        4 => {  268435456 } ,
      };
      let (per_shard, ok_a) = checked_mul(UInt64::from_field(rows),
        UInt64::from_field(lookups_total(circuits)));
      let (a, ok_b) = checked_add(per_shard, UInt64::ONE);
      let (shard_items, ok_c) = checked_mul(UInt64::from_field(65536), a);
      let (items, ok_d) = checked_add(shard_items, UInt64::from_field(131072));
      let (beta, ok_e) = checked_mul(items, UInt64::from_field(2));
      let (gamma, ok_f) = checked_mul(beta, UInt64::from_field(len));
      assert_eq!(ok_a * ok_b * ok_c * ok_d * ok_e * ok_f * budget_le(beta) * budget_le(gamma), 1,
        "batch: the key's lookup rounds exceed the budget at 2^16 shards");
      1
    }

  -- `n <= 2^39` for a canonical `n`.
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

  fn node_const_opt(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field) -> (Field, Field) {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Const(c) => {  (1, c) } ,
        _ => {  (0, 0) } ,
      }
    }

  fn lookup_memseg_width(nodes: Lists::List<SystemDeserialize::SysNode>, lk: SystemDeserialize::SysLookup) -> (Field, Field) {
      let SystemDeserialize::SysLookup::Mk(_mid, args) = lk;
      match (*(args)) {
        Lists::Node::Cons(a0, r1) => {
          match (*(r1)) {
            Lists::Node::Cons(a1, r2) => {
              match (*(r2)) {
                Lists::Node::Cons(_a2, r3) => {
                  match (*(r3)) {
                    Lists::Node::Nil => {
                      let (is_c0, c0) = node_const_opt(nodes, a0);
                      let (is_c1, w) = node_const_opt(nodes, a1);
                      let ok = is_c0 * is_c1 * Fields::is_zero(c0 - 16);
                      (ok, ok * w) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
        _ => {  (0, 0) } ,
      }
    }

  fn circuit_memseg_width(nodes: Lists::List<SystemDeserialize::SysNode>, lks: Lists::List<SystemDeserialize::SysLookup>) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (0, 0) } ,
        Lists::Node::Cons(lk, rest) => {
          let (found, w) = lookup_memseg_width(nodes, lk);
          match found {
            1 => {  (1, w) } ,
            _ => {  circuit_memseg_width(nodes, rest) } ,
          } } ,
      }
    }

  fn node_is_main_cur(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Var(src, off, _idx) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off) } ,
        _ => {  0 } ,
      }
    }

  fn node_is_neg_main_cur(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Neg(inner) => {  node_is_main_cur(nodes, inner) } ,
        _ => {  0 } ,
      }
    }

  -- True (1) iff `lk` is a lane-level receive pull (`CALL = 1` or unsegmented `ROM = 2`):
  -- multiplicity is `Neg(Var(Main, Current, _))` and `args[0]` is `Const(1)` or `Const(2)`.
  fn lookup_is_call_pull(nodes: Lists::List<SystemDeserialize::SysNode>, lk: SystemDeserialize::SysLookup) -> Field {
      let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
      match (*(args)) {
        Lists::Node::Cons(a0, _rest) => {
          let (is_c0, c0) = node_const_opt(nodes, a0);
          let mult_ok = node_is_neg_main_cur(nodes, mid);
          let is_lane_ch = Fields::is_zero(c0 - 1) + Fields::is_zero(c0 - 2);
          mult_ok * is_c0 * is_lane_ch } ,
        _ => {  0 } ,
      }
    }

  fn circuit_call_pulls(nodes: Lists::List<SystemDeserialize::SysNode>, lks: Lists::List<SystemDeserialize::SysLookup>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          lookup_is_call_pull(nodes, lk) + circuit_call_pulls(nodes, rest) } ,
      }
    }

  -- Logical row weight from `CALL`-channel receive pulls (`S7-01` + `S7-02`):
  -- `0 => 1`, `1..=16 => pulls`, `> 16 => 0` (rejected fail-closed by caller).
  fn call_pull_weight(pulls: Field) -> Field {
      match pulls {
        0 => {  1 } , 1 => {  1 } , 2 => {  2 } , 3 => {  3 } , 4 => {  4 } ,
        5 => {  5 } , 6 => {  6 } , 7 => {  7 } , 8 => {  8 } ,
        9 => {  9 } , 10 => {  10 } , 11 => {  11 } , 12 => {  12 } ,
        13 => {  13 } , 14 => {  14 } , 15 => {  15 } , 16 => {  16 } ,
        _ => {  0 } ,
      }
    }

  -- Extract `(1, w)` if `lk` is an unsegmented `ROM = 2` receive pull
  -- (`Neg(_)` or `Sub(Const(0), _)` multiplicity, `args = [Const(2), Const(w), ...]`,
  -- `args.len == w + 3`), else `(0, 0)`.
  fn lookup_rom_pull_width(nodes: Lists::List<SystemDeserialize::SysNode>, lk: SystemDeserialize::SysLookup) -> (Field, Field) {
      let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
      let is_neg = match Lists::lookup(nodes, mid) {
        SystemDeserialize::SysNode::Neg(_a) => {  1 } ,
        SystemDeserialize::SysNode::Sub(z, _b) => {
          let (is_c, c) = node_const_opt(nodes, z);
          is_c * Fields::is_zero(c) } ,
        _ => {  0 } ,
      };
      match is_neg {
        0 => {  (0, 0) } ,
        _ => {
          match (*(args)) {
            Lists::Node::Cons(a0, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(a1, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(_a2, r3) => {
                      let (is_c0, c0) = node_const_opt(nodes, a0);
                      let (is_c1, w) = node_const_opt(nodes, a1);
                      let len = 3 + Lists::length(r3);
                      let ok = is_c0 * is_c1 * Fields::is_zero(c0 - 2) * Fields::is_zero(w + 3 - len);
                      (ok, ok * w) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                _ => {  (0, 0) } ,
              } } ,
            _ => {  (0, 0) } ,
          } } ,
      }
    }

  fn circuit_unseg_rom_width_rest(nodes: Lists::List<SystemDeserialize::SysNode>,
        lks: Lists::List<SystemDeserialize::SysLookup>, w: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(lk, rest) => {
          let (ok, w1) = lookup_rom_pull_width(nodes, lk);
          match ok * Fields::is_zero(w1 - w) {
            1 => {  circuit_unseg_rom_width_rest(nodes, rest, w) } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn circuit_unseg_rom_width(nodes: Lists::List<SystemDeserialize::SysNode>,
        lks: Lists::List<SystemDeserialize::SysLookup>) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (0, 0) } ,
        Lists::Node::Cons(lk, rest) => {
          let (ok, w) = lookup_rom_pull_width(nodes, lk);
          match ok {
            1 => {
              let all_ok = circuit_unseg_rom_width_rest(nodes, rest, w);
              (all_ok, all_ok * w) } ,
            _ => {  (0, 0) } ,
          } } ,
      }
    }

  fn circuit_row_weights(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, _nc, _zeros, _md, lks, _k, mw, _pw, ph, _s2w) = circ;
          let (found, w) = circuit_memseg_width(nodes, lks);
          let wt = match found {
            0 => {
              match ph {
                0 => {
                  let pulls = circuit_call_pulls(nodes, lks);
                  let w_fn = call_pull_weight(pulls);
                  assert_eq!(Fields::is_zero(w_fn), 0, "vk: circuit exceeds max vectorization lanes (16)");
                  let (found_rom, w_rom) = circuit_unseg_rom_width(nodes, lks);
                  match found_rom {
                    1 => {
                      let k = rom_lanes_of(w_rom);
                      match Fields::is_zero(mw - (1 + k * (w_rom + 2))) {
                        1 => {  field_max(k, w_fn) } ,
                        _ => {  w_fn } ,
                      } } ,
                    _ => {  w_fn } ,
                  } } ,
                _ => {  1 } ,
              } } ,
            _ => {
              let k = rom_lanes_of(w);
              match Fields::is_zero(mw - (1 + k * (w + 2))) {
                1 => {  k } ,
                _ => {  1 } ,
              } } ,
          };
          (&(Lists::Node::Cons(wt, circuit_row_weights(rest)))) } ,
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

  fn system_rom_widths(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
          let (found, w) = circuit_memseg_width(nodes, lks);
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
  fn batch_rows(weights: Lists::List<Field>, headers: Lists::List<ProofDeserialize::ShardHeader>, acc: Field) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserialize::ShardHeader::Mk(active, _cap, lds, _claims) = h;
          let rows = acc + shard_rows(weights, active, lds);
          assert_eq!(at_most_row_bound(rows), 1);
          batch_rows(weights, rest, rows) } ,
      }
    }

  -- Every circuit has fewer than 2^24 lookups (already bounded by u16 lcount in read_sys_circuit).
  fn lookups_ok(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(_nodes, _node_count, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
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
  fn assert_batch_bounds(sys: SystemDeserialize::Sys, headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      let SystemDeserialize::Sys::Mk(_params, _tlimbs, circuits, _commit, _prep_indices) = sys;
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

  fn assert_closure_pairs_n(ms: Lists::List<ProofDeserialize::BatchMessage>, prev_w: Field, prev_b: Field, count: Field) -> Field {
      match (*(ms)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(pull, rest1) => {
          assert_eq!(UInt32::less_than_fields(count, 65536), 1);
          let Lists::Node::Cons(push, rest) = (*(rest1));
          let ProofDeserialize::BatchMessage::Mk(pargs, pmult) = pull;
          let ProofDeserialize::BatchMessage::Mk(qargs, qmult) = push;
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

  fn assert_closure_pairs(ms: Lists::List<ProofDeserialize::BatchMessage>, prev_w: Field, prev_b: Field) -> Field {
      assert_closure_pairs_n(ms, prev_w, prev_b, 0)
    }

  fn assert_closure_widths_loop(ms: Lists::List<ProofDeserialize::BatchMessage>, rom_widths: Lists::List<Field>, pairs: Field) -> Field {
      match (*(ms)) {
        Lists::Node::Nil => {  pairs } ,
        Lists::Node::Cons(pull, rest1) => {
          let Lists::Node::Cons(_push, rest) = (*(rest1));
          let ProofDeserialize::BatchMessage::Mk(pargs, _pmult) = pull;
          let (_pc, pw, _pa) = three_limbs(pargs);
          assert_eq!(field_in_list(rom_widths, Goldilocks::gl_val(pw)), 1);
          assert_closure_widths_loop(rest, rom_widths, pairs + 1) } ,
      }
    }

  fn assert_closure_widths_ok(circuits: Lists::List<SystemDeserialize::SysCircuit>,
        headers: Lists::List<ProofDeserialize::ShardHeader>,
        ms: Lists::List<ProofDeserialize::BatchMessage>) -> Field {
      let rom_widths = system_rom_widths(circuits);
      let pairs = assert_closure_widths_loop(ms, rom_widths, 0);
      let max_pairs = Lists::length(headers) * Lists::length(rom_widths);
      assert_eq!(UInt32::less_than_fields(pairs, max_pairs + 1), 1);
      1
    }

  -- True (1) iff `nodes[id]` is a negated multiplicity expression: either `Neg(_)`
  -- or `Sub(z, _)` where `nodes[z] = Const(0)`.
  fn node_is_neg_mult(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Neg(_a) => {  1 } ,
        SystemDeserialize::SysNode::Sub(z, _b) => {
          let (is_c, c) = node_const_opt(nodes, z);
          is_c * Fields::is_zero(c) } ,
        _ => {  0 } ,
      }
    }

  -- True (1) iff `lk` is an unsegmented `ROM = 2` receive pull: negated multiplicity,
  -- `args.len >= 3`, `args[0] = Const(2)`, `args[1] = Const(w)`, and `w + 3 == args.len`.
  fn lookup_is_rom_pull(nodes: Lists::List<SystemDeserialize::SysNode>, lk: SystemDeserialize::SysLookup) -> Field {
      let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
      match node_is_neg_mult(nodes, mid) {
        0 => {  0 } ,
        _ => {
          match (*(args)) {
            Lists::Node::Cons(a0, r1) => {
              match (*(r1)) {
                Lists::Node::Cons(a1, r2) => {
                  match (*(r2)) {
                    Lists::Node::Cons(_a2, r3) => {
                      let (is_c0, c0) = node_const_opt(nodes, a0);
                      let (is_c1, w) = node_const_opt(nodes, a1);
                      let len = 3 + Lists::length(r3);
                      is_c0 * is_c1 * Fields::is_zero(c0 - 2) * Fields::is_zero(w + 3 - len) } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
      }
    }

  fn circuit_has_rom_pull(nodes: Lists::List<SystemDeserialize::SysNode>, lks: Lists::List<SystemDeserialize::SysLookup>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          match lookup_is_rom_pull(nodes, lk) {
            1 => {  1 } ,
            _ => {  circuit_has_rom_pull(nodes, rest) } ,
          } } ,
      }
    }

  -- True (1) iff the DAG rooted at `nodes[id]` transitively references any `Main` column (`src == 1`).
  fn node_refs_main(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Var(src, _off, _idx) => {  Fields::is_zero(src - 1) } ,
        SystemDeserialize::SysNode::Add(a, b) => {
          match node_refs_main(nodes, a) {
            1 => {  1 } ,
            _ => {  node_refs_main(nodes, b) } ,
          } } ,
        SystemDeserialize::SysNode::Sub(a, b) => {
          match node_refs_main(nodes, a) {
            1 => {  1 } ,
            _ => {  node_refs_main(nodes, b) } ,
          } } ,
        SystemDeserialize::SysNode::Mul(a, b) => {
          match node_refs_main(nodes, a) {
            1 => {  1 } ,
            _ => {  node_refs_main(nodes, b) } ,
          } } ,
        SystemDeserialize::SysNode::Neg(a) => {  node_refs_main(nodes, a) } ,
        _ => {  0 } ,
      }
    }

  fn args_ref_main(nodes: Lists::List<SystemDeserialize::SysNode>, args: Lists::List<Field>) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(a, rest) => {
          match node_refs_main(nodes, a) {
            1 => {  1 } ,
            _ => {  args_ref_main(nodes, rest) } ,
          } } ,
      }
    }

  fn lookups_ref_main_arg(nodes: Lists::List<SystemDeserialize::SysNode>, lks: Lists::List<SystemDeserialize::SysLookup>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(_mid, args) = lk;
          match args_ref_main(nodes, args) {
            1 => {  1 } ,
            _ => {  lookups_ref_main_arg(nodes, rest) } ,
          } } ,
      }
    }

  -- True (1) iff `circ` is an unsegmented ROM / witness-valued fixed-address circuit
  -- (sound only for 1 shard), matching `Pinned.keyCircuitHasUnsegmentedRomPull`:
  -- no `MEMSEG = 16` boundary lookup, and EITHER an explicit `ROM = 2` receive pull
  -- OR `preprocessed_height > 0` with a lookup whose `args` transitively reference a `Main` column.
  fn circuit_has_unsegmented_rom(circ: SystemDeserialize::SysCircuit) -> Field {
      let SystemDeserialize::SysCircuit::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, ph, _s2w) = circ;
      let (has_memseg, _w) = circuit_memseg_width(nodes, lks);
      match has_memseg {
        1 => {  0 } ,
        _ => {
          match circuit_has_rom_pull(nodes, lks) {
            1 => {  1 } ,
            _ => {
              match ph {
                0 => {  0 } ,
                _ => {  lookups_ref_main_arg(nodes, lks) } ,
              } } ,
          } } ,
      }
    }

  fn sys_has_unsegmented_rom(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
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
  fn assert_unsegmented_rom_shards_ok(circuits: Lists::List<SystemDeserialize::SysCircuit>,
        headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      match Fields::is_zero(Lists::length(headers) - 1) {
        1 => {  1 } ,
        _ => {
          assert_eq!(sys_has_unsegmented_rom(circuits), 0,
            "batch: multi-shard batch not allowed for unsegmented ROM circuit");
          1 } ,
      }
    }

  fn assert_u64s_zero(ws: Lists::List<UInt64::U64>) -> Field {
      match (*(ws)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(w, rest) => {
          UInt64::is_zero(w) * assert_u64s_zero(rest) } ,
      }
    }

  inline fn sys_pinning(sys: SystemDeserialize::Sys) -> Field {
      let SystemDeserialize::Sys::Mk(params, _tlimbs, _circuits, _commit, _prep_indices) = sys;
      let SystemDeserialize::SysParams::Mk(_lb, _ch, _lf, _la, _nq, _cp, _qp, pinning) = params;
      pinning
    }

  -- The number of values claimed at `z₀` for an active circuit: its fixed
  -- width if it has a fixed trace, then its main width.
  fn pinned_width(circ: SystemDeserialize::SysCircuit, prep: SystemDeserialize::OptIdx) -> Field {
      let SystemDeserialize::SysCircuit::Mk(_nodes, _nc, _zeros, _md, _lks, _k, mw, pw, _ph, _s2w) = circ;
      match prep {
        SystemDeserialize::OptIdx::NoIdx => {  mw } ,
        SystemDeserialize::OptIdx::SomeIdx(_j) => {  pw + mw } ,
      }
    }

  -- One shard's claimed values at `z₀` have one row per active circuit, in
  -- active order, of `pinned_width` values (`pinsOk`).
  fn shard_pins_ok(circuits: Lists::List<SystemDeserialize::SysCircuit>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        active: Lists::List<Field>, pins: Lists::List<Lists::List<ProofDeserialize::Ext>>) -> Field {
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
                "pinning: claimed values at z0 do not match the circuit");
              shard_pins_ok(crest, prest, arest, rows) } ,
          } } ,
      }
    }

  fn pins_ok(circuits: Lists::List<SystemDeserialize::SysCircuit>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        headers: Lists::List<ProofDeserialize::ShardHeader>, pinned: ProofDeserialize::OpenedRound) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pinned));
          1 } ,
        Lists::Node::Cons(h, hrest) => {
          let &Lists::Node::Cons(pins, prest) = pinned;
          let ProofDeserialize::ShardHeader::Mk(active, _cap, _lds, _claims) = h;
          assert_eq!(shard_pins_ok(circuits, prep_indices, active, pins), 1);
          pins_ok(circuits, prep_indices, hrest, prest) } ,
      }
    }

  -- The values at `z₀` of the main matrices (one row per active circuit) and
  -- of the fixed matrices (one row per active circuit with a fixed trace),
  -- split off the claimed rows `fixed ‖ main`.
  fn split_pins(acirc: Lists::List<SystemDeserialize::SysCircuit>, aprep: Lists::List<SystemDeserialize::OptIdx>,
        pins: Lists::List<Lists::List<ProofDeserialize::Ext>>)
        -> (Lists::List<Lists::List<ProofDeserialize::Ext>>, Lists::List<Lists::List<ProofDeserialize::Ext>>) {
      match (*(acirc)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(circ, crest) => {
          let &Lists::Node::Cons(prep, prest) = aprep;
          let &Lists::Node::Cons(row, rows) = pins;
          let (mains, fixeds) = split_pins(crest, prest, rows);
          let SystemDeserialize::SysCircuit::Mk(_nodes, _nc, _zeros, _md, _lks, _k, _mw, pw, _ph, _s2w) = circ;
          match prep {
            SystemDeserialize::OptIdx::NoIdx => {
              ((&(Lists::Node::Cons(row, mains))), fixeds) } ,
            SystemDeserialize::OptIdx::SomeIdx(_j) => {
              ((&(Lists::Node::Cons(Lists::drop(row, pw), mains))),
               (&(Lists::Node::Cons(Pcs::take_ext_list(row, pw), fixeds)))) } ,
          } } ,
      }
    }

  fn ext_is_one(e: ProofDeserialize::Ext) -> Field {
      Pcs::eg3_eq(e, [1, 0, 0])
    }

  -- `z₀` is usable for a shard (`pinningPointOk`): not zero, and for every
  -- distinct log trace height `k` (in `lds`, descending), outside the trace
  -- domain (`z₀^(2^k) ≠ 1`) and outside the committed coset of
  -- `2^(k + log_blowup)` points with shift 7 (`(z₀/7)^(2^(k + log_blowup)) ≠ 1`;
  -- `2635249152773512046` is `7⁻¹` in Goldilocks).
  fn pinning_heights_ok(z0: ProofDeserialize::Ext, lds: Lists::List<Field>, log_blowup: Field) -> Field {
      match (*(lds)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(k, rest) => {
          assert_eq!(ext_is_one(ext_exp_pow2(z0, k)), 0,
            "pinning: z0 lies on a trace domain");
          let unshifted = Pcs::eg3_mul(z0, [2635249152773512046, 0, 0]);
          assert_eq!(ext_is_one(ext_exp_pow2(unshifted, k + log_blowup)), 0,
            "pinning: z0 lies on a committed coset");
          pinning_heights_ok(z0, rest, log_blowup) } ,
      }
    }

  inline fn pinning_point_ok(z0: ProofDeserialize::Ext, log_degrees: Lists::List<UInt8::U8>, log_blowup: Field) -> Field {
      assert_eq!(ext_is_zero(z0), 0, "pinning: z0 is zero");
      pinning_heights_ok(z0, Pcs::collect_heights_desc(log_degrees, 0, (&(Lists::Node::Nil))), log_blowup)
    }

  fn verify_shard(sys: SystemDeserialize::Sys, header: ProofDeserialize::ShardHeader, shard: Field, proof: ProofDeserialize::Proof,
        input: Bytes::Stream, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext,
        z0: ProofDeserialize::Ext, pins: Lists::List<Lists::List<ProofDeserialize::Ext>>) -> ProofDeserialize::Ext {
      let SystemDeserialize::Sys::Mk(params, _tlimbs, circuits, commit, prep_indices) = sys;
      let SystemDeserialize::SysParams::Mk(log_blowup, cap_height, log_final_poly_len,
                       max_log_arity, num_queries, commit_pow_bits,
                       query_pow_bits, pinning) = params;
      assert_eq!(cap_height, 0);
      assert_eq!(UInt32::less_than_fields(0, log_blowup), 1,
        "vk: log_blowup must be >= 1");
      assert_eq!(UInt32::less_than_fields(log_blowup, 5), 1,
        "vk: log_blowup must be <= 4");
      assert_eq!(UInt32::less_than_fields(0, num_queries), 1,
        "vk: num_queries must be >= 1");
      assert_eq!(UInt32::less_than_fields(commit_pow_bits, 33), 1,
        "vk: commit_pow_bits exceeds 32");
      assert_eq!(UInt32::less_than_fields(query_pow_bits, 33), 1,
        "vk: query_pow_bits exceeds 32");
      assert_eq!(UInt32::less_than_fields(219, log_blowup * num_queries + query_pow_bits), 1,
        "vk: security bits below floor 220");
      let ud_millibits = match log_blowup {
        1 => {  415 } ,
        2 => {  678 } ,
        3 => {  830 } ,
        4 => {  912 } ,
      };
      assert_eq!(UInt32::less_than_fields(79999, ud_millibits * num_queries + 1000 * query_pow_bits), 1,
        "vk: provable UD query soundness below 80-bit floor");
      let johnson_millibits = 500 * log_blowup - 45;
      assert_eq!(UInt32::less_than_fields(127999, johnson_millibits * num_queries + 1000 * query_pow_bits), 1,
        "vk: finite-m Johnson query soundness below 128-bit floor");
      -- Admitted presets for outer-hop recursion (strictly `CertiFri.Stark.Preset.pinned`):
      -- (1) inner binary preset (`Preset.binary`, `L = 5`):
      --     lb = 2, lfp = 0, mla = 1, q >= 128, cpow <= 32, qpow = 20;
      -- (2) outer pinned multi-arity presets:
      --     - `Preset.balanced` (`L = 8`): lb = 4, lfp = 8, mla = 3, q = 58, cpow = 0, qpow = 28;
      --     - `Preset.ultraZk` (`L = 10`): lb = 4, lfp = 8, mla = 3, q = 55, cpow = 0, qpow = 30.
      -- Explicitly rejects `Preset.fast` (4, 8, 3, 62, 0, 24) and all off-preset tuples.
      let is_inner =
        Fields::is_zero(log_blowup - 2) *
        Fields::is_zero(log_final_poly_len) *
        Fields::is_zero(max_log_arity - 1) *
        UInt32::less_than_fields(127, num_queries) *
        Fields::is_zero(query_pow_bits - 20);
      let outer_q_ok =
        Fields::is_zero(num_queries - 55) * Fields::is_zero(query_pow_bits - 30) +
        Fields::is_zero(num_queries - 58) * Fields::is_zero(query_pow_bits - 28);
      let is_outer =
        Fields::is_zero(log_blowup - 4) *
        Fields::is_zero(log_final_poly_len - 8) *
        Fields::is_zero(max_log_arity - 3) *
        Fields::is_zero(commit_pow_bits) *
        outer_q_ok;
      assert_eq!(is_inner + is_outer, 1,
        "vk: parameters outside proved inner/outer pinned presets");
      let ProofDeserialize::ShardHeader::Mk(h_active, h_cap, h_lds, h_claims) = header;
      let ProofDeserialize::Proof::Mk(active, commitments, accs, log_degrees, opening,
                   q_opened, prep_opt, stage1, stage2) = proof;
      let ProofDeserialize::FriProof::Mk(_f_commits, commit_pow_witnesses, _f_io, _f_cpo, _f_fp, query_pow_witness) = opening;
      let _cpow_zero_ok = match commit_pow_bits {
        0 => {
          assert_eq!(assert_u64s_zero(commit_pow_witnesses), 1,
            "fri: nonzero commit PoW witness when commit_pow_bits == 0");
          1 } ,
        _ => {  1 } ,
      };
      let _qpow_zero_ok = match query_pow_bits {
        0 => {
          assert_eq!(UInt64::is_zero(query_pow_witness), 1,
            "fri: nonzero query PoW witness when query_pow_bits == 0");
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
      let ProofDeserialize::Commitments::Mk(s1c, s2c, qc) = commitments;
      assert_eq!(assert_same_bits(h_active, active), 1);
      assert_eq!(assert_same_cap(h_cap, s1c), 1);
      assert_eq!(assert_same_u8s(h_lds, log_degrees), 1);
      assert_eq!(assert_log_degrees_ok(log_degrees), 1);
      assert_eq!(count_ones(active), Lists::length(log_degrees));
      let prep_cap = opt_commit_cap(commit);
      let _prep_match = match commit {
        SystemDeserialize::OptCommit::NoCommit => {
          let ProofDeserialize::PreprocessedOpt::NoPreprocessed = prep_opt;
          1 } ,
        SystemDeserialize::OptCommit::SomeCommit(_c) => {
          let ProofDeserialize::PreprocessedOpt::SomePreprocessed(_r) = prep_opt;
          1 } ,
      };
      let (alpha, zeta, post_zeta_input) = Transcript::shard_fiat_shamir(input, shard, s2c, qc, accs);
      assert_eq!(ext_is_zero(zeta), 0);
      let acc0 = claims_acc([0, 0, 0], h_claims, lch, fch);
      let _ood = ood_loop(acirc, aprep, log_degrees, accs, stage1, stage2,
               prep_opt, q_opened, acc0, lch, fch, alpha, zeta);
      let (main_pins, fixed_pins) = match pinning {
        0 => {  ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        1 => {
          assert_eq!(pinning_point_ok(z0, log_degrees, log_blowup), 1);
          split_pins(acirc, aprep, pins) } ,
      };
      assert_eq!(Pcs::pcs_fri_verify(post_zeta_input, stage1, stage2, q_opened, prep_opt, opening,
        s1c, s2c, qc, prep_cap, aprep, log_degrees, zeta,
        num_circuits, log_blowup, log_final_poly_len, max_log_arity, num_queries, commit_pow_bits,
        query_pow_bits, pinning, z0, main_pins, fixed_pins), 1);
      last_acc(accs)
    }

  -- The claimed values at `z₀` of the next shard, and those of the shards
  -- after it; none without pinning.
  fn next_pins(pinned: ProofDeserialize::OpenedRound) -> (Lists::List<Lists::List<ProofDeserialize::Ext>>, ProofDeserialize::OpenedRound) {
      match (*(pinned)) {
        Lists::Node::Nil => {  ((&(Lists::Node::Nil)), pinned) } ,
        Lists::Node::Cons(pins, rest) => {  (pins, rest) } ,
      }
    }

  fn verify_shards(sys: SystemDeserialize::Sys, headers: Lists::List<ProofDeserialize::ShardHeader>, proofs: Lists::List<ProofDeserialize::Proof>,
        pinned: ProofDeserialize::OpenedRound, shard: Field, input: Bytes::Stream, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext,
        z0: ProofDeserialize::Ext, acc: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(proofs));
          acc } ,
        Lists::Node::Cons(h, hrest) => {
          let Lists::Node::Cons(p, prest) = (*(proofs));
          let (pins, pinned_rest) = next_pins(pinned);
          let r = verify_shard(sys, h, shard, p, input, lch, fch, z0, pins);
          verify_shards(sys, hrest, prest, pinned_rest, shard + 1, input, lch, fch, z0, Pcs::eg3_add(acc, r)) } ,
      }
    }

  -- The batch challenges: `z₀` (zero without pinning), `β`, `γ` and the
  -- transcript from which every shard forks. Under pinning the claimed
  -- values at `z₀` must have the layout the headers fix.
  fn batch_challenges(sys: SystemDeserialize::Sys, headers: Lists::List<ProofDeserialize::ShardHeader>,
        messages: Lists::List<ProofDeserialize::BatchMessage>, pinned: ProofDeserialize::OpenedRound)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, Bytes::Stream) {
      let SystemDeserialize::Sys::Mk(_params, tlimbs, circuits, commit, prep_indices) = sys;
      let prep_cap = opt_commit_cap(commit);
      match sys_pinning(sys) {
        0 => {
          let Lists::Node::Nil = (*(pinned));
          let (lch, fch, input) = Transcript::batch_fiat_shamir(tlimbs, prep_cap, headers, messages);
          ([0, 0, 0], lch, fch, input) } ,
        1 => {
          assert_eq!(pins_ok(circuits, prep_indices, headers, pinned), 1);
          Transcript::pinned_fiat_shamir(tlimbs, prep_cap, headers, messages, pinned) } ,
      }
    }

  fn batch_claims(headers: Lists::List<ProofDeserialize::ShardHeader>) -> Lists::List<Lists::List<UInt64::U64>> {
      match (*(headers)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserialize::ShardHeader::Mk(_active, _cap, _lds, claims) = h;
          Lists::concat(claims, batch_claims(rest)) } ,
      }
    }

  fn verify_batch(sys: SystemDeserialize::Sys, batch: ProofDeserialize::Batch) -> Lists::List<Lists::List<UInt64::U64>> {
      let ProofDeserialize::Batch::Mk(headers, messages, proofs, pinned) = batch;
      assert_eq!(assert_shard_count_ok(Lists::length(headers)), 1);
      assert_eq!(assert_batch_bounds(sys, headers), 1);
      assert_eq!(assert_row_budget(sys, headers), 1);
      assert_eq!(Lists::length(proofs), Lists::length(headers));
      assert_eq!(assert_closure_pairs(messages, 0, 0), 1);
      let SystemDeserialize::Sys::Mk(_params, tlimbs, circuits, commit, prep_indices) = sys;
      assert_eq!(assert_closure_widths_ok(circuits, headers, messages), 1);
      assert_eq!(assert_unsegmented_rom_shards_ok(circuits, headers), 1);
      let prep_cap = opt_commit_cap(commit);
      let (z0, lch, fch, input) = match sys_pinning(sys) {
        0 => {
          let Lists::Node::Nil = (*(pinned));
          let (lch, fch, input) = Transcript::batch_fiat_shamir(tlimbs, prep_cap, headers, messages);
          ([0, 0, 0], lch, fch, input) } ,
        1 => {
          assert_eq!(pins_ok(circuits, prep_indices, headers, pinned), 1);
          Transcript::pinned_fiat_shamir(tlimbs, prep_cap, headers, messages, pinned) } ,
      };
      let acc = messages_acc([0, 0, 0], messages, lch, fch);
      let total = verify_shards(sys, headers, proofs, pinned, 0, input, lch, fch, z0, acc);
      assert_eq!(ext_is_zero(total), 1);
      batch_claims(headers)
    }

  inline fn verify_batch_at(sys: SystemDeserialize::Sys, idx: Field, len: Field, claims: Lists::List<Lists::List<UInt64::U64>>) -> Field {
      let (batch, stop) = ProofDeserialize::read_batch(idx, sys_pinning(sys));
      assert_eq!(stop, idx + len);
      let found = verify_batch(sys, batch);
      assert_eq!(assert_same_claims(found, claims), 1);
      1
    }

  inline fn read_claims(stream: Bytes::Stream) -> (Lists::List<Lists::List<UInt64::U64>>, Bytes::Stream) {
      let (n, s) = ProofDeserialize::read_count(stream);
      read_claims_n(s, n)
    }

  fn read_claims_n(stream: Bytes::Stream, n: Field) -> (Lists::List<Lists::List<UInt64::U64>>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (c, s) = read_one_claim(stream);
          let (rest, s2) = read_claims_n(s, n - 1);
          ((&(Lists::Node::Cons(c, rest))), s2) } ,
      }
    }

  inline fn read_one_claim(stream: Bytes::Stream) -> (Lists::List<UInt64::U64>, Bytes::Stream) {
      let (m, s) = ProofDeserialize::read_count(stream);
      read_claim_vals_n(s, m)
    }

  fn read_claim_vals_n(stream: Bytes::Stream, n: Field) -> (Lists::List<UInt64::U64>, Bytes::Stream) {
      match n {
        0 => {  ((&(Lists::Node::Nil)), stream) } ,
        _ => {
          let (x, s) = ProofDeserialize::read_u64(stream);
          assert_eq!(Goldilocks::gl_lt_p(x), 1);
          let (rest, s2) = read_claim_vals_n(s, n - 1);
          ((&(Lists::Node::Cons(x, rest))), s2) } ,
      }
    }
}
⟧

end MultiStark.Source

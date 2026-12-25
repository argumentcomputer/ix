import Aiur.Modules.Frontend

/-! # MultiStark outer-hop module `StarkVerifier` (`StarkVerifierOuterHop`)

Dedicated multi-arity outer-hop multi-stark verifier for Hop 3 / Hop 4 of the
4-hop `<500 KiB` shrinker (`MultiStark.StarkShrinkNarrow`).

Leaves `StarkVerifier.lean` untouched so pinned `ixvm` / `aggregation` keys stay
byte-identical. Enforces:
* the exact CertiFRI-proved pinned parameter presets (`Cryptix.CertiFRI.Stark.Preset.pinned`):
  - inner binary preset (`Preset.binary`, `L = 5`):
    `lb = 2`, `lfp = 0`, `mla = 1`, `q >= 128`, `cpow <= 32`, `qpow = 20`,
  - outer pinned multi-arity presets (`Preset.balanced`, `L = 8` and `Preset.ultraZk`, `L = 10`):
    `lb = 4`, `lfp = 8`, `mla = 3`, `cpow = 0`, `(q, qpow) ∈ {(58, 28), (55, 30)}`
    (explicitly rejecting `Preset.fast` `(4, 8, 3, 62, 0, 24)` and all off-preset tuples),
* preset-specific pinned row budgets `floor(ROUND_BUDGET / C(L, 2))` for `L ∈ {5, 8, 10}`,
* the full BoolAnalysis-backed unsegmented-ROM 1-shard gate (`assert_unsegmented_rom_shards_ok`
  / `sys_has_unsegmented_rom`, mirroring `StarkVerifier.lean` and `AdmissionSpec.circuitHasUnsegmentedRomPull`:
  `headers.len == 1` whenever any circuit without a canonical segmented `<ROM:w>` `MEMSEG = 16`
  layout has a witness-valued preprocessed lookup, a forbidden `MEMSEG = 16` lookup, an empty-arg
  lookup, a dynamic non-boolean channel tag, an unbounded multiplicity on `ROM = 2`, or a per-row
  ROM send-bound sum exceeding `2^24`),

dispatching FRI verification to `PcsMultiArity` (`Pcs::pcs_fri_verify` with
`log_final_poly_len` and `max_log_arity`). -/

namespace MultiStark.Source

set_option maxRecDepth 16384 in
def starkVerifierOuterHop : Aiur.Modules.Program Nat := aiur⟦
module StarkVerifier {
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
  fn claims_stats(claims: Lists::List<Lists::List<UInt64::U64>>, count: UInt64::U64, max_len: Field)
        -> (UInt64::U64, Field, Field) {
      match (*(claims)) {
        Lists::Node::Nil => {  (count, max_len, 1) } ,
        Lists::Node::Cons(c, rest) => {
          let (c1, ok1) = checked_add(count, UInt64::ONE);
          let ml1 = field_max(max_len, Lists::length(c));
          let (c2, ml2, ok2) = claims_stats(rest, c1, ml1);
          (c2, ml2, ok1 * ok2) } ,
      }
    }

  fn headers_claims_stats(headers: Lists::List<ProofDeserialize::ShardHeader>, count: UInt64::U64, max_len: Field)
        -> (UInt64::U64, Field, Field) {
      match (*(headers)) {
        Lists::Node::Nil => {  (count, max_len, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserialize::ShardHeader::Mk(_active, _cap, _lds, claims) = h;
          let (c1, ml1, ok1) = claims_stats(claims, count, max_len);
          let (c2, ml2, ok2) = headers_claims_stats(rest, c1, ml1);
          (c2, ml2, ok1 * ok2) } ,
      }
    }

  fn assert_row_budget(sys: SystemDeserialize::Sys, headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      let SystemDeserialize::Sys::Mk(params, _tlimbs, circuits, _commit, _prep_indices) = sys;
      let SystemDeserialize::SysParams::Mk(lb, _ch, _lf, _la, nq, _cp, _qp, pinning) = params;
      let z64 = [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                 UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
      let (total_claims, max_claim_len, ok_c) = headers_claims_stats(headers, z64, 3);
      let len = message_len_max(circuits, 3);
      let eff_len = field_max(len, max_claim_len);
      let claims_bound = SystemDeserialize::u64_max(total_claims, Goldilocks::gl_to_bytes(65536));
      let (fixed_items, ok_fi) = checked_add(claims_bound, Goldilocks::gl_to_bytes(131072));
      let _pin_outer = match lb {
        4 => {
          let list_sz = match nq {
            58 => {  8 } ,
            55 => {  10 } ,
            _ => {  10 } ,
          };
          SystemDeserialize::assert_pinning_ok(circuits, lb, list_sz) } ,
        _ => {  1 } ,
      };
      match pinning {
        0 => {
          let (_rows, lrows, ok) = batch_budget_rows(circuits, headers, z64, z64);
          let (items, ok_a) = checked_add(lrows, fixed_items);
          let (beta, ok_b1) = checked_mul(items, Goldilocks::gl_to_bytes(2));
          let (gamma, ok_b2) = checked_mul(beta, Goldilocks::gl_to_bytes(eff_len));
          assert_eq!(ok_c * ok_fi * ok * ok_a * ok_b1 * ok_b2 * budget_le(beta) * budget_le(gamma), 1,
            "batch: unpinned batch exceeds ROUND_BUDGET");
          match Fields::is_zero(Lists::length(headers) - 1) {
            1 => {  1 } ,
            _ => {  assert_unpinned_shards(params, circuits, total_claims, eff_len) } ,
          } } ,
        1 => {
          let (rows, lrows, ok) = batch_budget_rows(circuits, headers, z64, z64);
          let (items, ok_a) = checked_add(lrows, fixed_items);
          let (beta, ok_b1) = checked_mul(items, Goldilocks::gl_to_bytes(2));
          let (gamma, ok_b2) = checked_mul(beta, Goldilocks::gl_to_bytes(eff_len));
          assert_eq!(ok_c * ok_fi * ok * ok_a * ok_b1 * ok_b2 * rows_budget_le_preset(rows, lb, nq) * budget_le(beta) * budget_le(gamma), 1,
            "batch: over the key's row budget");
          1 } ,
      }
    }

  -- A batch of several shards under a key without stage-1 pinning (`Admissible.numericOk` + Vector C).
  fn assert_unpinned_shards(params: SystemDeserialize::SysParams,
        circuits: Lists::List<SystemDeserialize::SysCircuit>,
        total_claims: UInt64::U64, max_claim_len: Field) -> Field {
      let SystemDeserialize::SysParams::Mk(log_blowup, _ch, _lf, _la, num_queries, _cp, query_pow_bits, _pinning) = params;
      let ud_millibits = match log_blowup {
        1 => {  415 } ,
        2 => {  678 } ,
        3 => {  830 } ,
        4 => {  912 } ,
      };
      assert_eq!(UInt32::less_than_fields(127999, ud_millibits * num_queries + 1000 * query_pow_bits), 1,
        "batch: several shards without stage-1 pinning need 128-bit unique-decoding query soundness");
      let len = field_max(message_len_max(circuits, 3), max_claim_len);
      let rows = match log_blowup {
        1 => {  2147483648 } ,
        2 => {  1073741824 } ,
        3 => {  536870912 } ,
        4 => {  268435456 } ,
      };
      let (per_shard, ok_a) = checked_mul(Goldilocks::gl_to_bytes(rows),
        Goldilocks::gl_to_bytes(lookups_total(circuits)));
      let (shard_items, ok_c) = checked_mul(Goldilocks::gl_to_bytes(65536), per_shard);
      let claims_bound = SystemDeserialize::u64_max(total_claims, Goldilocks::gl_to_bytes(65536));
      let (fixed_items, ok_b) = checked_add(claims_bound, Goldilocks::gl_to_bytes(131072));
      let (items, ok_d) = checked_add(shard_items, fixed_items);
      let (beta, ok_e) = checked_mul(items, Goldilocks::gl_to_bytes(2));
      let (gamma, ok_f) = checked_mul(beta, Goldilocks::gl_to_bytes(len));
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
  fn build_affs(nodes: Lists::List<SystemDeserialize::SysNode>, acc: Lists::List<OptAff>, idx: Field) -> Lists::List<OptAff> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let cur = match nd {
            SystemDeserialize::SysNode::Const(c) => {  OptAff::Some(c, (&(Lists::Node::Nil))) } ,
            SystemDeserialize::SysNode::Var(src, off, col) => {
              match Fields::is_zero(src - 1) * Fields::is_zero(off) {
                1 => {  OptAff::Some(0, (&(Lists::Node::Cons(AffTerm::Mk(col, 1), (&(Lists::Node::Nil)))))) } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserialize::SysNode::Neg(a) => {
              match prior_aff(acc, idx, a) {
                OptAff::Some(ca, ta) => {  OptAff::Some(0 - ca, aff_terms_scale(ta, 0 - 1)) } ,
                _ => {  OptAff::None } ,
              } } ,
            SystemDeserialize::SysNode::Add(a, b) => {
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
            SystemDeserialize::SysNode::Sub(a, b) => {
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
            SystemDeserialize::SysNode::Mul(a, b) => {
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

  fn find_memseg_cand_w(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserialize::SysLookup>) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (0, 0) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(_mid, args) = lk;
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

  fn has_lookup_rom_pull(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserialize::SysLookup>,
        count_col: Field, w: Field, base_col: Field, addr_off: Field, payload_col: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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
  fn has_lookup_memseg(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserialize::SysLookup>,
        is_pull: Field, active_col: Field, w: Field, addr_col: Field, stride: Field, lanes: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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

  fn check_vec_rom_lookups(affs_rev: Lists::List<OptAff>, nc: Field, lks: Lists::List<SystemDeserialize::SysLookup>,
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

  inline fn node_is_main_next_col(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field, exp_col: Field) -> Field {
      match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Var(src, off, col) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - exp_col) } ,
        _ => {  0 } ,
      }
    }

  -- Match `±((MainNext(addr_col) - MainCur(addr_col)) - step)` for canonical ROM stride checks.
  fn node_is_addr_step(nodes: Lists::List<SystemDeserialize::SysNode>,
        affs_rev: Lists::List<OptAff>, nc: Field, id: Field, addr_col: Field, step: Field) -> Field {
      let id2 = match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Neg(inner) => {  inner } ,
        _ => {  id } ,
      };
      match Lists::lookup(nodes, id2) {
        SystemDeserialize::SysNode::Sub(a, b) => {
          -- Case 1: `(MainNext(addr) - MainCur(addr)) - step`
          let c1 = match Lists::lookup(nodes, a) {
            SystemDeserialize::SysNode::Sub(x, y) => {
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

  fn node_is_trans_and_next(nodes: Lists::List<SystemDeserialize::SysNode>, id: Field, act_col: Field) -> Field {
      let id2 = match Lists::lookup(nodes, id) {
        SystemDeserialize::SysNode::Neg(inner) => {  inner } ,
        _ => {  id } ,
      };
      match Lists::lookup(nodes, id2) {
        SystemDeserialize::SysNode::Mul(a, b) => {
          let m1 = match Lists::lookup(nodes, a) {
            SystemDeserialize::SysNode::IsTransition => {
              match Lists::lookup(nodes, b) {
                SystemDeserialize::SysNode::Var(src, off, col) => {
                  Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - act_col) } ,
                SystemDeserialize::SysNode::Neg(inner) => {  node_is_main_next_col(nodes, inner, act_col) } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          };
          match m1 {
            1 => {  1 } ,
            _ => {
              match Lists::lookup(nodes, b) {
                SystemDeserialize::SysNode::IsTransition => {
                  match Lists::lookup(nodes, a) {
                    SystemDeserialize::SysNode::Var(src, off, col) => {
                      Fields::is_zero(src - 1) * Fields::is_zero(off - 1) * Fields::is_zero(col - act_col) } ,
                    SystemDeserialize::SysNode::Neg(inner) => {  node_is_main_next_col(nodes, inner, act_col) } ,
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
  fn has_zero_rom_eq(nodes: Lists::List<SystemDeserialize::SysNode>, affs_rev: Lists::List<OptAff>, nc: Field,
        zeros: Lists::List<Field>, kind: Field, c1: Field, c2: Field, k: Field) -> Field {
      match (*(zeros)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(z, rest) => {
          let z2 = match Lists::lookup(nodes, z) {
            SystemDeserialize::SysNode::Neg(inner) => {  inner } ,
            _ => {  z } ,
          };
          let hit = match Lists::lookup(nodes, z2) {
            SystemDeserialize::SysNode::Mul(a, b) => {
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

  fn check_vec_rom_zeros(nodes: Lists::List<SystemDeserialize::SysNode>, affs_rev: Lists::List<OptAff>, nc: Field,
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
  fn circuit_memseg_width(circ: SystemDeserialize::SysCircuit, affs_rev: Lists::List<OptAff>) -> (Field, Field) {
      let SystemDeserialize::SysCircuit::Mk(nodes, nc, zeros, _md, lks, _k, mw, pw, ph, _s2w) = circ;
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

  fn collect_mul_factors(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
        affs_rev: Lists::List<OptAff>, id: Field, fuel: Field) -> (Field, Field, Lists::List<AffNode>) {
      match prior_aff(affs_rev, nc, id) {
        OptAff::Some(c, ts) => {
          (1, 1, (&(Lists::Node::Cons(AffNode::Mk(c, ts), (&(Lists::Node::Nil)))))) } ,
        _ => {
          match fuel {
            0 => {  (0, 0, (&(Lists::Node::Nil))) } ,
            _ => {
              match Lists::lookup(nodes, id) {
                SystemDeserialize::SysNode::Neg(a) => {
                  collect_mul_factors(nodes, nc, affs_rev, a, fuel - 1) } ,
                SystemDeserialize::SysNode::Mul(a, b) => {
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

  fn scan_zeros_facts(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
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

  fn scan_vbool_lite(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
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

  fn build_bool_facts(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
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

  fn build_bool_facts_lite(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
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
  fn node_nonneg_ub(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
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
                SystemDeserialize::SysNode::Add(x, y) => {
                  let (ok1, u1) = node_nonneg_ub(nodes, nc, affs_rev, facts, x, fuel - 1);
                  match ok1 {
                    1 => {
                      let (ok2, u2) = node_nonneg_ub(nodes, nc, affs_rev, facts, y, fuel - 1);
                      let ok = ok2 * field_le_u24(u1 + u2);
                      (ok, ok * (u1 + u2)) } ,
                    _ => {  (0, 0) } ,
                  } } ,
                SystemDeserialize::SysNode::Mul(x, y) => {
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

  fn circuit_lane_pulls_loop(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserialize::SysLookup>,
        has_f: Field, facts: BoolFacts, pulls: Field, send_sum: Field) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (pulls, send_sum) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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
  fn circuit_unseg_rom_loop(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserialize::SysLookup>,
        has_w: Field, cur_w: Field, has_f: Field, facts: BoolFacts) -> (Field, Field) {
      match (*(lks)) {
        Lists::Node::Nil => {  (has_w, has_w * cur_w) } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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

  fn circuit_row_weights(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, nc, zeros, _md, lks, _k, mw, _pw, ph, _s2w) = circ;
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

  fn system_rom_widths(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Lists::List<Field> {
      match (*(circuits)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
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

  -- Bottom-up O(n log n) pass marking nodes that transitively reference any `Main` column (`src == 1`).
  fn build_refs_main(nodes: Lists::List<SystemDeserialize::SysNode>, acc: Lists::List<Field>, idx: Field) -> Lists::List<Field> {
      match (*(nodes)) {
        Lists::Node::Nil => {  acc } ,
        Lists::Node::Cons(nd, rest) => {
          let r = match nd {
            SystemDeserialize::SysNode::Var(src, _off, _idx) => {  Fields::is_zero(src - 1) } ,
            SystemDeserialize::SysNode::Add(a, b) => {
              1 - (1 - VkDigest::prior(acc, idx, a)) * (1 - VkDigest::prior(acc, idx, b)) } ,
            SystemDeserialize::SysNode::Sub(a, b) => {
              1 - (1 - VkDigest::prior(acc, idx, a)) * (1 - VkDigest::prior(acc, idx, b)) } ,
            SystemDeserialize::SysNode::Mul(a, b) => {
              1 - (1 - VkDigest::prior(acc, idx, a)) * (1 - VkDigest::prior(acc, idx, b)) } ,
            SystemDeserialize::SysNode::Neg(a) => {  VkDigest::prior(acc, idx, a) } ,
            _ => {  0 } ,
          };
          build_refs_main(rest, (&(Lists::Node::Cons(r, acc))), idx + 1) } ,
      }
    }

  fn args_ref_main(refs_rev: Lists::List<Field>, nc: Field, args: Lists::List<Field>) -> Field {
      match (*(args)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(a, rest) => {
          match VkDigest::prior(refs_rev, nc, a) {
            1 => {  1 } ,
            _ => {  args_ref_main(refs_rev, nc, rest) } ,
          } } ,
      }
    }

  fn lookups_ref_main_arg(refs_rev: Lists::List<Field>, nc: Field, lks: Lists::List<SystemDeserialize::SysLookup>) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(_mid, args) = lk;
          match args_ref_main(refs_rev, nc, args) {
            1 => {  1 } ,
            _ => {  lookups_ref_main_arg(refs_rev, nc, rest) } ,
          } } ,
      }
    }

  -- Check forbidden `MEMSEG = 16` lookups on a non-canonical circuit (`AdmissionSpec.circuitHasForbiddenMemseg`):
  -- `check_dyn == 0`: explicit `Const(16)` or empty `args` only (`circuitHasExplicitForbiddenMemseg`).
  -- `check_dyn == 1`: also reject any dynamic `args[0]` not statically proven `< 16`.
  fn circuit_forbidden_memseg_loop(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserialize::SysLookup>, check_dyn: Field,
        has_f: Field, facts: BoolFacts) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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

  fn sys_has_canon_rom(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, _nc, _zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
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

  fn sys_has_forbidden_memseg_loop(circuits: Lists::List<SystemDeserialize::SysCircuit>, check_dyn: Field) -> Field {
      match (*(circuits)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(circ, rest) => {
          let SystemDeserialize::SysCircuit::Mk(nodes, nc, zeros, _md, lks, _k, _mw, _pw, _ph, _s2w) = circ;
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
  fn assert_no_forbidden_memseg(circuits: Lists::List<SystemDeserialize::SysCircuit>) -> Field {
      let has_canon = sys_has_canon_rom(circuits);
      assert_eq!(sys_has_forbidden_memseg_loop(circuits, has_canon), 0,
        "vk: forbidden non-canonical MEMSEG = 16 lookup");
      1
    }

  fn circuit_unseg_rom_lks_loop(nodes: Lists::List<SystemDeserialize::SysNode>, nc: Field,
        zeros: Lists::List<Field>, affs_rev: Lists::List<OptAff>,
        lks: Lists::List<SystemDeserialize::SysLookup>,
        has_f: Field, facts: BoolFacts, rom_send_sum: Field) -> Field {
      match (*(lks)) {
        Lists::Node::Nil => {  0 } ,
        Lists::Node::Cons(lk, rest) => {
          let SystemDeserialize::SysLookup::Mk(mid, args) = lk;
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
  fn circuit_has_unsegmented_rom(circ: SystemDeserialize::SysCircuit) -> Field {
      let SystemDeserialize::SysCircuit::Mk(nodes, nc, zeros, _md, lks, _k, _mw, _pw, ph, _s2w) = circ;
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
      -- Admitted presets for outer-hop recursion (strictly `Cryptix.CertiFRI.Stark.Preset.pinned`):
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
      assert_eq!(assert_no_forbidden_memseg(circuits), 1);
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

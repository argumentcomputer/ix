import Aiur.Modules.Frontend

/-! # MultiStark module `FixedIxvmKey`

Table-backed fixed verifying-key verifier for `kind = 0` (`IxVM`) children inside
`MultiStark::ix_aggr`, preserving the exact `allowed_digest` ABI by asserting that the
64-byte `ixvm_vk_addr` unpacked from the 144-byte `allowed` blob matches the baked-in
`B2M16` digest words `DIGEST_0..15` of the fixed `IxVM` verifying key.

The generic `SystemDeserialize` and `StarkVerifier` modules remain untouched and continue
to verify `kind = 1` (recursive `ix_aggr` children) and Shape 17 (`aggr_dynamic_link`).

Formal Aiur source, written as Lean syntax (`aiur⟦ … ⟧`). `MultiStark.FixedIxvmKey`
(`MultiStark/MultiStark/FixedIxvmKey.lean`) populates the constants and tables from a
concrete Protocol `v6` `IxVM` verifying key at export time. -/

namespace MultiStark.Source

/-- Template module carrying the ten `SystemDeserialize::SysNode` constructors so
`MultiStark.FixedIxvmKey.withIxvmKeyFromDigest` can instantiate `node_values` rows with
the exact elaborated constructor AST without retaining an unused table in the compiled
program. -/
def sysNodeTemplates : Aiur.Modules.Program Nat := aiur⟦
module FixedIxvmKeyTemplates {
  table node_templates: SystemDeserialize::SysNode {
    SystemDeserialize::SysNode::Const(0),
    SystemDeserialize::SysNode::Var(0, 0, 0),
    SystemDeserialize::SysNode::Public(0),
    SystemDeserialize::SysNode::IsFirstRow,
    SystemDeserialize::SysNode::IsLastRow,
    SystemDeserialize::SysNode::IsTransition,
    SystemDeserialize::SysNode::Add(0, 0),
    SystemDeserialize::SysNode::Sub(0, 0),
    SystemDeserialize::SysNode::Mul(0, 0),
    SystemDeserialize::SysNode::Neg(0)
  }
}
⟧

/-- Table-backed `kind = 0` (`IxVM`) verifying-key module. Constants and tables below are
populated by `MultiStark.FixedIxvmKey.withIxvmKeyFromDigest`. -/
def fixedIxvmKey : Aiur.Modules.Program Nat := aiur⟦
module FixedIxvmKey {
  -- Replaced, with every table below, by `MultiStark.FixedIxvmKey.aggregateSourceWithIxvmKeyFromDigest`.
  const DIGEST_0: Field = 0;
  const DIGEST_1: Field = 0;
  const DIGEST_2: Field = 0;
  const DIGEST_3: Field = 0;
  const DIGEST_4: Field = 0;
  const DIGEST_5: Field = 0;
  const DIGEST_6: Field = 0;
  const DIGEST_7: Field = 0;
  const DIGEST_8: Field = 0;
  const DIGEST_9: Field = 0;
  const DIGEST_10: Field = 0;
  const DIGEST_11: Field = 0;
  const DIGEST_12: Field = 0;
  const DIGEST_13: Field = 0;
  const DIGEST_14: Field = 0;
  const DIGEST_15: Field = 0;

  const PARAMS_0: Field = 0;
  const PARAMS_1: Field = 0;
  const PARAMS_2: Field = 0;
  const PARAMS_3: Field = 0;
  const PARAMS_4: Field = 0;
  const PARAMS_5: Field = 0;
  const PARAMS_6: Field = 0;

  const CIRCUITS: Field = 0;
  const TLIMBS: Field = 0;
  const HAS_COMMIT: Field = 0;
  -- `1` iff any circuit in the fixed key is an unsegmented ROM / witness-valued fixed-address circuit.
  const HAS_UNSEG_ROM: Field = 0;
  -- The longest lookup message of the key, at least `3` (`StarkVerifier::message_len_max(circuits, 3)`).
  const MSG_LEN: Field = 0;

  -- Flat constraint-graph nodes across all circuits: `key_node(node_base + i)`.
  table node_inputs: (Field,) {}
  table node_values: SystemDeserialize::SysNode {}
  map key_node(index: Field) -> SystemDeserialize::SysNode = node_inputs => node_values;

  -- Flat node-id sequences (`zeros` and per-lookup `args`).
  table id_inputs: (Field,) {}
  table id_values: Field {}
  map key_id(index: Field) -> Field = id_inputs => id_values;

  -- Flat lookups: `[multiplicity_node_id, arg_base, arg_count]`.
  table lookup_inputs: (Field,) {}
  table lookup_values: [Field; 3] {}
  map key_lookup(index: Field) -> [Field; 3] = lookup_inputs => lookup_values;

  -- Per-circuit metadata (13 fields):
  -- `[node_base, node_count, zero_base, zero_count, md, lookup_base, lookup_count, k, mw, pw, ph, s2w, prep_idx_plus1]`.
  table circuit_inputs: (Field,) {}
  table circuit_values: [Field; 13] {}
  map key_circuit(index: Field) -> [Field; 13] = circuit_inputs => circuit_values;

  -- Transcript seed and shape u64 limbs (`19 + 7 * CIRCUITS` rows of 8 LE byte fields, layout 7).
  table tlimb_inputs: (Field,) {}
  table tlimb_values: [Field; 8] {}
  map key_tlimb(index: Field) -> [Field; 8] = tlimb_inputs => tlimb_values;

  -- Preprocessed commitment root (`4` rows of 8 LE byte fields when `HAS_COMMIT == 1`, empty otherwise).
  table prep_cap_inputs: (Field,) {}
  table prep_cap_values: [Field; 8] {}
  map key_prep_cap(index: Field) -> [Field; 8] = prep_cap_inputs => prep_cap_values;

  inline fn pack_le4(b0: UInt8::U8, b1: UInt8::U8, b2: UInt8::U8, b3: UInt8::U8) -> Field {
      UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
        + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3)
    }

  inline fn assert_vk_digest(actual: B2M16::Address64Ref) -> () {
      let a = (*(actual));
      assert_eq!(pack_le4(a[0], a[1], a[2], a[3]), DIGEST_0, "fixed ixvm vk: digest word 0 mismatch");
      assert_eq!(pack_le4(a[4], a[5], a[6], a[7]), DIGEST_1, "fixed ixvm vk: digest word 1 mismatch");
      assert_eq!(pack_le4(a[8], a[9], a[10], a[11]), DIGEST_2, "fixed ixvm vk: digest word 2 mismatch");
      assert_eq!(pack_le4(a[12], a[13], a[14], a[15]), DIGEST_3, "fixed ixvm vk: digest word 3 mismatch");
      assert_eq!(pack_le4(a[16], a[17], a[18], a[19]), DIGEST_4, "fixed ixvm vk: digest word 4 mismatch");
      assert_eq!(pack_le4(a[20], a[21], a[22], a[23]), DIGEST_5, "fixed ixvm vk: digest word 5 mismatch");
      assert_eq!(pack_le4(a[24], a[25], a[26], a[27]), DIGEST_6, "fixed ixvm vk: digest word 6 mismatch");
      assert_eq!(pack_le4(a[28], a[29], a[30], a[31]), DIGEST_7, "fixed ixvm vk: digest word 7 mismatch");
      assert_eq!(pack_le4(a[32], a[33], a[34], a[35]), DIGEST_8, "fixed ixvm vk: digest word 8 mismatch");
      assert_eq!(pack_le4(a[36], a[37], a[38], a[39]), DIGEST_9, "fixed ixvm vk: digest word 9 mismatch");
      assert_eq!(pack_le4(a[40], a[41], a[42], a[43]), DIGEST_10, "fixed ixvm vk: digest word 10 mismatch");
      assert_eq!(pack_le4(a[44], a[45], a[46], a[47]), DIGEST_11, "fixed ixvm vk: digest word 11 mismatch");
      assert_eq!(pack_le4(a[48], a[49], a[50], a[51]), DIGEST_12, "fixed ixvm vk: digest word 12 mismatch");
      assert_eq!(pack_le4(a[52], a[53], a[54], a[55]), DIGEST_13, "fixed ixvm vk: digest word 13 mismatch");
      assert_eq!(pack_le4(a[56], a[57], a[58], a[59]), DIGEST_14, "fixed ixvm vk: digest word 14 mismatch");
      assert_eq!(pack_le4(a[60], a[61], a[62], a[63]), DIGEST_15, "fixed ixvm vk: digest word 15 mismatch");
      ()
    }

  inline fn u64_from_fields(w: [Field; 8]) -> UInt64::U64 {
      let (b0, b1) = UInt8::from_fields(w[0], w[1]);
      let (b2, b3) = UInt8::from_fields(w[2], w[3]);
      let (b4, b5) = UInt8::from_fields(w[4], w[5]);
      let (b6, b7) = UInt8::from_fields(w[6], w[7]);
      [b0, b1, b2, b3, b4, b5, b6, b7]
    }

  fn fixed_tlimbs(i: Field, rem: Field) -> Lists::List<UInt64::U64> {
      match rem {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let w = u64_from_fields(key_tlimb(i));
          (&(Lists::Node::Cons(w, fixed_tlimbs(i + 1, rem - 1)))) } ,
      }
    }

  inline fn fixed_prep_cap() -> ProofDeserialize::MerkleCap {
      match HAS_COMMIT {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let d0 = u64_from_fields(key_prep_cap(0));
          let d1 = u64_from_fields(key_prep_cap(1));
          let d2 = u64_from_fields(key_prep_cap(2));
          let d3 = u64_from_fields(key_prep_cap(3));
          (&(Lists::Node::Cons((&([d0, d1, d2, d3])), (&(Lists::Node::Nil))))) } ,
      }
    }

  -- O(1) table-backed constraint-graph evaluator replacing `StarkVerifier::eval_at`'s
  -- `O(N)` `Lists::lookup(nodes, i)` scan.
  fn eval_at_fixed(node_base: Field, i: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>,
        prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>,
        publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      let nd = key_node(node_base + i);
      match nd {
        SystemDeserialize::SysNode::Const(c) => { [c, 0, 0] } ,
        SystemDeserialize::SysNode::Var(src, off, idx) => {
          let sel = src + src + off;
          match sel {
            0 => { Lists::lookup(prep, idx) } ,
            1 => { Lists::lookup(prep_next, idx) } ,
            2 => { Lists::lookup(main, idx) } ,
            3 => { Lists::lookup(main_next, idx) } ,
            4 => { Lists::lookup(s2, idx) } ,
            _ => { Lists::lookup(s2next, idx) } ,
          } } ,
        SystemDeserialize::SysNode::Public(idx) => { Lists::lookup(publics, idx) } ,
        SystemDeserialize::SysNode::IsFirstRow => { isf } ,
        SystemDeserialize::SysNode::IsLastRow => { isl } ,
        SystemDeserialize::SysNode::IsTransition => { ist } ,
        SystemDeserialize::SysNode::Add(a, b) => {
          Pcs::eg3_add(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Sub(a, b) => {
          Pcs::eg3_sub(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Mul(a, b) => {
          Pcs::eg3_mul(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserialize::SysNode::Neg(a) => {
          Pcs::eg3_neg(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
      }
    }

  fn fold_roots_fixed(acc: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext,
        zero_idx: Field, zero_rem: Field, node_base: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>,
        prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>,
        publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match zero_rem {
        0 => { acc } ,
        _ => {
          let z = key_id(zero_idx);
          let v = eval_at_fixed(node_base, z, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          fold_roots_fixed(StarkVerifier::ood_fold(acc, alpha, v), alpha, zero_idx + 1, zero_rem - 1, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  fn logup_fingerprint_fixed(arg_idx: Field, arg_rem: Field,
        g0: ProofDeserialize::Ext, g1: ProofDeserialize::Ext, g2: ProofDeserialize::Ext, node_base: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>,
        prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>,
        publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext) {
      match arg_rem {
        0 => { ([0, 0, 0], [0, 0, 0], [0, 0, 0]) } ,
        _ => {
          let (f0, f1, f2) = logup_fingerprint_fixed(arg_idx + 1, arg_rem - 1, g0, g1, g2, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let (m0, m1, m2) = StarkVerifier::triple_mul(f0, f1, f2, g0, g1, g2);
          let a = key_id(arg_idx);
          let av = eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          (Pcs::eg3_add(m0, av), m1, m2) } ,
      }
    }

  fn logup_steps_fold_fixed(acc: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext,
        lk_base: Field, j: Field, lcount: Field,
        g: Field, rem: Field, k: Field,
        p0: ProofDeserialize::Ext, p1: ProofDeserialize::Ext, p2: ProofDeserialize::Ext,
        r0: ProofDeserialize::Ext, r1: ProofDeserialize::Ext, r2: ProofDeserialize::Ext,
        inj0: ProofDeserialize::Ext, inj1: ProofDeserialize::Ext, inj2: ProofDeserialize::Ext,
        b0: ProofDeserialize::Ext, b1: ProofDeserialize::Ext, b2: ProofDeserialize::Ext,
        g0: ProofDeserialize::Ext, g1: ProofDeserialize::Ext, g2: ProofDeserialize::Ext,
        node_base: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>,
        prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>,
        publics: Lists::List<ProofDeserialize::Ext>,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (lcount - j) {
        0 => { acc } ,
        _ => {
          let lk = key_lookup(lk_base + j);
          let mid = lk[0];
          let arg_base = lk[1];
          let arg_count = lk[2];
          let (f0, f1, f2) = logup_fingerprint_fixed(arg_base, arg_count, g0, g1, g2, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let m0 = Pcs::eg3_add(f0, b0);
          let m1 = Pcs::eg3_add(f1, b1);
          let m2 = Pcs::eg3_add(f2, b2);
          let mv = eval_at_fixed(node_base, mid, main, main_next, prep, prep_next, s2, s2next,
                                 publics, isf, isl, ist);

          let (rm0, rm1, rm2) = StarkVerifier::triple_mul(r0, r1, r2, m0, m1, m2);
          let nr0 = Pcs::eg3_add(rm0, Pcs::eg3_mul(mv, p0));
          let nr1 = Pcs::eg3_add(rm1, Pcs::eg3_mul(mv, p1));
          let nr2 = Pcs::eg3_add(rm2, Pcs::eg3_mul(mv, p2));
          let (np0, np1, np2) = StarkVerifier::triple_mul(p0, p1, p2, m0, m1, m2);
          match (j + 1 - lcount) {
            0 => {
              let g3 = g + g + g;
              let s0 = Lists::lookup(s2, g3);
              let s1 = Lists::lookup(s2, g3 + 1);
              let s2v = Lists::lookup(s2, g3 + 2);
              let t0 = Pcs::eg3_add(Lists::lookup(s2next, 0), inj0);
              let t1 = Pcs::eg3_add(Lists::lookup(s2next, 1), inj1);
              let t2 = Pcs::eg3_add(Lists::lookup(s2next, 2), inj2);
              let (c0, c1, c2) = StarkVerifier::triple_mul(np0, np1, np2,
                Pcs::eg3_sub(t0, s0), Pcs::eg3_sub(t1, s1), Pcs::eg3_sub(t2, s2v));
              StarkVerifier::ood_fold(
                StarkVerifier::ood_fold(
                  StarkVerifier::ood_fold(acc, alpha, Pcs::eg3_sub(c0, nr0)),
                  alpha, Pcs::eg3_sub(c1, nr1)),
                alpha, Pcs::eg3_sub(c2, nr2)) } ,
            _ => {
              match rem - 1 {
                0 => {
                  let g3 = g + g + g;
                  let s0 = Lists::lookup(s2, g3);
                  let s1 = Lists::lookup(s2, g3 + 1);
                  let s2v = Lists::lookup(s2, g3 + 2);
                  let t0 = Lists::lookup(s2, g3 + 3);
                  let t1 = Lists::lookup(s2, g3 + 4);
                  let t2 = Lists::lookup(s2, g3 + 5);
                  let (c0, c1, c2) = StarkVerifier::triple_mul(np0, np1, np2,
                    Pcs::eg3_sub(t0, s0), Pcs::eg3_sub(t1, s1), Pcs::eg3_sub(t2, s2v));
                  let acc1 = StarkVerifier::ood_fold(
                    StarkVerifier::ood_fold(
                      StarkVerifier::ood_fold(acc, alpha, Pcs::eg3_sub(c0, nr0)),
                      alpha, Pcs::eg3_sub(c1, nr1)),
                    alpha, Pcs::eg3_sub(c2, nr2));
                  logup_steps_fold_fixed(acc1, alpha, lk_base, j + 1, lcount,
                    g + 1, k, k, [1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
                    inj0, inj1, inj2, b0, b1, b2, g0, g1, g2, node_base,
                    main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
                _ => {
                  logup_steps_fold_fixed(acc, alpha, lk_base, j + 1, lcount,
                    g, rem - 1, k, np0, np1, np2, nr0, nr1, nr2,
                    inj0, inj1, inj2, b0, b1, b2, g0, g1, g2, node_base,
                    main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
              } } ,
          } } ,
      }
    }

  inline fn ood_composition_fixed(node_base: Field, zero_base: Field, zero_count: Field,
        lk_base: Field, lcount: Field, k: Field,
        main: Lists::List<ProofDeserialize::Ext>, main_next: Lists::List<ProofDeserialize::Ext>,
        prep: Lists::List<ProofDeserialize::Ext>, prep_next: Lists::List<ProofDeserialize::Ext>,
        s2: Lists::List<ProofDeserialize::Ext>, s2next: Lists::List<ProofDeserialize::Ext>,
        publics: Lists::List<ProofDeserialize::Ext>,
        lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext, accp: ProofDeserialize::Ext, naccp: ProofDeserialize::Ext,
        isf: ProofDeserialize::Ext, isl: ProofDeserialize::Ext, ist: ProofDeserialize::Ext,
        alpha: ProofDeserialize::Ext, inorm: Field) -> ProofDeserialize::Ext {
      let base = fold_roots_fixed([0, 0, 0], alpha, zero_base, zero_count, node_base,
        main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);

      let b0 = [lch[0], 0, 0]; let b1 = [lch[1], 0, 0]; let b2 = [lch[2], 0, 0];
      let g0 = [fch[0], 0, 0]; let g1 = [fch[1], 0, 0]; let g2 = [fch[2], 0, 0];
      let a0 = [accp[0], 0, 0]; let a1 = [accp[1], 0, 0]; let a2 = [accp[2], 0, 0];
      let na0 = [naccp[0], 0, 0]; let na1 = [naccp[1], 0, 0]; let na2 = [naccp[2], 0, 0];

      let inj0 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na0, a0), [inorm, 0, 0]));
      let inj1 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na1, a1), [inorm, 0, 0]));
      let inj2 = Pcs::eg3_mul(isl, Pcs::eg3_mul(Pcs::eg3_sub(na2, a2), [inorm, 0, 0]));
      match lcount {
        0 => {
          let acc = StarkVerifier::ood_fold(base, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 0), Lists::lookup(s2, 0)), inj0));
          let acc = StarkVerifier::ood_fold(acc, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 1), Lists::lookup(s2, 1)), inj1));
          StarkVerifier::ood_fold(acc, alpha,
            Pcs::eg3_add(Pcs::eg3_sub(Lists::lookup(s2next, 2), Lists::lookup(s2, 2)), inj2)) } ,
        _ => {
          logup_steps_fold_fixed(base, alpha, lk_base, 0, lcount,
            0, k, k, [1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], inj0, inj1, inj2,
            b0, b1, b2, g0, g1, g2, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  fn ood_loop_fixed(circ_ids: Lists::List<Field>, prep_indices: Lists::List<SystemDeserialize::OptIdx>,
        log_degrees: Lists::List<UInt8::U8>, accs: Lists::List<ProofDeserialize::Ext>,
        stage1: ProofDeserialize::OpenedRound, stage2: ProofDeserialize::OpenedRound, prep_opt: ProofDeserialize::PreprocessedOpt,
        q_opened: ProofDeserialize::OpenedRound, accp: ProofDeserialize::Ext,
        lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext, alpha: ProofDeserialize::Ext, zeta: ProofDeserialize::Ext) -> Field {
      match (*(circ_ids)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(log_degrees));
          let Lists::Node::Nil = (*(accs));
          let Lists::Node::Nil = (*(stage1));
          let Lists::Node::Nil = (*(stage2));
          let Lists::Node::Nil = (*(q_opened));
          let _prep_done = match prep_opt {
            ProofDeserialize::PreprocessedOpt::NoPreprocessed => { 1 } ,
            ProofDeserialize::PreprocessedOpt::SomePreprocessed(rem) => {
              let Lists::Node::Nil = (*(rem));
              1 } ,
          };
          1 } ,
        Lists::Node::Cons(ci, rest) => {
          let c = key_circuit(ci);
          let node_base = c[0];
          let zero_base = c[2];
          let zero_count = c[3];
          let md = c[4];
          let lk_base = c[5];
          let lcount = c[6];
          let k = c[7];
          let mw = c[8];
          let pw = c[9];
          let ph = c[10];
          let s2w = c[11];
          let &Lists::Node::Cons(pi, pi_rest) = prep_indices;
          let &Lists::Node::Cons(ld8, ld_rest) = log_degrees;
          assert_eq!(UInt8::less_than(ld8, UInt8::BYTE_32), 1);
          let l = UInt8::to_field(ld8);
          let qd = StarkVerifier::quotient_degree_of(md);
          let &Lists::Node::Cons(naccp, acc_rest) = accs;
          let &Lists::Node::Cons(s1, s1_rest) = stage1;
          let &Lists::Node::Cons(main, s1_1) = s1;
          let &Lists::Node::Cons(main_next, s1_2) = s1_1;
          let Lists::Node::Nil = (*(s1_2));
          let &Lists::Node::Cons(s2, s2_rest) = stage2;
          let &Lists::Node::Cons(s2row, s2_1) = s2;
          let &Lists::Node::Cons(s2next, s2_2) = s2_1;
          let Lists::Node::Nil = (*(s2_2));
          let (prep, prep_next, prep_opt2) = StarkVerifier::ood_prep_rows(prep_opt, pi);

          assert_eq!(Fields::is_zero(Lists::length(main) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(main_next) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2row) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2next) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep) - pw), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep_next) - pw), 1);
          let (isf, isl, ist, invv, g, zeta_pow_n) = StarkVerifier::trace_selectors(zeta, l);
          let publics = StarkVerifier::build_publics(lch, fch, accp, naccp);
          let height = StarkVerifier::pow2(l);
          assert_eq!((1 - Fields::is_zero(ph)) * (height - ph), 0);
          let inorm = Goldilocks::gl_inv_nonzero(Goldilocks::gl_mul(height, g));
          let comp = ood_composition_fixed(node_base, zero_base, zero_count, lk_base, lcount, k,
            main, main_next, prep, prep_next, s2row, s2next,
            publics, lch, fch, accp, naccp,
            isf, isl, ist, alpha, inorm);

          let &Lists::Node::Cons(qmat, q_rest) = q_opened;
          let &Lists::Node::Cons(qrow, qmat_rest) = qmat;
          let Lists::Node::Nil = (*(qmat_rest));
          let slices = StarkVerifier::reconstruct_ext_row(qrow);
          assert_eq!(Fields::is_zero(Lists::length(slices) - qd), 1);
          let quot = StarkVerifier::quotient_eval(slices, zeta_pow_n, [1, 0, 0]);
          assert_eq!(Pcs::eg3_eq(Pcs::eg3_mul(comp, invv), quot), 1);
          ood_loop_fixed(rest, pi_rest, ld_rest, acc_rest, s1_rest, s2_rest, prep_opt2,
            q_rest, naccp, lch, fch, alpha, zeta) } ,
      }
    }

  fn node_const_opt_fixed(node_base: Field, id: Field) -> (Field, Field) {
      match key_node(node_base + id) {
        SystemDeserialize::SysNode::Const(c) => { (1, c) } ,
        _ => { (0, 0) } ,
      }
    }

  fn lookup_memseg_width_fixed(node_base: Field, lk_idx: Field) -> (Field, Field) {
      let lk = key_lookup(lk_idx);
      match lk[2] {
        3 => {
          let arg_base = lk[1];
          let a0 = key_id(arg_base);
          let a1 = key_id(arg_base + 1);
          let (is_c0, c0) = node_const_opt_fixed(node_base, a0);
          let (is_c1, w) = node_const_opt_fixed(node_base, a1);
          let ok = is_c0 * is_c1 * Fields::is_zero(c0 - 16);
          (ok, ok * w) } ,
        _ => { (0, 0) } ,
      }
    }

  fn circuit_memseg_width_fixed(node_base: Field, lk_idx: Field, lk_rem: Field) -> (Field, Field) {
      match lk_rem {
        0 => { (0, 0) } ,
        _ => {
          let (found, w) = lookup_memseg_width_fixed(node_base, lk_idx);
          match found {
            1 => { (1, w) } ,
            _ => { circuit_memseg_width_fixed(node_base, lk_idx + 1, lk_rem - 1) } ,
          } } ,
      }
    }

  fn node_is_main_cur_fixed(node_base: Field, id: Field) -> Field {
      match key_node(node_base + id) {
        SystemDeserialize::SysNode::Var(src, off, _idx) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off) } ,
        _ => { 0 } ,
      }
    }

  fn node_is_neg_main_cur_fixed(node_base: Field, id: Field) -> Field {
      match key_node(node_base + id) {
        SystemDeserialize::SysNode::Neg(inner) => { node_is_main_cur_fixed(node_base, inner) } ,
        _ => { 0 } ,
      }
    }

  fn lookup_is_call_pull_fixed(node_base: Field, lk_idx: Field) -> Field {
      let lk = key_lookup(lk_idx);
      let mid = lk[0];
      let arg_base = lk[1];
      let arg_count = lk[2];
      match arg_count {
        0 => { 0 } ,
        _ => {
          let a0 = key_id(arg_base);
          let (is_c0, c0) = node_const_opt_fixed(node_base, a0);
          let mult_ok = node_is_neg_main_cur_fixed(node_base, mid);
          let is_lane_ch = Fields::is_zero(c0 - 1) + Fields::is_zero(c0 - 2);
          mult_ok * is_c0 * is_lane_ch } ,
      }
    }

  fn circuit_call_pulls_fixed(node_base: Field, lk_idx: Field, lk_rem: Field) -> Field {
      match lk_rem {
        0 => { 0 } ,
        _ => {
          lookup_is_call_pull_fixed(node_base, lk_idx) +
            circuit_call_pulls_fixed(node_base, lk_idx + 1, lk_rem - 1) } ,
      }
    }

  -- Extract `(1, w)` if lookup `lk_idx` is an unsegmented `ROM = 2` receive pull
  -- (`Neg(_)` or `Sub(Const(0), _)` multiplicity, `args = [Const(2), Const(w), ...]`,
  -- `args.len == w + 3`), else `(0, 0)`.
  fn lookup_rom_pull_width_fixed(node_base: Field, lk_idx: Field) -> (Field, Field) {
      let lk = key_lookup(lk_idx);
      let mid = lk[0];
      let arg_base = lk[1];
      let arg_count = lk[2];
      let is_neg = match key_node(node_base + mid) {
        SystemDeserialize::SysNode::Neg(_a) => { 1 } ,
        SystemDeserialize::SysNode::Sub(z, _b) => {
          let (is_c, c) = node_const_opt_fixed(node_base, z);
          is_c * Fields::is_zero(c) } ,
        _ => { 0 } ,
      };
      match is_neg {
        0 => { (0, 0) } ,
        _ => {
          match UInt32::less_than_fields(arg_count, 3) {
            1 => { (0, 0) } ,
            _ => {
              let a0 = key_id(arg_base);
              let a1 = key_id(arg_base + 1);
              let (is_c0, c0) = node_const_opt_fixed(node_base, a0);
              let (is_c1, w) = node_const_opt_fixed(node_base, a1);
              let ok = is_c0 * is_c1 * Fields::is_zero(c0 - 2) * Fields::is_zero(w + 3 - arg_count);
              (ok, ok * w) } ,
          } } ,
      }
    }

  fn circuit_unseg_rom_width_rest_fixed(node_base: Field, lk_idx: Field, lk_rem: Field, w: Field) -> Field {
      match lk_rem {
        0 => { 1 } ,
        _ => {
          let (ok, w1) = lookup_rom_pull_width_fixed(node_base, lk_idx);
          match ok * Fields::is_zero(w1 - w) {
            1 => { circuit_unseg_rom_width_rest_fixed(node_base, lk_idx + 1, lk_rem - 1, w) } ,
            _ => { 0 } ,
          } } ,
      }
    }

  fn circuit_unseg_rom_width_fixed(node_base: Field, lk_idx: Field, lk_rem: Field) -> (Field, Field) {
      match lk_rem {
        0 => { (0, 0) } ,
        _ => {
          let (ok, w) = lookup_rom_pull_width_fixed(node_base, lk_idx);
          match ok {
            1 => {
              let all_ok = circuit_unseg_rom_width_rest_fixed(node_base, lk_idx + 1, lk_rem - 1, w);
              (all_ok, all_ok * w) } ,
            _ => { (0, 0) } ,
          } } ,
      }
    }

  fn circuit_row_weights_fixed(ci: Field, rem: Field) -> Lists::List<Field> {
      match rem {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let c = key_circuit(ci);
          let (found, w) = circuit_memseg_width_fixed(c[0], c[5], c[6]);
          let mw = c[8];
          let ph = c[10];
          let wt = match found {
            0 => {
              let pulls = circuit_call_pulls_fixed(c[0], c[5], c[6]);
              let w_fn = StarkVerifier::call_pull_weight(pulls);
              assert_eq!(Fields::is_zero(w_fn), 0, "vk: circuit exceeds max vectorization lanes (16)");
              match ph {
                0 => {
                  let (found_rom, w_rom) = circuit_unseg_rom_width_fixed(c[0], c[5], c[6]);
                  match found_rom {
                    1 => {
                      let k = StarkVerifier::rom_lanes_of(w_rom);
                      match Fields::is_zero(mw - (1 + k * (w_rom + 2))) {
                        1 => { StarkVerifier::field_max(k, w_fn) } ,
                        _ => { w_fn } ,
                      } } ,
                    _ => { w_fn } ,
                  } } ,
                _ => { w_fn } ,
              } } ,
            _ => {
              let k = StarkVerifier::rom_lanes_of(w);
              match Fields::is_zero(mw - (1 + k * (w + 2))) {
                1 => { k } ,
                _ => { 1 } ,
              } } ,
          };
          (&(Lists::Node::Cons(wt, circuit_row_weights_fixed(ci + 1, rem - 1)))) } ,
      }
    }

  fn assert_circuits_qd_ok_fixed(acirc_ids: Lists::List<Field>, max_qd: Field) -> Field {
      match (*(acirc_ids)) {
        Lists::Node::Nil => { 1 } ,
        Lists::Node::Cons(ci, rest) => {
          let c = key_circuit(ci);
          let qd = StarkVerifier::quotient_degree_of(c[4]);
          assert_eq!(UInt32::less_than_fields(qd, max_qd + 1), 1,
            "vk: circuit quotient_degree exceeds 2^log_blowup");
          assert_circuits_qd_ok_fixed(rest, max_qd) } ,
      }
    }

  fn assert_unsegmented_rom_shards_ok_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      match HAS_UNSEG_ROM {
        0 => { 1 } ,
        _ => {
          assert_eq!(Lists::length(headers), 1,
            "batch: multi-shard batch not allowed for unsegmented ROM circuit");
          1 } ,
      }
    }

  fn system_rom_widths_fixed(ci: Field, rem: Field) -> Lists::List<Field> {
      match rem {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let c = key_circuit(ci);
          let (found, w) = circuit_memseg_width_fixed(c[0], c[5], c[6]);
          let tail = system_rom_widths_fixed(ci + 1, rem - 1);
          match found {
            1 => {
              match StarkVerifier::field_in_list(tail, w) {
                1 => { tail } ,
                _ => { (&(Lists::Node::Cons(w, tail))) } ,
              } } ,
            _ => { tail } ,
          } } ,
      }
    }

  fn lookups_ok_fixed(ci: Field, rem: Field) -> Field {
      match rem {
        0 => { 1 } ,
        _ => {
          let c = key_circuit(ci);
          let b = Goldilocks::gl_to_bytes(c[6]);
          assert_eq!(UInt8::to_field(b[3]) + UInt8::to_field(b[4]) + UInt8::to_field(b[5]) +
            UInt8::to_field(b[6]) + UInt8::to_field(b[7]), 0);
          lookups_ok_fixed(ci + 1, rem - 1) } ,
      }
    }

  fn assert_batch_bounds_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      assert_eq!(lookups_ok_fixed(0, CIRCUITS), 1);
      let weights = circuit_row_weights_fixed(0, CIRCUITS);
      let _rows = StarkVerifier::batch_rows(weights, headers, 0);
      1
    }

  -- `StarkVerifier::shard_budget_rows` on the fixed key: the row sums of one shard added to
  -- `(rows, lrows)`, `2^ld` and `2^ld * lookups` for every active circuit (`lookups` the
  -- circuit's lookup count, `key_circuit(ci)[6]`), in checked `u64` sums.
  fn shard_budget_rows_fixed(ci: Field, rem: Field, active: Lists::List<Field>,
        lds: Lists::List<UInt8::U8>, rows: UInt64::U64, lrows: UInt64::U64)
        -> (UInt64::U64, UInt64::U64, Field) {
      match rem {
        0 => { (rows, lrows, 1) } ,
        _ => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => { shard_budget_rows_fixed(ci + 1, rem - 1, arest, lds, rows, lrows) } ,
            _ => {
              let &Lists::Node::Cons(ld, lrest) = lds;
              let h = StarkVerifier::pow2(UInt8::to_field(ld));
              let c = key_circuit(ci);
              let (r, ok_r) = StarkVerifier::checked_add(rows, UInt64::from_field(h));
              let (l, ok_l) = StarkVerifier::checked_add(lrows, UInt64::from_field(h * c[6]));
              let (r2, l2, ok) = shard_budget_rows_fixed(ci + 1, rem - 1, arest, lrest, r, l);
              (r2, l2, ok_r * ok_l * ok) } ,
          } } ,
      }
    }

  fn batch_budget_rows_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        rows: UInt64::U64, lrows: UInt64::U64) -> (UInt64::U64, UInt64::U64, Field) {
      match (*(headers)) {
        Lists::Node::Nil => { (rows, lrows, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserialize::ShardHeader::Mk(active, _cap, lds, _claims) = h;
          let (r, l, ok) = shard_budget_rows_fixed(0, CIRCUITS, active, lds, rows, lrows);
          let (r2, l2, ok2) = batch_budget_rows_fixed(rest, r, l);
          (r2, l2, ok * ok2) } ,
      }
    }

  -- `StarkVerifier::assert_row_budget` on the fixed key, which has stage-1 pinning
  -- (`MultiStark.FixedIxvmKey.parseIxvmKey` refuses another): `rows <= floor(ROUND_BUDGET / 10)`
  -- and Vector C `beta = 2 * items <= ROUND_BUDGET`, `gamma = 2 * items * eff_len <= ROUND_BUDGET`.
  fn assert_row_budget_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>) -> Field {
      let (total_claims, max_claim_len, ok_c) = StarkVerifier::headers_claims_stats(headers, UInt64::ZERO, 3);
      let eff_len = StarkVerifier::field_max(MSG_LEN, max_claim_len);
      let claims_bound = SystemDeserialize::u64_max(total_claims, Goldilocks::gl_to_bytes(65536));
      let (fixed_items, ok_fi) = StarkVerifier::checked_add(claims_bound, Goldilocks::gl_to_bytes(131072));
      let (rows, lrows, ok) = batch_budget_rows_fixed(headers, UInt64::ZERO, UInt64::ZERO);
      let (items, ok_a) = StarkVerifier::checked_add(lrows, fixed_items);
      let (beta, ok_b1) = StarkVerifier::checked_mul(items, Goldilocks::gl_to_bytes(2));
      let (gamma, ok_b2) = StarkVerifier::checked_mul(beta, Goldilocks::gl_to_bytes(eff_len));
      assert_eq!(ok_c * ok_fi * ok * ok_a * ok_b1 * ok_b2
        * StarkVerifier::rows_budget_le(rows)
        * StarkVerifier::budget_le(beta)
        * StarkVerifier::budget_le(gamma), 1,
        "batch: over the key's row budget");
      1
    }

  fn assert_closure_widths_ok_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        ms: Lists::List<ProofDeserialize::BatchMessage>) -> Field {
      let rom_widths = system_rom_widths_fixed(0, CIRCUITS);
      let pairs = StarkVerifier::assert_closure_widths_loop(ms, rom_widths, 0);
      let max_pairs = Lists::length(headers) * Lists::length(rom_widths);
      assert_eq!(UInt32::less_than_fields(pairs, max_pairs + 1), 1);
      1
    }

  fn select_active_fixed(ci: Field, rem: Field, active: Lists::List<Field>)
        -> (Lists::List<Field>, Lists::List<SystemDeserialize::OptIdx>) {
      match rem {
        0 => {
          let Lists::Node::Nil = (*(active));
          ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        _ => {
          let &Lists::Node::Cons(b, arest) = active;
          let c = key_circuit(ci);
          let ph = c[10];
          let pi_plus1 = c[12];
          match b {
            0 => {
              assert_eq!(ph, 0);
              assert_eq!(pi_plus1, 0);
              select_active_fixed(ci + 1, rem - 1, arest) } ,
            _ => {
              let oi = match pi_plus1 {
                0 => { SystemDeserialize::OptIdx::NoIdx } ,
                _ => { SystemDeserialize::OptIdx::SomeIdx(pi_plus1 - 1) } ,
              };
              let (ids_rest, prep_rest) = select_active_fixed(ci + 1, rem - 1, arest);
              ((&(Lists::Node::Cons(ci, ids_rest))), (&(Lists::Node::Cons(oi, prep_rest)))) } ,
          } } ,
      }
    }

  fn split_shard_pins_fixed(acirc_ids: Lists::List<Field>,
        aprep: Lists::List<SystemDeserialize::OptIdx>,
        shard_pins: Lists::List<Lists::List<ProofDeserialize::Ext>>)
        -> (Lists::List<Lists::List<ProofDeserialize::Ext>>, Lists::List<Lists::List<ProofDeserialize::Ext>>) {
      match (*(acirc_ids)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(aprep));
          let Lists::Node::Nil = (*(shard_pins));
          ((&(Lists::Node::Nil)), (&(Lists::Node::Nil))) } ,
        Lists::Node::Cons(ci, crest) => {
          let &Lists::Node::Cons(pi, prest) = aprep;
          let &Lists::Node::Cons(prow, srest) = shard_pins;
          let cm = key_circuit(ci);
          let mw = cm[8];
          let pw = cm[9];
          let (fixed_rest, main_rest) = split_shard_pins_fixed(crest, prest, srest);
          match pi {
            SystemDeserialize::OptIdx::NoIdx => {
              assert_eq!(Lists::length(prow), mw);
              (fixed_rest, (&(Lists::Node::Cons(prow, main_rest)))) } ,
            SystemDeserialize::OptIdx::SomeIdx(_idx) => {
              let fp = Pcs::take_ext_list(prow, pw);
              let mp = Lists::drop(prow, pw);
              assert_eq!(Lists::length(mp), mw);
              ((&(Lists::Node::Cons(fp, fixed_rest))), (&(Lists::Node::Cons(mp, main_rest)))) } ,
          } } ,
      }
    }

  fn assert_shard_pins_shape_fixed(ci: Field, rem: Field, active: Lists::List<Field>,
        shard_pins: Lists::List<Lists::List<ProofDeserialize::Ext>>) -> Field {
      match rem {
        0 => {
          let Lists::Node::Nil = (*(active));
          let Lists::Node::Nil = (*(shard_pins));
          1 } ,
        _ => {
          let &Lists::Node::Cons(b, arest) = active;
          assert_eq!(b * (b - 1), 0);
          match b {
            0 => { assert_shard_pins_shape_fixed(ci + 1, rem - 1, arest, shard_pins) } ,
            _ => {
              let &Lists::Node::Cons(prow, srest) = shard_pins;
              let cm = key_circuit(ci);
              let mw = cm[8];
              let pw = cm[9];
              let fw = match cm[12] {
                0 => { 0 } ,
                _ => { pw } ,
              };
              assert_eq!(Lists::length(prow), fw + mw);
              assert_shard_pins_shape_fixed(ci + 1, rem - 1, arest, srest) } ,
          } } ,
      }
    }

  fn assert_batch_pins_shape_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        pinned: ProofDeserialize::OpenedRound) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pinned));
          1 } ,
        Lists::Node::Cons(h, hrest) => {
          let &Lists::Node::Cons(sp, prest) = pinned;
          let ProofDeserialize::ShardHeader::Mk(active, _cap, _lds, _claims) = h;
          assert_eq!(assert_shard_pins_shape_fixed(0, CIRCUITS, active, sp), 1);
          assert_batch_pins_shape_fixed(hrest, prest) } ,
      }
    }

  fn batch_challenges_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        messages: Lists::List<ProofDeserialize::BatchMessage>,
        pinned: ProofDeserialize::OpenedRound)
        -> (ProofDeserialize::Ext, ProofDeserialize::Ext, ProofDeserialize::Ext, Bytes::Stream) {
      assert_eq!(assert_batch_pins_shape_fixed(headers, pinned), 1);
      let tlimbs = fixed_tlimbs(0, TLIMBS);
      let prep_cap = fixed_prep_cap();
      Transcript::pinned_fiat_shamir(tlimbs, prep_cap, headers, messages, pinned)
    }

  fn verify_shard_fixed(header: ProofDeserialize::ShardHeader, shard: Field, proof: ProofDeserialize::Proof,
        input: Bytes::Stream, z0: ProofDeserialize::Ext, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext,
        shard_pins: Lists::List<Lists::List<ProofDeserialize::Ext>>) -> ProofDeserialize::Ext {
      let log_blowup = PARAMS_0;
      let cap_height = PARAMS_1;
      let log_final_poly_len = PARAMS_2;
      let max_log_arity = PARAMS_3;
      let num_queries = PARAMS_4;
      let commit_pow_bits = PARAMS_5;
      let query_pow_bits = PARAMS_6;
      assert_eq!(cap_height, 0);
      assert_eq!(log_final_poly_len, 0);
      assert_eq!(max_log_arity, 1);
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
        1 => { 415 } ,
        2 => { 678 } ,
        3 => { 830 } ,
        4 => { 912 } ,
      };
      assert_eq!(UInt32::less_than_fields(79999, ud_millibits * num_queries + 1000 * query_pow_bits), 1,
        "vk: provable UD query soundness below 80-bit floor");
      let johnson_millibits = 500 * log_blowup - 45;
      assert_eq!(UInt32::less_than_fields(127999, johnson_millibits * num_queries + 1000 * query_pow_bits), 1,
        "vk: finite-m Johnson query soundness below 128-bit floor");
      -- The proved inner preset (`Aiur.meetsInnerProvedPreset`, `stark_key::security::check_proved_preset`):
      -- the parameters the pinned soundness theorems are stated for.
      assert_eq!(log_blowup, 2, "vk: log_blowup outside the proved preset (2)");
      assert_eq!(UInt32::less_than_fields(127, num_queries), 1,
        "vk: fewer queries than the proved preset (128)");
      assert_eq!(query_pow_bits, 20, "vk: query_pow_bits outside the proved preset (20)");
      let ProofDeserialize::ShardHeader::Mk(h_active, h_cap, h_lds, h_claims) = header;
      let ProofDeserialize::Proof::Mk(active, commitments, accs, log_degrees, opening,
                   q_opened, prep_opt, stage1, stage2) = proof;
      let ProofDeserialize::FriProof::Mk(_f_commits, commit_pow_witnesses, _f_io, _f_cpo, _f_fp, query_pow_witness) = opening;
      let _cpow_zero_ok = match commit_pow_bits {
        0 => {
          assert_eq!(StarkVerifier::assert_u64s_zero(commit_pow_witnesses), 1,
            "fri: nonzero commit PoW witness when commit_pow_bits == 0");
          1 } ,
        _ => { 1 } ,
      };
      let _qpow_zero_ok = match query_pow_bits {
        0 => {
          assert_eq!(UInt64::is_zero(query_pow_witness), 1,
            "fri: nonzero query PoW witness when query_pow_bits == 0");
          1 } ,
        _ => { 1 } ,
      };
      let num_circuits = Lists::length(accs);
      assert_eq!(Fields::is_zero(num_circuits), 0);
      assert_eq!(Lists::length(stage1), num_circuits);
      assert_eq!(Lists::length(stage2), num_circuits);
      assert_eq!(Lists::length(q_opened), num_circuits);
      assert_eq!(StarkVerifier::assert_bits(active), 1);
      assert_eq!(Fields::is_zero(Lists::length(active) - CIRCUITS), 1);
      let (acirc_ids, aprep) = select_active_fixed(0, CIRCUITS, active);
      assert_eq!(Fields::is_zero(Lists::length(acirc_ids) - Lists::length(accs)), 1);
      let ProofDeserialize::Commitments::Mk(s1c, s2c, qc) = commitments;
      assert_eq!(StarkVerifier::assert_same_bits(h_active, active), 1);
      assert_eq!(StarkVerifier::assert_same_cap(h_cap, s1c), 1);
      assert_eq!(StarkVerifier::assert_same_u8s(h_lds, log_degrees), 1);
      assert_eq!(StarkVerifier::assert_log_degrees_ok(log_degrees), 1);
      assert_eq!(StarkVerifier::count_ones(active), Lists::length(log_degrees));
      assert_eq!(StarkVerifier::pinning_point_ok(z0, log_degrees, log_blowup), 1);
      let (fixed_pins, main_pins) = split_shard_pins_fixed(acirc_ids, aprep, shard_pins);
      let prep_cap = fixed_prep_cap();
      let _prep_match = match HAS_COMMIT {
        0 => {
          let ProofDeserialize::PreprocessedOpt::NoPreprocessed = prep_opt;
          1 } ,
        _ => {
          let ProofDeserialize::PreprocessedOpt::SomePreprocessed(_r) = prep_opt;
          1 } ,
      };
      let (alpha, zeta, post_zeta_input) = Transcript::shard_fiat_shamir(input, shard, s2c, qc, accs);
      assert_eq!(StarkVerifier::ext_is_zero(zeta), 0);
      let acc0 = StarkVerifier::claims_acc([0, 0, 0], h_claims, lch, fch);
      assert_eq!(assert_circuits_qd_ok_fixed(acirc_ids, StarkVerifier::pow2(log_blowup)), 1);
      let _ood = ood_loop_fixed(acirc_ids, aprep, log_degrees, accs, stage1, stage2,
               prep_opt, q_opened, acc0, lch, fch, alpha, zeta);
      assert_eq!(Pcs::pcs_fri_verify(post_zeta_input, stage1, stage2, q_opened, prep_opt, opening,
        s1c, s2c, qc, prep_cap, aprep, log_degrees, zeta,
        num_circuits, log_blowup, num_queries, commit_pow_bits,
        query_pow_bits, 1, z0, main_pins, fixed_pins), 1);
      StarkVerifier::last_acc(accs)
    }

  fn verify_shards_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        proofs: Lists::List<ProofDeserialize::Proof>, pinned: ProofDeserialize::OpenedRound, shard: Field,
        input: Bytes::Stream, z0: ProofDeserialize::Ext, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext,
        acc: ProofDeserialize::Ext) -> ProofDeserialize::Ext {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(proofs));
          let Lists::Node::Nil = (*(pinned));
          acc } ,
        Lists::Node::Cons(h, hrest) => {
          let Lists::Node::Cons(p, prest) = (*(proofs));
          let Lists::Node::Cons(sp, sprest) = (*(pinned));
          let r = verify_shard_fixed(h, shard, p, input, z0, lch, fch, sp);
          verify_shards_fixed(hrest, prest, sprest, shard + 1, input, z0, lch, fch, Pcs::eg3_add(acc, r)) } ,
      }
    }

  fn verify_batch_fixed(batch: ProofDeserialize::Batch) -> Lists::List<Lists::List<UInt64::U64>> {
      let ProofDeserialize::Batch::Mk(headers, messages, proofs, pinned) = batch;
      assert_eq!(StarkVerifier::assert_shard_count_ok(Lists::length(headers)), 1);
      assert_eq!(assert_batch_bounds_fixed(headers), 1);
      assert_eq!(assert_row_budget_fixed(headers), 1);
      assert_eq!(Lists::length(proofs), Lists::length(headers));
      assert_eq!(StarkVerifier::assert_closure_pairs(messages, 0, 0), 1);
      assert_eq!(assert_closure_widths_ok_fixed(headers, messages), 1);
      assert_eq!(assert_unsegmented_rom_shards_ok_fixed(headers), 1);
      let (z0, lch, fch, input) = batch_challenges_fixed(headers, messages, pinned);
      let acc = StarkVerifier::messages_acc([0, 0, 0], messages, lch, fch);
      let total = verify_shards_fixed(headers, proofs, pinned, 0, input, z0, lch, fch, acc);
      assert_eq!(StarkVerifier::ext_is_zero(total), 1);
      StarkVerifier::batch_claims(headers)
    }

  inline fn verify_batch_at_fixed(idx: Field, len: Field, claims: Lists::List<Lists::List<UInt64::U64>>) -> Field {
      let (batch, stop) = ProofDeserialize::read_batch(idx, 1);
      assert_eq!(stop, idx + len);
      let found = verify_batch_fixed(batch);
      assert_eq!(StarkVerifier::assert_same_claims(found, claims), 1);
      1
    }
}
⟧

/-- Function overrides spliced into module `Aggregation` by `MultiStark.FixedIxvmKey` to
dispatch `kind = 0` (`IxVM`) child verifications and Shapes 10/12 (`aggr_range_leaf` /
`aggr_range_root`) through `FixedIxvmKey`, while leaving `kind = 1` and Shape 17 on the
generic `SystemDeserialize` / `StarkVerifier` path. -/
def aggregationFixedOverrides : Aiur.Modules.Program Nat := aiur⟦
module Aggregation {
  fn aggr_verify_child_fixed(ixvm_vk_addr: B2M16::Address64Ref, key: Field)
        -> Lists::List<Lists::List<UInt64::U64>> {
      FixedIxvmKey::assert_vk_digest(ixvm_vk_addr);
      let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, key));
      let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, key));
      let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
      let (claims, crest) = StarkVerifier::read_claims(cbytes);
      let Lists::Node::Nil = (*(crest));
      assert_eq!(FixedIxvmKey::verify_batch_at_fixed(idx, len, claims), 1);
      claims
    }

  fn aggr_child_check_env_digest(kind: Field, key: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 8]) -> [Field; 8] {
      let claim = match kind {
        0 => { aggr_only_claim(aggr_verify_child_fixed(ixvm_vk_addr, key)) } ,
        _ => {
          let sys = aggr_load_sys(kind, ixvm_vk_addr, self_vk_addr);
          aggr_only_claim(aggr_verify_child(sys, key)) } ,
      };
      assert_eq!(aggr_claim_field(claim, 0), 1,
        "aggr: child has the wrong claim channel");
      match kind {
        0 => {
          assert_eq!(Lists::length(claim), 10,
            "aggr: IxVM child must expose a 10-word verify_claim claim");
          assert_eq!(aggr_claim_field(claim, 1), verify_idx,
            "aggr: IxVM child has the wrong entrypoint");
          aggr_claim_digest(claim, 2) } ,
        _ => {
          assert_eq!(Lists::length(claim), 18,
            "aggr: recursive child must expose an 18-word ix_aggr claim");
          assert_eq!(aggr_claim_field(claim, 1), aggr_idx,
            "aggr: recursive child has the wrong entrypoint");
          aggr_assert_digest(aggr_claim_digest(claim, 2), allowed_digest);
          aggr_claim_digest(claim, 10) } ,
      }
    }

  fn aggr_verify_range_fixed(headers: Lists::List<ProofDeserialize::ShardHeader>,
        pinned: ProofDeserialize::OpenedRound,
        i: Field, shard: Field, n: Field, input: Bytes::Stream,
        z0: ProofDeserialize::Ext, lch: ProofDeserialize::Ext, fch: ProofDeserialize::Ext,
        acc: ProofDeserialize::Ext) -> (ProofDeserialize::Ext, Field) {
      match n {
        0 => { (acc, i) } ,
        _ => {
          let Lists::Node::Cons(h, hrest) = (*(headers));
          let Lists::Node::Cons(sp, sprest) = (*(pinned));
          let (p, j) = ProofDeserialize::read_proof(i);
          let r = FixedIxvmKey::verify_shard_fixed(h, shard, p, input, z0, lch, fch, sp);
          aggr_verify_range_fixed(hrest, sprest, j, shard + 1, n - 1, input, z0, lch, fch,
            Pcs::eg3_add(acc, r)) } ,
      }
    }

  fn aggr_range_leaf(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        out_claim_digest: [Field; 8]) -> () {
      FixedIxvmKey::assert_vk_digest(ixvm_vk_addr);
      let (d, lo_limb, hi_limb, r) = aggr_output_range(out_claim_digest);
      let (headers, messages, pinned) = aggr_load_preamble(0, d, 1);
      let (z0, lch, fch, input) = FixedIxvmKey::batch_challenges_fixed(headers, messages, pinned);
      assert_eq!(StarkVerifier::bytes8_le(lo_limb, hi_limb), 1,
        "aggr range: the range ends before it starts");
      let lo = UInt64::to_field(lo_limb);
      let n = UInt64::to_field(hi_limb) - lo;
      let (pidx, plen) = hint::<(Field, Field)>("stark.io.info", (0, 1));
      let (count, j) = ProofDeserialize::read_count_at(pidx);
      assert_eq!(count, n, "aggr range: proof count differs from the range");
      let (total, stop) = aggr_verify_range_fixed(Lists::drop(headers, lo), Lists::drop(pinned, lo), j, lo,
        n, input, z0, lch, fch, [0, 0, 0]);
      assert_eq!(stop, pidx + plen, "aggr range: trailing bytes after the proofs");
      assert_eq!(Pcs::eg3_eq(total, r), 1,
        "aggr range: residual sum differs from the statement");
      ()
    }

  fn aggr_range_root(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 8],
        out_claim_digest: [Field; 8]) -> () {
      let (d, lo, hi, r) = aggr_child_range(0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      FixedIxvmKey::assert_vk_digest(ixvm_vk_addr);
      let (headers, messages, pinned) = aggr_load_preamble(1, d, 1);
      let k = Lists::length(headers);
      assert_eq!(StarkVerifier::assert_shard_count_ok(k), 1);
      assert_eq!(FixedIxvmKey::assert_batch_bounds_fixed(headers), 1);
      assert_eq!(FixedIxvmKey::assert_row_budget_fixed(headers), 1);
      assert_eq!(UInt64::to_field(lo), 0,
        "aggr range: root range does not start at shard 0");
      assert_eq!(UInt64::to_field(hi), k,
        "aggr range: root range does not end at the last shard");
      assert_eq!(StarkVerifier::assert_closure_pairs(messages, 0, 0), 1);
      assert_eq!(FixedIxvmKey::assert_closure_widths_ok_fixed(headers, messages), 1);
      assert_eq!(FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed(headers), 1);
      let (_z0, lch, fch, _input) = FixedIxvmKey::batch_challenges_fixed(headers, messages, pinned);
      let total = StarkVerifier::messages_acc(r, messages, lch, fch);
      assert_eq!(StarkVerifier::ext_is_zero(total), 1, "aggr range: the batch does not balance");
      let claim = aggr_only_claim(StarkVerifier::batch_claims(headers));
      assert_eq!(Lists::length(claim), 10,
        "aggr range: batch must carry a 10-word verify_claim claim");
      assert_eq!(aggr_claim_field(claim, 0), 1,
        "aggr range: batch claim has the wrong channel");
      assert_eq!(aggr_claim_field(claim, 1), verify_idx,
        "aggr range: batch claim has the wrong entrypoint");
      aggr_assert_digest(aggr_claim_digest(claim, 2), out_claim_digest)
    }
}
⟧

end MultiStark.Source

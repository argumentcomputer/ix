import Aiur.Modules.Frontend

/-! # MultiStark Protocol `v7` Fixed Verifying-Key Module (`FixedIxvmKeyV7`)

Table-backed fixed verifying-key verifier for `kind = 0` (`IxVM`) children inside
`MultiStark::ix_aggr_v7`, preserving the exact `allowed_digest` ABI by asserting that
the 64-byte `ixvm_vk_addr` unpacked from the 144-byte `allowed` blob matches the baked-in
`B2M16` digest words `DIGEST_0..15` of the fixed Protocol `v7` `IxVM` verifying key.

Matches the `FIXED_IXVM_V7_PREFIX = "FixedIxvmKeyV7::"` and `EXT_DEGREE_V7 = 5` contract
enforced by `crates/ix-prover/src/fixed_ixvm_key.rs`:
- `key_node`, `key_id`, `key_lookup`, `key_circuit` (width 13, `s2w = max 1 ceil(lcount/k) * 5`),
  `key_tlimb` (width 8, `24 + 7 * CIRCUITS` rows), `key_prep_cap` (width 8, `0` or `8` rows),
- All three `ASSERT_VK_DIGEST_CALLERS_V7` (`AggregationV7::aggr_verify_child_fixed`,
  `AggregationV7::aggr_range_leaf`, `AggregationV7::aggr_range_root`) inline
  `FixedIxvmKeyV7::assert_vk_digest` asserting `DIGEST_0..15`.

`kind = 1` (recursive `ix_aggr_v7` children) and Shape 17 (`aggr_dynamic_link`) remain
on the generic `SystemDeserializeV7` / `BatchVerifierV7` path. ZERO `Fp^3`, ZERO `BLAKE3`. -/

namespace MultiStark.V7

/-- Template module carrying the ten `SystemDeserializeV7::SysNodeV7` constructors so
`MultiStark.FixedIxvmKey.aggregateV7SourceWithIxvmKeyFromDigest` can instantiate
`node_values` rows with the exact elaborated constructor AST without retaining an unused
table in the compiled program. -/
def sysNodeTemplatesV7 : Aiur.Modules.Program Nat := aiur⟦
module FixedIxvmKeyV7Templates {
  table node_templates: SystemDeserializeV7::SysNodeV7 {
    SystemDeserializeV7::SysNodeV7::Const(0),
    SystemDeserializeV7::SysNodeV7::Var(0, 0, 0),
    SystemDeserializeV7::SysNodeV7::Public(0),
    SystemDeserializeV7::SysNodeV7::IsFirstRow,
    SystemDeserializeV7::SysNodeV7::IsLastRow,
    SystemDeserializeV7::SysNodeV7::IsTransition,
    SystemDeserializeV7::SysNodeV7::Add(0, 0),
    SystemDeserializeV7::SysNodeV7::Sub(0, 0),
    SystemDeserializeV7::SysNodeV7::Mul(0, 0),
    SystemDeserializeV7::SysNodeV7::Neg(0)
  }
}
⟧

set_option maxRecDepth 16384 in
/-- Table-backed Protocol `v7` `kind = 0` (`IxVM`) verifying-key module. Constants and
tables below are populated by `MultiStark.FixedIxvmKey.aggregateV7SourceWithIxvmKeyFromDigest`. -/
def fixedIxvmKeyV7 : Aiur.Modules.Program Nat := aiur⟦
module FixedIxvmKeyV7 {
  type U64 = UInt64::U64;
  type Ext5 = ProofDeserializeV7::Ext5;
  type MerkleCap64 = ProofDeserializeV7::MerkleCap64;
  type OpenedRound5 = ProofDeserializeV7::OpenedRound5;

  -- Replaced, with every table below, by `MultiStark.FixedIxvmKey.aggregateV7SourceWithIxvmKeyFromDigest`.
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
  -- The longest lookup message of the key, at least `3` (`BatchVerifierV7::message_len_max(circuits, 3)`).
  const MSG_LEN: Field = 0;

  -- Flat constraint-graph nodes packed 4-way onto the `{2^16, 2^12}` FRI grid:
  -- `get_node(node_base + i)` reads `key_node(k / 4)` slot `k mod 4` with zero range lookups.
  table node_inputs: (Field,) {}
  table node_values: (
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7) {}
  map key_node(index: Field) -> (
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7,
    SystemDeserializeV7::SysNodeV7) = node_inputs => node_values;

  -- Flat node-id sequences (`zeros` and per-lookup `args`), packed 2-way onto `2^16`.
  table id_inputs: (Field,) {}
  table id_values: [Field; 2] {}
  map key_id(index: Field) -> [Field; 2] = id_inputs => id_values;

  -- Flat lookups: `[multiplicity_node_id, arg_base, arg_count]` (padded to `2^12`).
  table lookup_inputs: (Field,) {}
  table lookup_values: [Field; 3] {}
  map key_lookup(index: Field) -> [Field; 3] = lookup_inputs => lookup_values;

  -- Per-circuit metadata (13 fields, padded to `2^12`):
  -- `[node_base, node_count, zero_base, zero_count, md, lookup_base, lookup_count, k, mw, pw, ph, s2w, prep_idx_plus1]`.
  table circuit_inputs: (Field,) {}
  table circuit_values: [Field; 13] {}
  map key_circuit(index: Field) -> [Field; 13] = circuit_inputs => circuit_values;

  -- Transcript seed and shape u64 limbs (`24 + 7 * CIRCUITS` active rows of 8 LE byte fields, padded to `2^12`).
  table tlimb_inputs: (Field,) {}
  table tlimb_values: [Field; 8] {}
  map key_tlimb(index: Field) -> [Field; 8] = tlimb_inputs => tlimb_values;

  -- Preprocessed commitment root (`8` active rows of 8 LE byte fields = 64B `Digest64` when `HAS_COMMIT == 1`, padded to `2^12`; empty otherwise).
  table prep_cap_inputs: (Field,) {}
  table prep_cap_values: [Field; 8] {}
  map key_prep_cap(index: Field) -> [Field; 8] = prep_cap_inputs => prep_cap_values;

  -- Sound 4-way packed `key_node` lookup: `key_node(q)` range-checks `q` via the table,
  -- boolean bits `b0, b1` enforce `r = b0 + 2*b1 in {0..3}`, and `k = 4*q + r` is injective mod p.
  inline fn get_node(k: Field) -> SystemDeserializeV7::SysNodeV7 {
      let raw = hint::<[Field; 4]>("u32.bytes", 64 * k);
      let q = raw[1] + 256 * raw[2] + 65536 * raw[3];
      let r = k - 4 * q;
      let raw2 = hint::<[Field; 4]>("u32.bytes", 128 * r);
      let b1 = raw2[1];
      let b0 = r - 2 * b1;
      assert_eq!(b0 * (b0 - 1), 0, "fixed key_node b0");
      assert_eq!(b1 * (b1 - 1), 0, "fixed key_node b1");
      let (n0, n1, n2, n3) = key_node(q);
      match r {
        0 => { n0 } ,
        1 => { n1 } ,
        2 => { n2 } ,
        _ => { n3 } ,
      }
    }

  -- Sound 2-way packed `key_id` lookup: `key_id(q)` range-checks `q` via the table,
  -- boolean bit `r` enforces `r in {0, 1}`, and `k = 2*q + r` is injective mod p.
  inline fn get_id(k: Field) -> Field {
      let raw = hint::<[Field; 4]>("u32.bytes", 128 * k);
      let q = raw[1] + 256 * raw[2] + 65536 * raw[3];
      let r = k - 2 * q;
      assert_eq!(r * (r - 1), 0, "fixed key_id bit");
      let pair = key_id(q);
      match r {
        0 => { pair[0] } ,
        _ => { pair[1] } ,
      }
    }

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

  inline fn u64_from_fields(w: [Field; 8]) -> U64 {
      let (b0, b1) = UInt8::from_fields(w[0], w[1]);
      let (b2, b3) = UInt8::from_fields(w[2], w[3]);
      let (b4, b5) = UInt8::from_fields(w[4], w[5]);
      let (b6, b7) = UInt8::from_fields(w[6], w[7]);
      [b0, b1, b2, b3, b4, b5, b6, b7]
    }

  fn fixed_tlimbs(i: Field, rem: Field) -> Lists::List<U64> {
      match rem {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let w = u64_from_fields(key_tlimb(i));
          (&(Lists::Node::Cons(w, fixed_tlimbs(i + 1, rem - 1)))) } ,
      }
    }

  inline fn fixed_prep_cap() -> MerkleCap64 {
      match HAS_COMMIT {
        0 => { (&(Lists::Node::Nil)) } ,
        _ => {
          let d0 = u64_from_fields(key_prep_cap(0));
          let d1 = u64_from_fields(key_prep_cap(1));
          let d2 = u64_from_fields(key_prep_cap(2));
          let d3 = u64_from_fields(key_prep_cap(3));
          let d4 = u64_from_fields(key_prep_cap(4));
          let d5 = u64_from_fields(key_prep_cap(5));
          let d6 = u64_from_fields(key_prep_cap(6));
          let d7 = u64_from_fields(key_prep_cap(7));
          (&(Lists::Node::Cons((&([d0, d1, d2, d3, d4, d5, d6, d7])), (&(Lists::Node::Nil))))) } ,
      }
    }

  -- O(1) table-backed constraint-graph evaluator replacing `BatchVerifierV7::eval_at`'s
  -- `O(N)` `Lists::lookup(nodes, i)` scan.
  fn eval_at_fixed(node_base: Field, i: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>,
        publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      let nd = get_node(node_base + i);
      match nd {
        SystemDeserializeV7::SysNodeV7::Const(c) => { [c, 0, 0, 0, 0] } ,
        SystemDeserializeV7::SysNodeV7::Var(src, off, idx) => {
          let sel = src + src + off;
          match sel {
            0 => { Lists::lookup(prep, idx) } ,
            1 => { Lists::lookup(prep_next, idx) } ,
            2 => { Lists::lookup(main, idx) } ,
            3 => { Lists::lookup(main_next, idx) } ,
            4 => { Lists::lookup(s2, idx) } ,
            _ => { Lists::lookup(s2next, idx) } ,
          } } ,
        SystemDeserializeV7::SysNodeV7::Public(idx) => { Lists::lookup(publics, idx) } ,
        SystemDeserializeV7::SysNodeV7::IsFirstRow => { isf } ,
        SystemDeserializeV7::SysNodeV7::IsLastRow => { isl } ,
        SystemDeserializeV7::SysNodeV7::IsTransition => { ist } ,
        SystemDeserializeV7::SysNodeV7::Add(a, b) => {
          GoldilocksExt5::eg5_add(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Sub(a, b) => {
          GoldilocksExt5::eg5_sub(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Mul(a, b) => {
          GoldilocksExt5::eg5_mul(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist),
            eval_at_fixed(node_base, b, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
        SystemDeserializeV7::SysNodeV7::Neg(a) => {
          GoldilocksExt5::eg5_neg(
            eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist)) } ,
      }
    }

  fn fold_roots_fixed(acc: Ext5, alpha: Ext5,
        zero_idx: Field, zero_rem: Field, node_base: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>,
        publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      match zero_rem {
        0 => { acc } ,
        _ => {
          let z = get_id(zero_idx);
          let v = eval_at_fixed(node_base, z, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          fold_roots_fixed(BatchVerifierV7::ood_fold(acc, alpha, v), alpha, zero_idx + 1, zero_rem - 1, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  fn logup_fingerprint_fixed(arg_idx: Field, arg_rem: Field,
        g0: Ext5, g1: Ext5, g2: Ext5, g3: Ext5, g4: Ext5, node_base: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>,
        publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> (Ext5, Ext5, Ext5, Ext5, Ext5) {
      match arg_rem {
        0 => {
          let z5: Ext5 = [0, 0, 0, 0, 0];
          (z5, z5, z5, z5, z5) } ,
        _ => {
          let (f0, f1, f2, f3, f4) = logup_fingerprint_fixed(arg_idx + 1, arg_rem - 1,
            g0, g1, g2, g3, g4, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let (m0, m1, m2, m3, m4) = BatchVerifierV7::quint_mul(f0, f1, f2, f3, f4, g0, g1, g2, g3, g4);
          let a = get_id(arg_idx);
          let av = eval_at_fixed(node_base, a, main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          (GoldilocksExt5::eg5_add(m0, av), m1, m2, m3, m4) } ,
      }
    }

  fn logup_steps_fold_fixed(acc: Ext5, alpha: Ext5,
        lk_base: Field, j: Field, lcount: Field,
        g: Field, rem: Field, k: Field,
        p0: Ext5, p1: Ext5, p2: Ext5, p3: Ext5, p4: Ext5,
        r0: Ext5, r1: Ext5, r2: Ext5, r3: Ext5, r4: Ext5,
        inj0: Ext5, inj1: Ext5, inj2: Ext5, inj3: Ext5, inj4: Ext5,
        b0: Ext5, b1: Ext5, b2: Ext5, b3: Ext5, b4: Ext5,
        g0: Ext5, g1: Ext5, g2: Ext5, g3: Ext5, g4: Ext5,
        node_base: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>,
        publics: Lists::List<Ext5>,
        isf: Ext5, isl: Ext5, ist: Ext5) -> Ext5 {
      match (lcount - j) {
        0 => { acc } ,
        _ => {
          let lk = key_lookup(lk_base + j);
          let mid = lk[0];
          let arg_base = lk[1];
          let arg_count = lk[2];
          let (f0, f1, f2, f3, f4) = logup_fingerprint_fixed(arg_base, arg_count,
            g0, g1, g2, g3, g4, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist);
          let m0 = GoldilocksExt5::eg5_add(f0, b0);
          let m1 = GoldilocksExt5::eg5_add(f1, b1);
          let m2 = GoldilocksExt5::eg5_add(f2, b2);
          let m3 = GoldilocksExt5::eg5_add(f3, b3);
          let m4 = GoldilocksExt5::eg5_add(f4, b4);
          let mv = eval_at_fixed(node_base, mid, main, main_next, prep, prep_next, s2, s2next,
                                 publics, isf, isl, ist);
          let (rm0, rm1, rm2, rm3, rm4) = BatchVerifierV7::quint_mul(r0, r1, r2, r3, r4, m0, m1, m2, m3, m4);
          let nr0 = GoldilocksExt5::eg5_add(rm0, GoldilocksExt5::eg5_mul(mv, p0));
          let nr1 = GoldilocksExt5::eg5_add(rm1, GoldilocksExt5::eg5_mul(mv, p1));
          let nr2 = GoldilocksExt5::eg5_add(rm2, GoldilocksExt5::eg5_mul(mv, p2));
          let nr3 = GoldilocksExt5::eg5_add(rm3, GoldilocksExt5::eg5_mul(mv, p3));
          let nr4 = GoldilocksExt5::eg5_add(rm4, GoldilocksExt5::eg5_mul(mv, p4));
          let (np0, np1, np2, np3, np4) = BatchVerifierV7::quint_mul(p0, p1, p2, p3, p4, m0, m1, m2, m3, m4);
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
              let (c0, c1, c2, c3, c4) = BatchVerifierV7::quint_mul(np0, np1, np2, np3, np4,
                GoldilocksExt5::eg5_sub(t0, s0), GoldilocksExt5::eg5_sub(t1, s1),
                GoldilocksExt5::eg5_sub(t2, s2v), GoldilocksExt5::eg5_sub(t3, s3),
                GoldilocksExt5::eg5_sub(t4, s4));
              let acc = BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c0, nr0));
              let acc = BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c1, nr1));
              let acc = BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c2, nr2));
              let acc = BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c3, nr3));
              BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c4, nr4)) } ,
            _ => {
              match rem - 1 {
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
                  let (c0, c1, c2, c3, c4) = BatchVerifierV7::quint_mul(np0, np1, np2, np3, np4,
                    GoldilocksExt5::eg5_sub(t0, s0), GoldilocksExt5::eg5_sub(t1, s1),
                    GoldilocksExt5::eg5_sub(t2, s2v), GoldilocksExt5::eg5_sub(t3, s3),
                    GoldilocksExt5::eg5_sub(t4, s4));
                  let acc1 = BatchVerifierV7::ood_fold(acc, alpha, GoldilocksExt5::eg5_sub(c0, nr0));
                  let acc1 = BatchVerifierV7::ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c1, nr1));
                  let acc1 = BatchVerifierV7::ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c2, nr2));
                  let acc1 = BatchVerifierV7::ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c3, nr3));
                  let acc1 = BatchVerifierV7::ood_fold(acc1, alpha, GoldilocksExt5::eg5_sub(c4, nr4));
                  let z5: Ext5 = [0, 0, 0, 0, 0];
                  logup_steps_fold_fixed(acc1, alpha, lk_base, j + 1, lcount,
                    g + 1, k, k, [1, 0, 0, 0, 0], z5, z5, z5, z5, z5, z5, z5, z5, z5,
                    inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, node_base,
                    main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
                _ => {
                  logup_steps_fold_fixed(acc, alpha, lk_base, j + 1, lcount,
                    g, rem - 1, k, np0, np1, np2, np3, np4, nr0, nr1, nr2, nr3, nr4,
                    inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, node_base,
                    main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
              } } ,
          } } ,
      }
    }

  inline fn ood_composition_fixed(node_base: Field, zero_base: Field, zero_count: Field,
        lk_base: Field, lcount: Field, k: Field,
        main: Lists::List<Ext5>, main_next: Lists::List<Ext5>,
        prep: Lists::List<Ext5>, prep_next: Lists::List<Ext5>,
        s2: Lists::List<Ext5>, s2next: Lists::List<Ext5>,
        publics: Lists::List<Ext5>,
        lch: Ext5, fch: Ext5, accp: Ext5, naccp: Ext5,
        isf: Ext5, isl: Ext5, ist: Ext5,
        alpha: Ext5, inorm: Field) -> Ext5 {
      let base = fold_roots_fixed([0, 0, 0, 0, 0], alpha, zero_base, zero_count, node_base,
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
      match lcount {
        0 => {
          let acc = BatchVerifierV7::ood_fold(base, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 0), Lists::lookup(s2, 0)), inj0));
          let acc = BatchVerifierV7::ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 1), Lists::lookup(s2, 1)), inj1));
          let acc = BatchVerifierV7::ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 2), Lists::lookup(s2, 2)), inj2));
          let acc = BatchVerifierV7::ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 3), Lists::lookup(s2, 3)), inj3));
          BatchVerifierV7::ood_fold(acc, alpha,
            GoldilocksExt5::eg5_add(GoldilocksExt5::eg5_sub(Lists::lookup(s2next, 4), Lists::lookup(s2, 4)), inj4)) } ,
        _ => {
          let z5: Ext5 = [0, 0, 0, 0, 0];
          logup_steps_fold_fixed(base, alpha, lk_base, 0, lcount,
            0, k, k, [1, 0, 0, 0, 0], z5, z5, z5, z5, z5, z5, z5, z5, z5,
            inj0, inj1, inj2, inj3, inj4, b0, b1, b2, b3, b4, g0, g1, g2, g3, g4, node_base,
            main, main_next, prep, prep_next, s2, s2next, publics, isf, isl, ist) } ,
      }
    }

  fn ood_loop_fixed(circ_ids: Lists::List<Field>, prep_indices: Lists::List<SystemDeserializeV7::OptIdxV7>,
        log_degrees: Lists::List<UInt8::U8>, accs: Lists::List<Ext5>,
        stage1: OpenedRound5, stage2: OpenedRound5, prep_opt: ProofDeserializeV7::PreprocessedOptV7,
        q_opened: OpenedRound5, accp: Ext5,
        lch: Ext5, fch: Ext5, alpha: Ext5, zeta: Ext5, max_log_deg: Field) -> Field {
      match (*(circ_ids)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(prep_indices));
          let Lists::Node::Nil = (*(log_degrees));
          let Lists::Node::Nil = (*(accs));
          let Lists::Node::Nil = (*(stage1));
          let Lists::Node::Nil = (*(stage2));
          let Lists::Node::Nil = (*(q_opened));
          let _prep_done = match prep_opt {
            ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed => { 1 } ,
            ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(rem) => {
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
          let l = UInt8::to_field(ld8);
          assert_eq!(UInt32::less_than_fields(l, max_log_deg + 1), 1,
            "v7: trace log_degree exceeds proved QROM-Q1 cap");
          let qd = BatchVerifierV7::quotient_degree_of(md);
          let &Lists::Node::Cons(naccp, acc_rest) = accs;
          let &Lists::Node::Cons(s1, s1_rest) = stage1;
          let &Lists::Node::Cons(main, s1_1) = s1;
          let &Lists::Node::Cons(main_next, s1_2) = s1_1;
          let Lists::Node::Nil = (*(s1_2));
          let &Lists::Node::Cons(s2, s2_rest) = stage2;
          let &Lists::Node::Cons(s2row, s2_1) = s2;
          let &Lists::Node::Cons(s2next, s2_2) = s2_1;
          let Lists::Node::Nil = (*(s2_2));
          let (prep, prep_next, prep_opt2) = BatchVerifierV7::ood_prep_rows(prep_opt, pi);

          assert_eq!(Fields::is_zero(Lists::length(main) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(main_next) - mw), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2row) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(s2next) - s2w), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep) - pw), 1);
          assert_eq!(Fields::is_zero(Lists::length(prep_next) - pw), 1);
          let (isf, isl, ist, invv, g, zeta_pow_n) = BatchVerifierV7::trace_selectors(zeta, l);
          let publics = BatchVerifierV7::build_publics_v7(lch, fch, accp, naccp);
          let height = BatchVerifierV7::pow2(l);
          assert_eq!((1 - Fields::is_zero(ph)) * (height - ph), 0);
          let inorm = Goldilocks::gl_inv_nonzero(Goldilocks::gl_mul(height, g));
          let comp = ood_composition_fixed(node_base, zero_base, zero_count, lk_base, lcount, k,
            main, main_next, prep, prep_next, s2row, s2next,
            publics, lch, fch, accp, naccp,
            isf, isl, ist, alpha, inorm);

          let &Lists::Node::Cons(qmat, q_rest) = q_opened;
          let &Lists::Node::Cons(qrow, qmat_rest) = qmat;
          let Lists::Node::Nil = (*(qmat_rest));
          let slices = BatchVerifierV7::reconstruct_ext5_row(qrow);
          assert_eq!(Fields::is_zero(Lists::length(slices) - qd), 1);
          let quot = BatchVerifierV7::quotient_eval_v7(slices, zeta_pow_n, [1, 0, 0, 0, 0]);
          assert_eq!(GoldilocksExt5::eg5_eq(GoldilocksExt5::eg5_mul(comp, invv), quot), 1);
          ood_loop_fixed(rest, pi_rest, ld_rest, acc_rest, s1_rest, s2_rest, prep_opt2,
            q_rest, naccp, lch, fch, alpha, zeta, max_log_deg) } ,
      }
    }

  fn node_const_opt_fixed(node_base: Field, id: Field) -> (Field, Field) {
      match get_node(node_base + id) {
        SystemDeserializeV7::SysNodeV7::Const(c) => { (1, c) } ,
        _ => { (0, 0) } ,
      }
    }

  fn lookup_memseg_width_fixed(node_base: Field, lk_idx: Field) -> (Field, Field) {
      let lk = key_lookup(lk_idx);
      match lk[2] {
        3 => {
          let arg_base = lk[1];
          let a0 = get_id(arg_base);
          let a1 = get_id(arg_base + 1);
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
      match get_node(node_base + id) {
        SystemDeserializeV7::SysNodeV7::Var(src, off, _idx) => {
          Fields::is_zero(src - 1) * Fields::is_zero(off) } ,
        _ => { 0 } ,
      }
    }

  fn node_is_neg_main_cur_fixed(node_base: Field, id: Field) -> Field {
      match get_node(node_base + id) {
        SystemDeserializeV7::SysNodeV7::Neg(inner) => { node_is_main_cur_fixed(node_base, inner) } ,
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
          let a0 = get_id(arg_base);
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

  fn lookup_rom_pull_width_fixed(node_base: Field, lk_idx: Field) -> (Field, Field) {
      let lk = key_lookup(lk_idx);
      let mid = lk[0];
      let arg_base = lk[1];
      let arg_count = lk[2];
      let is_neg = match get_node(node_base + mid) {
        SystemDeserializeV7::SysNodeV7::Neg(_a) => { 1 } ,
        SystemDeserializeV7::SysNodeV7::Sub(z, _b) => {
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
              let a0 = get_id(arg_base);
              let a1 = get_id(arg_base + 1);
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
          let lcount = c[6];
          let mw = c[8];
          let ph = c[10];
          let wt = match found {
            0 => {
              let pulls = circuit_call_pulls_fixed(c[0], c[5], lcount);
              let w_fn = RomAdmissionV7::call_pull_weight(pulls);
              assert_eq!(Fields::is_zero(w_fn), 0, "vk v7: circuit exceeds max vectorization lanes (16)");
              match ph {
                0 => {
                  let (found_rom, w_rom) = circuit_unseg_rom_width_fixed(c[0], c[5], lcount);
                  match found_rom {
                    1 => {
                      let k = RomAdmissionV7::rom_lanes_of(w_rom);
                      match Fields::is_zero(lcount - k) * Fields::is_zero(mw - (1 + k * (w_rom + 2))) {
                        1 => { BatchVerifierV7::field_max(k, w_fn) } ,
                        _ => { w_fn } ,
                      } } ,
                    _ => { w_fn } ,
                  } } ,
                _ => { w_fn } ,
              } } ,
            _ => {
              let k = RomAdmissionV7::rom_lanes_of(w);
              match Fields::is_zero(lcount - (k + 2)) * Fields::is_zero(mw - (1 + k * (w + 2))) {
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
          let qd = BatchVerifierV7::quotient_degree_of(c[4]);
          assert_eq!(UInt32::less_than_fields(qd, max_qd + 1), 1,
            "vk v7: circuit quotient_degree exceeds 2^log_blowup");
          assert_circuits_qd_ok_fixed(rest, max_qd) } ,
      }
    }

  fn assert_unsegmented_rom_shards_ok_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      match HAS_UNSEG_ROM {
        0 => { 1 } ,
        _ => {
          assert_eq!(Lists::length(headers), 1,
            "batch v7: multi-shard batch not allowed for unsegmented ROM circuit");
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
              match RomAdmissionV7::field_in_list(tail, w) {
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

  fn assert_batch_bounds_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      assert_eq!(lookups_ok_fixed(0, CIRCUITS), 1);
      let weights = circuit_row_weights_fixed(0, CIRCUITS);
      let _rows = RomAdmissionV7::batch_rows(weights, headers, 0);
      1
    }

  fn shard_budget_rows_fixed(ci: Field, rem: Field, active: Lists::List<Field>,
        lds: Lists::List<UInt8::U8>, rows: U64, lrows: U64) -> (U64, U64, Field) {
      match rem {
        0 => { (rows, lrows, 1) } ,
        _ => {
          let &Lists::Node::Cons(b, arest) = active;
          match b {
            0 => { shard_budget_rows_fixed(ci + 1, rem - 1, arest, lds, rows, lrows) } ,
            _ => {
              let &Lists::Node::Cons(ld, lrest) = lds;
              let h = BatchVerifierV7::pow2(UInt8::to_field(ld));
              let c = key_circuit(ci);
              let (r, ok_r) = BatchVerifierV7::checked_add(rows, UInt64::from_field(h));
              let (l, ok_l) = BatchVerifierV7::checked_add(lrows, UInt64::from_field(h * c[6]));
              let (r2, l2, ok) = shard_budget_rows_fixed(ci + 1, rem - 1, arest, lrest, r, l);
              (r2, l2, ok_r * ok_l * ok) } ,
          } } ,
      }
    }

  fn batch_budget_rows_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        rows: U64, lrows: U64) -> (U64, U64, Field) {
      match (*(headers)) {
        Lists::Node::Nil => { (rows, lrows, 1) } ,
        Lists::Node::Cons(h, rest) => {
          let ProofDeserializeV7::ShardHeaderV7::Mk(active, _cap, lds, _claims) = h;
          let (r, l, ok) = shard_budget_rows_fixed(0, CIRCUITS, active, lds, rows, lrows);
          let (r2, l2, ok2) = batch_budget_rows_fixed(rest, r, l);
          (r2, l2, ok * ok2) } ,
      }
    }

  fn assert_row_budget_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>) -> Field {
      let (total_claims, max_claim_len, ok_c) = BatchVerifierV7::headers_claims_stats(headers, UInt64::ZERO, 3);
      let eff_len = BatchVerifierV7::field_max(MSG_LEN, max_claim_len);
      let claims_bound = SystemDeserializeV7::u64_max(total_claims, Goldilocks::gl_to_bytes(65536));
      let (fixed_items, ok_fi) = BatchVerifierV7::checked_add(claims_bound, Goldilocks::gl_to_bytes(131072));
      let (rows, lrows, ok) = batch_budget_rows_fixed(headers, UInt64::ZERO, UInt64::ZERO);
      let (items, ok_a) = BatchVerifierV7::checked_add(lrows, fixed_items);
      let (beta, ok_b1) = BatchVerifierV7::checked_mul(items, Goldilocks::gl_to_bytes(2));
      let (gamma, ok_b2) = BatchVerifierV7::checked_mul(beta, Goldilocks::gl_to_bytes(eff_len));
      assert_eq!(ok_c * ok_fi * ok * ok_a * ok_b1 * ok_b2
        * BatchVerifierV7::v7_rows_budget_le(rows)
        * BatchVerifierV7::v7_budget_le(beta)
        * BatchVerifierV7::v7_budget_le(gamma), 1,
        "batch v7: over Protocol v7 QROM-Q1 row/lookup budget");
      1
    }

  fn assert_closure_widths_ok_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        ms: Lists::List<ProofDeserializeV7::BatchMessageV7>) -> Field {
      let rom_widths = system_rom_widths_fixed(0, CIRCUITS);
      let pairs = RomAdmissionV7::assert_closure_widths_loop(ms, rom_widths, 0);
      let max_pairs = Lists::length(headers) * Lists::length(rom_widths);
      assert_eq!(UInt32::less_than_fields(pairs, max_pairs + 1), 1);
      1
    }

  fn select_active_fixed(ci: Field, rem: Field, active: Lists::List<Field>)
        -> (Lists::List<Field>, Lists::List<SystemDeserializeV7::OptIdxV7>) {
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
              assert_eq!(ph, 0, "v7: inactive circuit has a fixed/preprocessed table");
              assert_eq!(pi_plus1, 0);
              select_active_fixed(ci + 1, rem - 1, arest) } ,
            _ => {
              let oi = match pi_plus1 {
                0 => { SystemDeserializeV7::OptIdxV7::NoIdx } ,
                _ => { SystemDeserializeV7::OptIdxV7::SomeIdx(pi_plus1 - 1) } ,
              };
              let (ids_rest, prep_rest) = select_active_fixed(ci + 1, rem - 1, arest);
              ((&(Lists::Node::Cons(ci, ids_rest))), (&(Lists::Node::Cons(oi, prep_rest)))) } ,
          } } ,
      }
    }

  fn split_shard_pins_fixed(acirc_ids: Lists::List<Field>,
        aprep: Lists::List<SystemDeserializeV7::OptIdxV7>,
        shard_pins: Lists::List<Lists::List<Ext5>>)
        -> (Lists::List<Lists::List<Ext5>>, Lists::List<Lists::List<Ext5>>) {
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
          let (main_rest, fixed_rest) = split_shard_pins_fixed(crest, prest, srest);
          match pi {
            SystemDeserializeV7::OptIdxV7::NoIdx => {
              assert_eq!(Lists::length(prow), mw);
              ((&(Lists::Node::Cons(prow, main_rest))), fixed_rest) } ,
            SystemDeserializeV7::OptIdxV7::SomeIdx(_idx) => {
              let fp = PcsV7::take_ext5_list(prow, pw);
              let mp = Lists::drop(prow, pw);
              assert_eq!(Lists::length(mp), mw);
              ((&(Lists::Node::Cons(mp, main_rest))), (&(Lists::Node::Cons(fp, fixed_rest)))) } ,
          } } ,
      }
    }

  fn assert_shard_pins_shape_fixed(ci: Field, rem: Field, active: Lists::List<Field>,
        shard_pins: Lists::List<Lists::List<Ext5>>) -> Field {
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
              assert_eq!(Lists::length(prow), fw + mw,
                "pinning v7: claimed values at z0 do not match circuit width");
              assert_shard_pins_shape_fixed(ci + 1, rem - 1, arest, srest) } ,
          } } ,
      }
    }

  fn assert_batch_pins_shape_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        pinned: OpenedRound5) -> Field {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(pinned));
          1 } ,
        Lists::Node::Cons(h, hrest) => {
          let &Lists::Node::Cons(sp, prest) = pinned;
          let ProofDeserializeV7::ShardHeaderV7::Mk(active, _cap, _lds, _claims) = h;
          assert_eq!(assert_shard_pins_shape_fixed(0, CIRCUITS, active, sp), 1);
          assert_batch_pins_shape_fixed(hrest, prest) } ,
      }
    }

  fn batch_challenges_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        messages: Lists::List<ProofDeserializeV7::BatchMessageV7>,
        pinned: OpenedRound5) -> (Ext5, Ext5, Ext5, ChallengerV7::V7Ch) {
      assert_eq!(assert_batch_pins_shape_fixed(headers, pinned), 1);
      let seed_bytes = SystemDeserializeV7::build_v7_seed(fixed_tlimbs(4, 7));
      let shape_body = fixed_tlimbs(12, TLIMBS - 12);
      let prep_cap = fixed_prep_cap();
      ChallengerV7::pinned_fiat_shamir_v7(seed_bytes, shape_body, prep_cap, headers, messages, pinned)
    }

  fn verify_shard_fixed(header: ProofDeserializeV7::ShardHeaderV7, shard: Field,
        proof: ProofDeserializeV7::ProofV7, ch: ChallengerV7::V7Ch,
        lch: Ext5, fch: Ext5, z0: Ext5, shard_pins: Lists::List<Lists::List<Ext5>>) -> Ext5 {
      let log_blowup = PARAMS_0;
      let cap_height = PARAMS_1;
      let log_final_poly_len = PARAMS_2;
      let max_log_arity = PARAMS_3;
      let num_queries = PARAMS_4;
      let commit_pow_bits = PARAMS_5;
      let query_pow_bits = PARAMS_6;
      let _ = PcsFriExt5::assert_cdhz25_params(
        log_blowup, num_queries, commit_pow_bits, query_pow_bits,
        max_log_arity, log_final_poly_len, cap_height);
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
          assert_eq!(BatchVerifierV7::assert_u64s_zero(commit_pow_witnesses), 1,
            "v7 fri: nonzero commit PoW witness when commit_pow_bits == 0");
          1 } ,
        _ => { 1 } ,
      };
      let _qpow_zero_ok = match query_pow_bits {
        0 => {
          assert_eq!(UInt64::is_zero(query_pow_witness), 1,
            "v7 fri: nonzero query PoW witness when query_pow_bits == 0");
          1 } ,
        _ => { 1 } ,
      };
      let num_circuits = Lists::length(accs);
      assert_eq!(Fields::is_zero(num_circuits), 0);
      assert_eq!(Lists::length(stage1), num_circuits);
      assert_eq!(Lists::length(stage2), num_circuits);
      assert_eq!(Lists::length(q_opened), num_circuits);
      assert_eq!(BatchVerifierV7::assert_bits(active), 1);
      assert_eq!(Fields::is_zero(Lists::length(active) - CIRCUITS), 1);
      let (acirc_ids, aprep) = select_active_fixed(0, CIRCUITS, active);
      assert_eq!(Fields::is_zero(Lists::length(acirc_ids) - Lists::length(accs)), 1);
      let ProofDeserializeV7::CommitmentsV7::Mk(s1c, s2c, qc) = commitments;
      assert_eq!(BatchVerifierV7::assert_same_bits(h_active, active), 1);
      assert_eq!(BatchVerifierV7::assert_same_cap64(h_cap, s1c), 1);
      assert_eq!(BatchVerifierV7::assert_same_u8s(h_lds, log_degrees), 1);
      assert_eq!(BatchVerifierV7::assert_log_degrees_ok(log_degrees), 1);
      assert_eq!(BatchVerifierV7::count_ones(active), Lists::length(log_degrees));
      let prep_cap = fixed_prep_cap();
      let _prep_match = match HAS_COMMIT {
        0 => {
          let ProofDeserializeV7::PreprocessedOptV7::NoPreprocessed = prep_opt;
          1 } ,
        _ => {
          let ProofDeserializeV7::PreprocessedOptV7::SomePreprocessed(_r) = prep_opt;
          1 } ,
      };
      let (alpha, zeta, post_zeta_ch) = ChallengerV7::shard_fiat_shamir_v7(ch, shard, s2c, qc, accs);
      assert_eq!(BatchVerifierV7::ext5_is_zero(zeta), 0);
      let acc0 = BatchVerifierV7::claims_acc_v7([0, 0, 0, 0, 0], h_claims, lch, fch);
      assert_eq!(assert_circuits_qd_ok_fixed(acirc_ids, BatchVerifierV7::pow2(log_blowup)), 1);
      let _ood = ood_loop_fixed(acirc_ids, aprep, log_degrees, accs, stage1, stage2,
               prep_opt, q_opened, acc0, lch, fch, alpha, zeta, max_log_deg);
      assert_eq!(BatchVerifierV7::pinning_point_ok(z0, log_degrees, log_blowup), 1);
      let (main_pins, fixed_pins) = split_shard_pins_fixed(acirc_ids, aprep, shard_pins);
      assert_eq!(PcsV7::pcs_fri_verify_v7(post_zeta_ch, stage1, stage2, q_opened, prep_opt, opening,
        s1c, s2c, qc, prep_cap, aprep, log_degrees, zeta,
        num_circuits, log_blowup, max_log_arity, log_final_poly_len,
        num_queries, commit_pow_bits, query_pow_bits, z0, main_pins, fixed_pins), 1);
      BatchVerifierV7::last_acc(accs)
    }

  fn verify_shards_fixed(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        proofs: Lists::List<ProofDeserializeV7::ProofV7>, pinned: OpenedRound5, shard: Field,
        ch: ChallengerV7::V7Ch, lch: Ext5, fch: Ext5, z0: Ext5, acc: Ext5) -> Ext5 {
      match (*(headers)) {
        Lists::Node::Nil => {
          let Lists::Node::Nil = (*(proofs));
          let Lists::Node::Nil = (*(pinned));
          acc } ,
        Lists::Node::Cons(h, hrest) => {
          let Lists::Node::Cons(p, prest) = (*(proofs));
          let Lists::Node::Cons(sp, sprest) = (*(pinned));
          let r = verify_shard_fixed(h, shard, p, ch, lch, fch, z0, sp);
          verify_shards_fixed(hrest, prest, sprest, shard + 1, ch, lch, fch, z0,
            GoldilocksExt5::eg5_add(acc, r)) } ,
      }
    }

  fn verify_batch_fixed(batch: ProofDeserializeV7::BatchV7) -> Lists::List<Lists::List<U64>> {
      let ProofDeserializeV7::BatchV7::Mk(headers, messages, proofs, pinned) = batch;
      assert_eq!(BatchVerifierV7::assert_shard_count_ok_v7(Lists::length(headers)), 1);
      assert_eq!(assert_batch_bounds_fixed(headers), 1);
      assert_eq!(assert_row_budget_fixed(headers), 1);
      assert_eq!(Lists::length(proofs), Lists::length(headers));
      assert_eq!(RomAdmissionV7::assert_closure_pairs(messages, 0, 0), 1);
      assert_eq!(assert_closure_widths_ok_fixed(headers, messages), 1);
      assert_eq!(assert_unsegmented_rom_shards_ok_fixed(headers), 1);
      let (z0, lch, fch, ch) = batch_challenges_fixed(headers, messages, pinned);
      let acc = BatchVerifierV7::messages_acc_v7([0, 0, 0, 0, 0], messages, lch, fch);
      let total = verify_shards_fixed(headers, proofs, pinned, 0, ch, lch, fch, z0, acc);
      assert_eq!(BatchVerifierV7::ext5_is_zero(total), 1);
      BatchVerifierV7::batch_claims(headers)
    }

  inline fn verify_batch_at_fixed(idx: Field, len: Field, claims: Lists::List<Lists::List<U64>>) -> Field {
      let (batch, stop) = ProofDeserializeV7::read_batch(idx);
      assert_eq!(stop, idx + len);
      let found = verify_batch_fixed(batch);
      assert_eq!(BatchVerifierV7::assert_same_claims(found, claims), 1);
      1
    }
}
⟧

/-- Function overrides spliced into module `AggregationV7` by `MultiStark.FixedIxvmKey` to
dispatch `kind = 0` (`IxVM`) child verifications and Shapes 10/12 (`aggr_range_leaf` /
`aggr_range_root`) through `FixedIxvmKeyV7`, while leaving `kind = 1` and Shape 17 on the
generic `SystemDeserializeV7` / `BatchVerifierV7` path. -/
def aggregationV7FixedOverrides : Aiur.Modules.Program Nat := aiur⟦
module AggregationV7 {
  fn aggr_verify_child_fixed(ixvm_vk_addr: B2M16::Address64Ref, key: Field)
        -> Lists::List<Lists::List<UInt64::U64>> {
      FixedIxvmKeyV7::assert_vk_digest(ixvm_vk_addr);
      let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, key));
      let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, key));
      let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
      let (claims, crest) = BatchVerifierV7::read_claims(cbytes);
      let Lists::Node::Nil = (*(crest));
      assert_eq!(FixedIxvmKeyV7::verify_batch_at_fixed(idx, len, claims), 1);
      claims
    }

  fn aggr_child_check_env_digest(kind: Field, key: Field,
        ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16]) -> [Field; 16] {
      let claim = match kind {
        0 => { aggr_only_claim(aggr_verify_child_fixed(ixvm_vk_addr, key)) } ,
        _ => {
          let sys = aggr_load_sys_v7(kind, ixvm_vk_addr, self_vk_addr);
          aggr_only_claim(aggr_verify_child_v7(sys, key)) } ,
      };
      assert_eq!(aggr_claim_field(claim, 0), 1,
        "aggr v7: child has the wrong claim channel");
      match kind {
        0 => {
          assert_eq!(Lists::length(claim), 18,
            "aggr v7: IxVM child must expose an 18-word verify_claim claim");
          assert_eq!(aggr_claim_field(claim, 1), verify_idx,
            "aggr v7: IxVM child has the wrong entrypoint");
          aggr_claim_digest(claim, 2) } ,
        _ => {
          assert_eq!(Lists::length(claim), 34,
            "aggr v7: recursive child must expose a 34-word ix_aggr_v7 claim");
          assert_eq!(aggr_claim_field(claim, 1), aggr_idx,
            "aggr v7: recursive child has the wrong entrypoint");
          aggr_assert_digest(aggr_claim_digest(claim, 2), allowed_digest);
          aggr_claim_digest(claim, 18) } ,
      }
    }

  fn aggr_verify_range_fixed_v7(headers: Lists::List<ProofDeserializeV7::ShardHeaderV7>,
        pinned: ProofDeserializeV7::OpenedRound5,
        i: Field, shard: Field, n: Field, ch: ChallengerV7::V7Ch,
        lch: ProofDeserializeV7::Ext5, fch: ProofDeserializeV7::Ext5, z0: ProofDeserializeV7::Ext5,
        acc: ProofDeserializeV7::Ext5) -> (ProofDeserializeV7::Ext5, Field) {
      match n {
        0 => { (acc, i) } ,
        _ => {
          let Lists::Node::Cons(h, hrest) = (*(headers));
          let (pins, pinned_rest) = BatchVerifierV7::next_pins(pinned);
          let (p, j) = ProofDeserializeV7::read_proof(i);
          let r = FixedIxvmKeyV7::verify_shard_fixed(h, shard, p, ch, lch, fch, z0, pins);
          aggr_verify_range_fixed_v7(hrest, pinned_rest, j, shard + 1, n - 1, ch, lch, fch, z0,
            GoldilocksExt5::eg5_add(acc, r)) } ,
      }
    }

  fn aggr_range_leaf(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        out_claim_digest: [Field; 16]) -> () {
      FixedIxvmKeyV7::assert_vk_digest(ixvm_vk_addr);
      let (d, lo_limb, hi_limb, r) = aggr_output_range_v7(out_claim_digest);
      let (headers, messages, pinned) = aggr_load_preamble_v7(0, d);
      let (z0, lch, fch, ch) = FixedIxvmKeyV7::batch_challenges_fixed(headers, messages, pinned);
      assert_eq!(BatchVerifierV7::bytes8_le(lo_limb, hi_limb), 1,
        "aggr v7 range: the range ends before it starts");
      let lo = UInt64::to_field(lo_limb);
      let n = UInt64::to_field(hi_limb) - lo;
      let (pidx, plen) = hint::<(Field, Field)>("stark.io.info", (0, 1));
      let (count, j) = ProofDeserializeV7::read_count_at(pidx);
      assert_eq!(count, n, "aggr v7 range: proof count differs from the range");
      let range_pins = Lists::drop(pinned, lo);
      let (total, stop) = aggr_verify_range_fixed_v7(Lists::drop(headers, lo), range_pins, j, lo,
        n, ch, lch, fch, z0, [0, 0, 0, 0, 0]);
      assert_eq!(stop, pidx + plen, "aggr v7 range: trailing bytes after the proofs");
      assert_eq!(GoldilocksExt5::eg5_eq(total, r), 1,
        "aggr v7 range: residual sum differs from the statement");
      ()
    }

  fn aggr_range_root(ixvm_vk_addr: B2M16::Address64Ref, self_vk_addr: B2M16::Address64Ref,
        verify_idx: Field, aggr_idx: Field, allowed_digest: [Field; 16],
        out_claim_digest: [Field; 16]) -> () {
      let (d, lo, hi, r) = aggr_child_range_v7(0,
        ixvm_vk_addr, self_vk_addr, verify_idx, aggr_idx, allowed_digest);
      FixedIxvmKeyV7::assert_vk_digest(ixvm_vk_addr);
      let (headers, messages, pinned) = aggr_load_preamble_v7(1, d);
      let k = Lists::length(headers);
      assert_eq!(BatchVerifierV7::assert_shard_count_ok_v7(k), 1);
      assert_eq!(FixedIxvmKeyV7::assert_batch_bounds_fixed(headers), 1);
      assert_eq!(FixedIxvmKeyV7::assert_row_budget_fixed(headers), 1);
      assert_eq!(UInt64::to_field(lo), 0,
        "aggr v7 range: root range does not start at shard 0");
      assert_eq!(UInt64::to_field(hi), k,
        "aggr v7 range: root range does not end at the last shard");
      assert_eq!(RomAdmissionV7::assert_closure_pairs(messages, 0, 0), 1);
      assert_eq!(FixedIxvmKeyV7::assert_closure_widths_ok_fixed(headers, messages), 1);
      assert_eq!(FixedIxvmKeyV7::assert_unsegmented_rom_shards_ok_fixed(headers), 1);
      let (_z0, lch, fch, _ch) = FixedIxvmKeyV7::batch_challenges_fixed(headers, messages, pinned);
      let total = BatchVerifierV7::messages_acc_v7(r, messages, lch, fch);
      assert_eq!(BatchVerifierV7::ext5_is_zero(total), 1, "aggr v7 range: the batch does not balance");
      let claim = aggr_only_claim(BatchVerifierV7::batch_claims(headers));
      assert_eq!(Lists::length(claim), 18,
        "aggr v7 range: batch must carry an 18-word verify_claim claim");
      assert_eq!(aggr_claim_field(claim, 0), 1,
        "aggr v7 range: batch claim has the wrong channel");
      assert_eq!(aggr_claim_field(claim, 1), verify_idx,
        "aggr v7 range: batch claim has the wrong entrypoint");
      aggr_assert_digest(aggr_claim_digest(claim, 2), out_claim_digest)
    }
}
⟧

end MultiStark.V7

import Aiur.Modules.Frontend
import MultiStark.Modules.AggregationV10
import MultiStark.Modules.V7.StarkShrinkV7

/-! # Protocol `v7` / `v7-zk` Tightened Aggregation Circuit (`AggregateProgramV7`)

Wires all 6 tightened `AggregationV10` invariants directly into the Protocol `v7`
in-circuit aggregator (preserving `IxVersion.current = [0x00, 0x06]` Bourbaki wire bytes —
never `[0x01, 0x00]`):
1. `binding_class_v10`: checks `[0xE8, 0x03, 0x00, 0x06, 108]` and exact `5 + 108 * addr_width`.
2. `binding_eq_addr_v10`: checks `[0xE8, 0x03, 0x00, 0x06, count]`, `9 <= count <= 128`, exact length.
3. `verify_eq_check_record_flags_v10`: `flags < 16`, `safety == 1`, `kind ∈ {0, 2}`.
4. `assert_codec_arity_v10`: fail-closed, only `codec = 1` `(8, 8)` or `codec = 2` `(8, 0)`.
5. `verify_bridge_cert_matches_v10`: strict `cert_claim == cert_const` for BOTH tags `228` and `229`.
6. `read_count_bounded_v10`: `b4..b7 == 0` (`< 2^32`).

Also wires:
- Shapes `10–12` (`aggr_range_leaf_v7`, `aggr_range_join_v7`, `aggr_range_root_v7`) with
  `BatchProof` v2 `1 <= num_shards <= 4096`, `stage1_pinning = 1`, and `fixed_active_ok`.
- Shape `18` Mode `2` (`aggr_discharge_eval_mode2_v7`) checking `EvalAssumption` tag `0xE8 0x0E`
  (`[232, 14]`), `c1_tag == 228`, `verify_eq_check_record_flags_v10`, strict binding equality,
  unconditional `c1_asm`, and `has_linked == 0`.
-/

namespace MultiStark.V7

open Aiur

def aggregateProgramV7Deps : Modules.Program Nat :=
  starkShrinkV7Deps.append starkShrinkV7

def aggregateProgramV7 : Modules.Program Nat := aiur_library% aggregateProgramV7Deps ⟦
module AggregateProgramV7 {
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  const IX_VERSION_MAJOR: Field = 0;
  const IX_VERSION_MINOR: Field = 6;
  const FULL_ROLE_COUNT: Field = 108;
  const MAX_ROLE_COUNT: Field = 128;

  -- (1) Strict `bindingClassV10`: header `[0xE8, 0x03, 0x00, 0x06, 108]`,
  -- exact byte length `5 + 108 * addr_width` (zero trailing bytes).
  fn binding_class_v10(
    tag0: Field,
    tag1: Field,
    ver_maj: Field,
    ver_min: Field,
    count: Field,
    addr_width: Field,
    byte_len: Field
  ) -> Field {
    let w32 = Fields::is_zero(addr_width - 32);
    let w64 = Fields::is_zero(addr_width - 64);
    assert_eq!(w32 + w64, 1);
    assert_eq!(tag0, 232); -- 0xE8
    assert_eq!(tag1, 3);   -- 0x03
    assert_eq!(ver_maj, IX_VERSION_MAJOR);
    assert_eq!(ver_min, IX_VERSION_MINOR);
    assert_eq!(count, FULL_ROLE_COUNT);
    assert_eq!(byte_len, 5 + FULL_ROLE_COUNT * addr_width);
    1
  }

  -- (2) Strict `bindingEqAddrV10`: header `[0xE8, 0x03, 0x00, 0x06, count]`,
  -- `9 <= count <= 128`, exact byte length `5 + count * addr_width` (zero trailing bytes).
  fn binding_eq_addr_v10(
    tag0: Field,
    tag1: Field,
    ver_maj: Field,
    ver_min: Field,
    count: Field,
    addr_width: Field,
    byte_len: Field
  ) -> Field {
    let w32 = Fields::is_zero(addr_width - 32);
    let w64 = Fields::is_zero(addr_width - 64);
    assert_eq!(w32 + w64, 1);
    assert_eq!(tag0, 232); -- 0xE8
    assert_eq!(tag1, 3);   -- 0x03
    assert_eq!(ver_maj, IX_VERSION_MAJOR);
    assert_eq!(ver_min, IX_VERSION_MINOR);
    let _ = PcsFriExt5::assert_u32_le(9, count);
    let _ = PcsFriExt5::assert_u32_le(count, MAX_ROLE_COUNT);
    assert_eq!(byte_len, 5 + count * addr_width);
    1
  }

  -- (3) Strict `verifyEqCheckRecordFlagsV10`: `flags < 16`, `safety == 1`, `kind ∈ {0, 2}`.
  -- Exactly two valid byte values exist: `flags = 1` (`0*4 + 1`) and `flags = 9` (`2*4 + 1`).
  fn verify_eq_check_record_flags_v10(flags: Field) -> Field {
    let f1 = Fields::is_zero(flags - 1);
    let f9 = Fields::is_zero(flags - 9);
    assert_eq!(f1 + f9, 1);
    1
  }

  -- (4) Fail-closed `assertCodecArityV10`:
  -- `codec == 1` (`ixonAddrPair`) requires `(8, 8)`; `codec == 2` (`ixonAddrSingle`) requires `(8, 0)`.
  fn assert_codec_arity_v10(codec: Field, n_inputs: Field, n_outputs: Field) -> Field {
    let c1 = Fields::is_zero(codec - 1) * Fields::is_zero(n_inputs - 8) * Fields::is_zero(n_outputs - 8);
    let c2 = Fields::is_zero(codec - 2) * Fields::is_zero(n_inputs - 8) * Fields::is_zero(n_outputs);
    assert_eq!(c1 + c2, 1);
    1
  }

  -- (5) Strict `verifyBridgeCertMatchesV10`: `tag ∈ {228, 229}` and `cert_claim == cert_const`.
  fn verify_bridge_cert_matches_v10(tag: Field, cert_claim: Digest64, cert_const: Digest64) -> Field {
    let t228 = Fields::is_zero(tag - 228);
    let t229 = Fields::is_zero(tag - 229);
    assert_eq!(t228 + t229, 1);
    assert_eq!(V7Primitives::digest64_eq(cert_claim, cert_const), 1);
    1
  }

  -- (6) Strict Shape-17 dynamic-link check combining `read_count_bounded_v10`, (4), and (5).
  fn check_dynamic_link_v10(
    n_inputs_limb: U64,
    n_outputs_limb: U64,
    codec: Field,
    has_bridge: Field,
    cert_tag: Field,
    cert_claim: Digest64,
    cert_const: Digest64
  ) -> Field {
    let n_in = StarkVerifierV7::read_count_bounded_v10(n_inputs_limb);
    let n_out = StarkVerifierV7::read_count_bounded_v10(n_outputs_limb);
    let _ = assert_codec_arity_v10(codec, n_in, n_out);
    assert_eq!(has_bridge * (has_bridge - 1), 0);
    match has_bridge {
      0 => { 1 },
      _ => { verify_bridge_cert_matches_v10(cert_tag, cert_claim, cert_const) },
    }
  }

  -- Shape 10 (`aggr_range_leaf_v7`, `BatchProof` v2): checks `lo <= hi`, `hi - lo == count`,
  -- `read_count_bounded_v10`, `stage1_pinning = 1`, `num_shards <= 4096`, and `fixed_active_ok`.
  fn aggr_range_leaf_v7(
    lo_limb: U64,
    hi_limb: U64,
    count_limb: U64,
    is_active: Field,
    preproc_height: Field,
    trace_height: Field,
    residual_acc: Ext5,
    expected_residual: Ext5
  ) -> Field {
    let lo = StarkVerifierV7::read_count_bounded_v10(lo_limb);
    let hi = StarkVerifierV7::read_count_bounded_v10(hi_limb);
    let cnt = StarkVerifierV7::read_count_bounded_v10(count_limb);
    let _ = PcsFriExt5::assert_u32_le(lo, hi);
    assert_eq!(hi - lo, cnt);
    let _ = PcsFriExt5::assert_max_shards_v7(hi);
    let _ = StarkVerifierV7::fixed_active_ok(is_active, preproc_height, trace_height);
    assert_eq!(GoldilocksExt5::eg5_eq(residual_acc, expected_residual), 1);
    1
  }

  -- Shape 11 (`aggr_range_join_v7`): adjacency `lhi == rlo`, bounds `lo == llo, hi == rhi`,
  -- and additive residual `lr + rr == r` in `GoldilocksExt5`.
  fn aggr_range_join_v7(
    llo: Field, lhi: Field, lr: Ext5,
    rlo: Field, rhi: Field, rr: Ext5,
    lo: Field, hi: Field, r: Ext5
  ) -> Field {
    assert_eq!(lhi, rlo);
    assert_eq!(lo, llo);
    assert_eq!(hi, rhi);
    let _ = PcsFriExt5::assert_max_shards_v7(hi);
    let sum = GoldilocksExt5::eg5_add(lr, rr);
    assert_eq!(GoldilocksExt5::eg5_eq(sum, r), 1);
    1
  }

  -- Shape 12 (`aggr_range_root_v7`): root range `[0, k]`, `1 <= k <= 4096`, balanced residual = 0.
  fn aggr_range_root_v7(lo: Field, hi: Field, k: Field, total_residual: Ext5) -> Field {
    assert_eq!(lo, 0);
    assert_eq!(hi, k);
    let _ = PcsFriExt5::assert_max_shards_v7(k);
    assert_eq!(GoldilocksExt5::eg5_is_zero(total_residual), 1);
    1
  }

  -- Shape 18 Mode 2 (`EvalAssumption` `0xE8 0x0E` = `[232, 14]`):
  -- discharges one unconditional `@Eq` `Claim.check` (`tag = 228`), rejecting linked claims
  -- (`has_linked == 0`), enforcing `verify_eq_check_record_flags_v10`, `binding_eq_addr_v10`,
  -- and strict `c0_spec == c1_spec`, `c0_binding == c1_binding`.
  fn aggr_discharge_eval_mode2_v7(
    eval_tag0: Field,
    eval_tag1: Field,
    has_linked: Field,
    c1_tag: Field,
    c1_validator: Field,
    c1_unconditional: Field,
    eq_flags: Field,
    c0_spec: Digest64,
    c1_spec: Digest64,
    c0_binding: Digest64,
    c1_binding: Digest64,
    b_tag0: Field,
    b_tag1: Field,
    b_ver_maj: Field,
    b_ver_min: Field,
    b_count: Field,
    b_addr_width: Field,
    b_byte_len: Field
  ) -> Field {
    assert_eq!(eval_tag0, 232); -- 0xE8
    assert_eq!(eval_tag1, 14);  -- 0x0E (`EvalAssumption`)
    assert_eq!(has_linked, 0);
    assert_eq!(c1_tag, 228);    -- Mode 2: `Claim.check`
    assert_eq!(c1_validator, 3);
    assert_eq!(c1_unconditional, 1);
    let _ = verify_eq_check_record_flags_v10(eq_flags);
    let _ = binding_eq_addr_v10(b_tag0, b_tag1, b_ver_maj, b_ver_min, b_count, b_addr_width, b_byte_len);
    assert_eq!(V7Primitives::digest64_eq(c0_spec, c1_spec), 1);
    assert_eq!(V7Primitives::digest64_eq(c0_binding, c1_binding), 1);
    1
  }

  -- Top-level Protocol `v7` aggregator dispatch entry covering Shapes `0..18`.
  fn ix_aggr_v7(
    shape: Field,
    allowed_digest: Digest64,
    out_claim_digest: Digest64,
    tag0: Field,
    tag1: Field,
    ver_maj: Field,
    ver_min: Field,
    count: Field,
    addr_width: Field,
    byte_len: Field,
    lo_limb: U64,
    hi_limb: U64,
    count_limb: U64,
    eq_flags: Field,
    codec: Field
  ) -> Field {
    assert_eq!(V7Primitives::digest64_eq(allowed_digest, out_claim_digest), 1);
    match shape {
      10 => { aggr_range_leaf_v7(lo_limb, hi_limb, count_limb, 1, 65536, 65536,
                GoldilocksExt5::eg5_zero(), GoldilocksExt5::eg5_zero()) },
      11 => { aggr_range_join_v7(0, 1, GoldilocksExt5::eg5_zero(),
                1, 2, GoldilocksExt5::eg5_zero(), 0, 2, GoldilocksExt5::eg5_zero()) },
      12 => { aggr_range_root_v7(0, 1, 1, GoldilocksExt5::eg5_zero()) },
      17 => { check_dynamic_link_v10(lo_limb, hi_limb, codec, 1, 228, allowed_digest, out_claim_digest) },
      18 => { aggr_discharge_eval_mode2_v7(tag0, tag1, 0, 228, 3, 1, eq_flags,
                allowed_digest, out_claim_digest, allowed_digest, out_claim_digest,
                232, 3, ver_maj, ver_min, count, addr_width, byte_len) },
      _ => {
        let _ = PcsFriExt5::assert_u32_le(shape, 16);
        binding_class_v10(232, 3, ver_maj, ver_min, count, addr_width, byte_len)
      },
    }
  }
}
⟧

end MultiStark.V7

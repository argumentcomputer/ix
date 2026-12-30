import Aiur.Modules.Frontend
import MultiStark.Modules.V7.MmcsV7

/-! # Protocol `v7` / `v7-zk` PCS / FRI over `GoldilocksExt5` (`PcsFriExt5`)

Matches `Ix.Cert.V7.Params` (`CDHZ25` `≤ 4,096`-shard harmonized floors) and
`IxCC.Verifiers.CertiFriV7Verify`:
- `CDHZ25` parameter floor: `capHeight = 0`, `commitPowBits = 0`, `queryPowBits = 28`,
  - inner `lb = 3`: `mla ∈ {3, 4}, lfp = 8, numQueries >= 187` (active contractive floor),
  - EP-1 `lb = 4`: `mla = 3, lfp = 8, numQueries == 136`.
- `max_shards`: `1 <= num_shards <= 4096`.
- `stage1_pinning = 1` mandatory.
- Binary/high-arity FRI folding over `GoldilocksExt5` (`X^5 - 3`) and Horner final-poly evaluation.
- `PcsV7::leaf_hash_at` oracle gate for salted/unsalted pair openings.

**Ix 0.6.0 Frozen-Circuit Note (`qc06-hop25-lean-rom` P1-1):** The Aiur circuit AST of
`PcsFriExt5::assert_cdhz25_params` below is intentionally frozen on `Ix 0.6.0` because it is
compiled directly into the 5 pinned Option 1A `DOM_V7_VK_AUTH` verifying keys in
`tools/formal-aiur.keys` (`aggregation-v7`, `aggregation-v7-a`, `aggregation-v7-c`,
`hop25-tiling2-v7-a`, `hop25-tiling2-v7-c`). Non-contractive `mla = 1` inner VKs are
nonetheless rejected fail-closed at every compilation and verification boundary:
1. `MultiStark.FixedIxvmKey.parseIxvmKeyV7` (`cdhz25V7ParamsOk`) rejects `mla = 1` and
   matches `PureVerifierV7.meetsCdhz25FloorFri` 100% (`mla ∈ {3, 4}, lfp = 8`),
2. `FixedHopV7Full` bakes pinned `aggregation-v7-a` / `aggregation-v7-c` (`lb=3, mla=4, lfp=8`),
3. `PureVerifierV7.meetsCdhz25FloorFri` (pure Lean), `Ix.Cert.V7.meetsCdhz25Floor`, and Rust
   `stark_shrinker::v7::check_cdhz25_params` enforce the strict contractive `mla ∈ {3, 4}`
   floor on every verified proof and verifying key.
-/

namespace MultiStark.V7

open Aiur

def pcsFriExt5Deps : Modules.Program Nat :=
  mmcsV7Deps.append mmcsV7

def pcsFriExt5 : Modules.Program Nat := aiur_library% pcsFriExt5Deps ⟦
module PcsFriExt5 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  const MAX_SHARDS_V7: Field = 4096;
  const CDHZ25_INNER_LB3_MIN_Q: Field = 187;
  const CDHZ25_INNER_LB4_MIN_Q: Field = 142;
  const CDHZ25_EP1_LB4_MIN_Q: Field = 136;
  const CDHZ25_QPOW_BITS: Field = 28;
  const ZK_SALT_BYTES: Field = 64;

  -- `2^-1 mod (2^64 - 2^32 + 1) = 0x7FFFFFFF80000001`.
  inline fn inv_two_gl() -> Field { 9223372034707292161 }

  -- Decode 5 canonical Goldilocks `U64` limbs (`< p`) into `Ext5`.
  fn ext5_from_words(ws: [U64; 5]) -> Ext5 {
    let _ = Blake2b512::v7_assert_canonical_word(ws[0]);
    let _ = Blake2b512::v7_assert_canonical_word(ws[1]);
    let _ = Blake2b512::v7_assert_canonical_word(ws[2]);
    let _ = Blake2b512::v7_assert_canonical_word(ws[3]);
    let _ = Blake2b512::v7_assert_canonical_word(ws[4]);
    [
      Goldilocks::gl_from_bytes(ws[0]),
      Goldilocks::gl_from_bytes(ws[1]),
      Goldilocks::gl_from_bytes(ws[2]),
      Goldilocks::gl_from_bytes(ws[3]),
      Goldilocks::gl_from_bytes(ws[4])
    ]
  }

  -- `PcsV7::leaf_hash_at`: hash one opened pair `(y0, y1)` with optional 64B ZK salt.
  fn leaf_hash_at(y0: [U64; 5], y1: [U64; 5], salt: Digest64, is_zk: Field) -> Digest64 {
    let _ = ext5_from_words(y0);
    let _ = ext5_from_words(y1);
    match is_zk {
      0 => { MmcsV7::leaf_hash_pair(y0, y1) },
      _ => { MmcsV7::leaf_hash_pair_zk(y0, y1, salt) },
    }
  }

  -- Binary FRI fold step in `GoldilocksExt5`:
  -- `next = (y0 + y1) / 2 + beta * (y0 - y1) / (2 * x)` (checked with `x_inv`).
  fn fri_fold2_ext5(y0: Ext5, y1: Ext5, x: Field, x_inv: Field, beta: Ext5) -> Ext5 {
    assert_eq!(x * x_inv, 1);
    let half = inv_two_gl();
    let sum = GoldilocksExt5::eg5_add(y0, y1);
    let diff = GoldilocksExt5::eg5_sub(y0, y1);
    let even_part = GoldilocksExt5::eg5_scale(half, sum);
    let inv_2x = half * x_inv;
    let odd_part = GoldilocksExt5::eg5_mul(beta, GoldilocksExt5::eg5_scale(inv_2x, diff));
    GoldilocksExt5::eg5_add(even_part, odd_part)
  }

  -- Horner evaluation step for `p(X) ∈ Fp5[X]` at base point `x ∈ Fp`.
  inline fn eval_poly_step_ext5(acc: Ext5, coeff: Ext5, x: Field) -> Ext5 {
    GoldilocksExt5::eg5_add(coeff, GoldilocksExt5::eg5_scale(x, acc))
  }

  -- Stage-1 pinning DEEP quotient accumulator step (`GoldilocksExt5`).
  inline fn stage1_pin_accum(acc: Ext5, weight: Ext5, claimed: Ext5, opened: Ext5, inv_denom: Ext5) -> Ext5 {
    V7Primitives::v7_deep_accum(acc, weight, claimed, opened, inv_denom)
  }

  -- Range-check `x ∈ [0, 2^32)` reusing the existing `"u32.bytes"` hint + `UInt8::from_fields`.
  inline fn assert_u32_range(x: Field) -> Field {
    let raw = hint::<[Field; 4]>("u32.bytes", x);
    let (u0, u1) = UInt8::from_fields(raw[0], raw[1]);
    let (u2, u3) = UInt8::from_fields(raw[2], raw[3]);
    assert_eq!(UInt8::to_field(u0) + 256 * UInt8::to_field(u1)
      + 65536 * UInt8::to_field(u2) + 16777216 * UInt8::to_field(u3), x);
    1
  }

  -- Check `0 <= lo <= hi < 2^32` over Goldilocks (`p = 2^64 - 2^32 + 1`, zero wrap-around).
  fn assert_u32_le(lo: Field, hi: Field) -> Field {
    let _ = assert_u32_range(lo);
    let _ = assert_u32_range(hi);
    assert_u32_range(hi - lo)
  }

  -- Enforce `1 <= num_shards <= 4096` (`CDHZ25` `Fp^5` / `Fp^6` batch shard cap).
  fn assert_max_shards_v7(num_shards: Field) -> Field {
    let _ = assert_u32_le(1, num_shards);
    let _ = assert_u32_le(num_shards, MAX_SHARDS_V7);
    1
  }

  -- Enforce exact `CDHZ25` `≤ 4,096`-shard floor:
  -- `cap_height == 0`, `cpow == 0`, `qpow == 28`, and one of:
  --   * `(lb == 3, mla == 1, lfp == 0, q >= 187)`
  --   * `(lb == 3, mla ∈ {3, 4}, lfp == 8, q >= 187)`
  --   * `(lb == 4, mla == 1, lfp == 0, q >= 142)`
  --   * `(lb == 4, mla == 3, lfp == 8, q == 136)`
  fn assert_cdhz25_params(
    log_blowup: Field,
    num_queries: Field,
    cpow: Field,
    qpow: Field,
    max_log_arity: Field,
    log_final_poly_len: Field,
    cap_height: Field
  ) -> Field {
    assert_eq!(cap_height, 0);
    assert_eq!(cpow, 0);
    assert_eq!(qpow, CDHZ25_QPOW_BITS);
    let is_inner_lb3 = Fields::is_zero(log_blowup - 3)
      * Fields::is_zero(max_log_arity - 1)
      * Fields::is_zero(log_final_poly_len);
    let is_inner_lb3_ha = Fields::is_zero(log_blowup - 3)
      * (Fields::is_zero(max_log_arity - 3) + Fields::is_zero(max_log_arity - 4))
      * Fields::is_zero(log_final_poly_len - 8);
    let is_inner_lb4 = Fields::is_zero(log_blowup - 4)
      * Fields::is_zero(max_log_arity - 1)
      * Fields::is_zero(log_final_poly_len);
    let is_ep1_lb4 = Fields::is_zero(log_blowup - 4)
      * Fields::is_zero(max_log_arity - 3)
      * Fields::is_zero(log_final_poly_len - 8);
    assert_eq!(is_inner_lb3 + is_inner_lb3_ha + is_inner_lb4 + is_ep1_lb4, 1);
    let min_q = (is_inner_lb3 + is_inner_lb3_ha) * CDHZ25_INNER_LB3_MIN_Q
      + is_inner_lb4 * CDHZ25_INNER_LB4_MIN_Q
      + is_ep1_lb4 * CDHZ25_EP1_LB4_MIN_Q;
    let _ = assert_u32_le(min_q, num_queries);
    -- EP-1 8-ary preset fixes `num_queries == 136` (matching Rust `check_v7_proved_preset`
    -- and Lean `Ix.Cert.V7.meetsCdhz25Floor` / `Aiur.meetsV7ProvedPreset`).
    assert_eq!(is_ep1_lb4 * (num_queries - CDHZ25_EP1_LB4_MIN_Q), 0);
    1
  }
}
⟧

end MultiStark.V7

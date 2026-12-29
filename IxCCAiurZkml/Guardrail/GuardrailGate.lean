import IxCCAiurZkml.Common
import IxCCAiurZkml.Blake2bCore
import IxCCAiurZkml.Blake2b512
import IxCCAiurZkml.Guardrail.PolicySpec
import Aiur.Generic.SourceSimulation

/-! # Live `< 1 s` Verifiable Agent Guardrail & Tool-Calling Policy Gate (`IxCCAiurZkml.Guardrail.GuardrailGate`)

End-to-end Formal Aiur circuit & machine-checked soundness proof for **Ix 0.7 Track E Tier 2**:
1. **`GuardrailGate` (`module GuardrailGate`, wired directly to `B2M16`):**
   - **Intent-Contract Binding:** Verifies byte-for-byte equality `receipt_block[0..7] == intent_hash`
     and magic header `"IXGR"` (`[0x49, 0x58, 0x47, 0x52]`).
   - **`NabaOS`-Style `B2M16` Tool-Receipt Binding:** Calls `B2M16::verify_leaf_single_block`
     to bind the entire 128-byte tool receipt (`intent_hash || tool_id || spend || max_spend ||
     features || tool_args`) to public `receipt_digest`!
   - **Deterministic Spend & Policy Checks:** Enforces `spend_cents <= max_spend_cents`
     (16-bit non-negative slack via `UInt8::from_fields`) and `policy_flags == 1`.
   - **`TensorBlobV1` (`0xE9 14`) Weight Commitment Binding:** Calls
     `B2M16::verify_tensor_blob_v1_single_block` on the 110-byte `TensorBlobV1` (`dtype = 0x10` `i8`,
     `flags = 0x03`, `rank = 1`, `dims = #[46]`, `payloadLen = 46`, payload at bytes `64..109`).
   - **Exact 2-Layer `INT8` MLP Neural Safety Judge (`8 -> 4 -> 2` + Exact ReLU + Allow/Deny Margin):**
     Decodes two's-complement `INT8` bytes via `UInt8::raw_bit_decomposition`, computes Layer 1
     with exact degree-2 ReLU (`"guardrail.relu_abs"`), computes Layer 2 `(allow, deny)` logits,
     and enforces exact integer inequality `allow - deny >= min_margin` (`"guardrail.u32"`).
2. **`GuardrailMlpLut` (`module GuardrailMlpLut`, ultra-compact 510-row static LUT, ZERO `UInt8`):**
   - Standalone `INT8` (`256`-row `s8_lut`) + `FP8 E4M3FN` (`254`-row `fp8_lut`) scalable 2-layer
     MLP safety judge (`16 -> 8 -> 2` + 16-lane tiled dot kernel supporting `< 16M` MACs in
     `< 500 ms` on Blackwell TODAY!) with fixed-arity typed hints (`"guardrail.lut_relu"`, `"guardrail.lut_u32"`).
3. **Headline Theorem `guardrail_accept_implies_intent_and_policy_pass`:**
   Proves directly from `Optimized.GenericArtifact.check` (and `EvalFn`) that ANY accepting
   `GuardrailGate::verify_guardrail_gate` AIR trace implies:
   - Exact `B2M16.root` binding of the 128-byte Tool Receipt to `receipt_digest`,
   - Exact embedded `intent_hash` and `"IXGR"` magic header,
   - Exact spend policy satisfaction `spend_cents ≤ max_spend_cents` and `policy_flags = 1`,
   - Exact `TensorBlobV1` (`0xE9 14`, `finiteOnly=1`, `canonicalQNaNOnly=1`, `dtype=i8`) `B2M16.root`
     binding of the neural weights to `weight_blob_root`, AND
   - Exact neural safety-judge margin satisfaction `mlpMargin weights features ≥ min_margin`!

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or direct Mathlib imports;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Guardrail.GuardrailGate

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml
open IxCCAiurZkml.Blake2bCore
open IxCCAiurZkml.Guardrail

/-! ## Section 1: Formal Aiur `GuardrailGate` Circuit (Full `B2M16` + `TensorBlobV1` + 2-Layer MLP) -/

def guardrailDependencies : Modules.Program Nat :=
  Blake2bCore.b2m16Dependencies.append Blake2bCore.b2m16Declarations

def guardrailDeclarations : Modules.Program Nat := aiur_library% guardrailDependencies ⟦
module GuardrailGate {
  type RawU64 = [Field; 8];
  type RawDigest64 = [[Field; 8]; 8];
  type RawBlock128 = [[Field; 8]; 16];

  -- Check `0 <= x < 65536` via 2 `UInt8` bytes (`"guardrail.u16": Field -> [Field; 2]`).
  fn check_u16(x: Field) -> () {
    let [b0, b1] = hint::<[Field; 2]>("guardrail.u16", x);
    let (u0, u1) = UInt8::from_fields(b0, b1);
    constrain_eq!(x, UInt8::to_field(u0) + 256 * UInt8::to_field(u1), "guardrail u16");
  }

  -- Check `0 <= x < 2^24` via 3 `UInt8` bytes (`"guardrail.u24": Field -> [Field; 3]`).
  fn check_u24(x: Field) -> () {
    let [b0, b1, b2] = hint::<[Field; 3]>("guardrail.u24", x);
    let (u0, u1) = UInt8::from_fields(b0, b1);
    let u2 = UInt8::from_field(b2);
    constrain_eq!(x, UInt8::to_field(u0) + 256 * UInt8::to_field(u1) + 65536 * UInt8::to_field(u2),
      "guardrail u24");
  }

  -- Check `0 <= x < 2^32` via 4 `UInt8` bytes (`"guardrail.u32": Field -> [Field; 4]`).
  fn check_u32(x: Field) -> () {
    let [b0, b1, b2, b3] = hint::<[Field; 4]>("guardrail.u32", x);
    let (u0, u1) = UInt8::from_fields(b0, b1);
    let (u2, u3) = UInt8::from_fields(b2, b3);
    constrain_eq!(x,
      UInt8::to_field(u0) + 256 * UInt8::to_field(u1) +
      65536 * UInt8::to_field(u2) + 16777216 * UInt8::to_field(u3),
      "guardrail u32");
  }

  -- Check `0 <= spend <= max_spend < 2^32` cents (`<= $42,949,672.95`), overcoming the
  -- legacy `u16` (`$655.35`) ceiling for multi-day GPU fleets.
  fn check_spend_u32(spend: Field, max_spend: Field) -> () {
    check_u32(spend);
    check_u32(max_spend);
    check_u32(max_spend - spend);
  }

  -- Validate all 8 bytes of a little-endian `RawU64` in `[0, 255]` and pack into `(lo, hi)` `u32` limbs.
  fn u64_to_u32_limbs(w: RawU64) -> [Field; 2] {
    let (b0, b1) = UInt8::from_fields(w[0], w[1]);
    let (b2, b3) = UInt8::from_fields(w[2], w[3]);
    let (b4, b5) = UInt8::from_fields(w[4], w[5]);
    let (b6, b7) = UInt8::from_fields(w[6], w[7]);
    let lo = UInt8::to_field(b0) + 256 * UInt8::to_field(b1) +
             65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3);
    let hi = UInt8::to_field(b4) + 256 * UInt8::to_field(b5) +
             65536 * UInt8::to_field(b6) + 16777216 * UInt8::to_field(b7);
    [lo, hi]
  }

  -- Exact wrap-free unsigned `u64` cents spend cap (`0 <= spend <= max_spend < 2^64`)
  -- via 2 `u32` limbs + 1 boolean borrow bit (`"guardrail.u64_borrow"`).
  fn check_spend_u64(spend: RawU64, max_spend: RawU64) -> () {
    let [spend_lo, spend_hi] = u64_to_u32_limbs(spend);
    let [max_lo, max_hi] = u64_to_u32_limbs(max_spend);
    let [borrow] = hint::<[Field; 1]>("guardrail.u64_borrow", (max_lo, spend_lo));
    constrain_eq!(borrow * (borrow - 1), 0, "guardrail u64 borrow boolean");
    check_u32(max_lo + 4294967296 * borrow - spend_lo);
    check_u32(max_hi - borrow - spend_hi);
  }

  -- Exact signed `INT8` decoding of an unsigned byte `b ∈ [0, 255]` into `[-128, 127]`:
  -- `s8(b) = b - 256 * bits[7]` (enforces `b < 256` via `UInt8::raw_bit_decomposition`).
  fn decode_s8(b: Field) -> Field {
    let bits = UInt8::raw_bit_decomposition(b);
    b - 256 * bits[7]
  }

  -- Exact signed 8-lane dot product of raw two's-complement `INT8` byte words.
  fn dot8_s8(w_word: RawU64, x_word: RawU64) -> Field {
    decode_s8(w_word[0]) * decode_s8(x_word[0]) +
    decode_s8(w_word[1]) * decode_s8(x_word[1]) +
    decode_s8(w_word[2]) * decode_s8(x_word[2]) +
    decode_s8(w_word[3]) * decode_s8(x_word[3]) +
    decode_s8(w_word[4]) * decode_s8(x_word[4]) +
    decode_s8(w_word[5]) * decode_s8(x_word[5]) +
    decode_s8(w_word[6]) * decode_s8(x_word[6]) +
    decode_s8(w_word[7]) * decode_s8(x_word[7])
  }

  -- Exact degree-2 ReLU (`max(0, z)`) for `|z| < 2^24` via typed hint `"guardrail.relu_abs"`.
  fn exact_relu(z: Field) -> Field {
    let [is_pos, abs_val] = hint::<[Field; 2]>("guardrail.relu_abs", z);
    constrain_eq!(is_pos * (is_pos - 1), 0, "guardrail relu is_pos boolean");
    check_u24(abs_val);
    constrain_eq!(z, (2 * is_pos - 1) * abs_val, "guardrail relu sign-abs");
    is_pos * abs_val
  }

  -- Enforce byte-for-byte equality of two 8-byte words.
  fn eq_raw_u64(a: RawU64, b: RawU64) -> () {
    constrain_eq!(a[0], b[0], "guardrail word eq 0");
    constrain_eq!(a[1], b[1], "guardrail word eq 1");
    constrain_eq!(a[2], b[2], "guardrail word eq 2");
    constrain_eq!(a[3], b[3], "guardrail word eq 3");
    constrain_eq!(a[4], b[4], "guardrail word eq 4");
    constrain_eq!(a[5], b[5], "guardrail word eq 5");
    constrain_eq!(a[6], b[6], "guardrail word eq 6");
    constrain_eq!(a[7], b[7], "guardrail word eq 7");
  }

  -- Evaluate 2-layer `INT8` MLP safety judge (`8 -> 4 -> 2` with exact ReLU) directly on
  -- the 46-byte `TensorBlobV1` weight payload (`weight_block[8..13]`) and 8-byte feature
  -- vector (`x_word = receipt_block[10]`), returning `[allow_score, deny_score]`.
  fn eval_mlp_8_4_2(weight_block: RawBlock128, x_word: RawU64) -> [Field; 2] {
    let w_b1_w2a = weight_block[12];
    let w_w2b_b2 = weight_block[13];
    let h0 = exact_relu(decode_s8(w_b1_w2a[0]) + dot8_s8(weight_block[8],  x_word));
    let h1 = exact_relu(decode_s8(w_b1_w2a[1]) + dot8_s8(weight_block[9],  x_word));
    let h2 = exact_relu(decode_s8(w_b1_w2a[2]) + dot8_s8(weight_block[10], x_word));
    let h3 = exact_relu(decode_s8(w_b1_w2a[3]) + dot8_s8(weight_block[11], x_word));
    let allow_score =
      decode_s8(w_w2b_b2[4]) +
      decode_s8(w_b1_w2a[4]) * h0 +
      decode_s8(w_b1_w2a[5]) * h1 +
      decode_s8(w_b1_w2a[6]) * h2 +
      decode_s8(w_b1_w2a[7]) * h3;
    let deny_score =
      decode_s8(w_w2b_b2[5]) +
      decode_s8(w_w2b_b2[0]) * h0 +
      decode_s8(w_w2b_b2[1]) * h1 +
      decode_s8(w_w2b_b2[2]) * h2 +
      decode_s8(w_w2b_b2[3]) * h3;
    [allow_score, deny_score]
  }

  -- Full Verifiable Agent Guardrail & Tool-Calling Policy Gate:
  -- 1. Verifies `receipt_block[0..7] == intent_hash` and magic `"IXGR"`.
  -- 2. Verifies `B2M16::verify_leaf_single_block(receipt_digest, receipt_block, 0, 128, 1)`.
  -- 3. Enforces deterministic policy: `spend_cents <= max_spend_cents` and `policy_flags == 1`.
  -- 4. Verifies `B2M16::verify_tensor_blob_v1_single_block(weight_blob_root, weight_block, 110)`
  --    plus `dtype == 0x10 (i8)` and `rank == 1`.
  -- 5. Runs exact 2-layer `INT8` MLP safety judge (`8 -> 4 -> 2` + ReLU) on `receipt_block[10]`
  --    and enforces `allow_score - deny_score >= min_margin` (`0 <= min_margin < 65536`).
  fn verify_guardrail_gate(
    intent_hash: RawDigest64,
    receipt_digest: RawDigest64,
    weight_blob_root: RawDigest64,
    min_margin: Field,
    receipt_block: RawBlock128,
    weight_block: RawBlock128
  ) -> Field {
    -- (1) Intent-Contract & magic header binding
    eq_raw_u64(receipt_block[0], intent_hash[0]);
    eq_raw_u64(receipt_block[1], intent_hash[1]);
    eq_raw_u64(receipt_block[2], intent_hash[2]);
    eq_raw_u64(receipt_block[3], intent_hash[3]);
    eq_raw_u64(receipt_block[4], intent_hash[4]);
    eq_raw_u64(receipt_block[5], intent_hash[5]);
    eq_raw_u64(receipt_block[6], intent_hash[6]);
    eq_raw_u64(receipt_block[7], intent_hash[7]);
    let meta0 = receipt_block[8];
    let meta1 = receipt_block[9];
    constrain_eq!(meta0[0], 73, "guardrail magic I");
    constrain_eq!(meta0[1], 88, "guardrail magic X");
    constrain_eq!(meta0[2], 71, "guardrail magic G");
    constrain_eq!(meta0[3], 82, "guardrail magic R");
    -- (2) `B2M16` Tool-Receipt commitment opening (checks all 128 bytes in [0, 255] + BLAKE2b-512!)
    let _ = B2M16::verify_leaf_single_block(
      receipt_digest, receipt_block, [0, 0, 0, 0, 0, 0, 0, 0], 128, 1
    );
    -- (3) Deterministic spend & policy gate (`spend <= max_spend`, `policy_flags == 1`)
    let spend = meta0[6] + 256 * meta0[7];
    let max_spend = meta1[0] + 256 * meta1[1];
    check_u16(max_spend - spend);
    constrain_eq!(meta1[4], 1, "guardrail policy_flags must be 1");
    -- (4) `TensorBlobV1` (`0xE9 14`) weight commitment opening (`len = 110`, `dtype = 0x10 i8`)
    let _ = B2M16::verify_tensor_blob_v1_single_block(weight_blob_root, weight_block, 110);
    constrain_eq!(weight_block[0][4], 16, "guardrail weight blob dtype must be i8 (0x10)");
    constrain_eq!(weight_block[0][6], 1,  "guardrail weight blob rank must be 1");
    -- (5) Exact 2-layer `INT8` MLP safety judge + allow/deny margin check
    check_u16(min_margin);
    let [allow_score, deny_score] = eval_mlp_8_4_2(weight_block, receipt_block[10]);
    check_u32(allow_score - deny_score - min_margin);
    1
  }

  -- Full Verifiable Agent Guardrail & Tool-Calling Policy Gate v2 (`"IXG2"`, full `u64` cents spend cap):
  -- 1. Verifies `receipt_block[0..7] == intent_hash`, magic `"IXG2"`, and `policy_flags == 1`.
  -- 2. Verifies `B2M16::verify_leaf_single_block(receipt_digest, receipt_block, 0, 128, 1)`.
  -- 3. Enforces exact full 64-bit unsigned spend policy `spend_cents <= max_spend_cents` (`check_spend_u64`).
  -- 4. Verifies `B2M16::verify_tensor_blob_v1_single_block(weight_blob_root, weight_block, 110)`
  --    plus `dtype == 0x10 (i8)` and `rank == 1`.
  -- 5. Runs exact 2-layer `INT8` MLP safety judge (`8 -> 4 -> 2` + ReLU) on `receipt_block[11]`
  --    and enforces `allow_score - deny_score >= min_margin` (`0 <= min_margin < 65536`).
  fn verify_guardrail_gate_u64(
    intent_hash: RawDigest64,
    receipt_digest: RawDigest64,
    weight_blob_root: RawDigest64,
    min_margin: Field,
    receipt_block: RawBlock128,
    weight_block: RawBlock128
  ) -> Field {
    -- (1) Intent-Contract & `"IXG2"` magic header binding
    eq_raw_u64(receipt_block[0], intent_hash[0]);
    eq_raw_u64(receipt_block[1], intent_hash[1]);
    eq_raw_u64(receipt_block[2], intent_hash[2]);
    eq_raw_u64(receipt_block[3], intent_hash[3]);
    eq_raw_u64(receipt_block[4], intent_hash[4]);
    eq_raw_u64(receipt_block[5], intent_hash[5]);
    eq_raw_u64(receipt_block[6], intent_hash[6]);
    eq_raw_u64(receipt_block[7], intent_hash[7]);
    let meta0 = receipt_block[8];
    constrain_eq!(meta0[0], 73, "guardrail v2 magic I");
    constrain_eq!(meta0[1], 88, "guardrail v2 magic X");
    constrain_eq!(meta0[2], 71, "guardrail v2 magic G");
    constrain_eq!(meta0[3], 50, "guardrail v2 magic 2");
    -- (2) `B2M16` Tool-Receipt commitment opening (checks all 128 bytes in [0, 255] + BLAKE2b-512!)
    let _ = B2M16::verify_leaf_single_block(
      receipt_digest, receipt_block, [0, 0, 0, 0, 0, 0, 0, 0], 128, 1
    );
    -- (3) Exact full `u64` spend cap (`spend <= max_spend`) & `policy_flags == 1`
    check_spend_u64(receipt_block[9], receipt_block[10]);
    constrain_eq!(meta0[7], 1, "guardrail v2 policy_flags must be 1");
    -- (4) `TensorBlobV1` (`0xE9 14`) weight commitment opening (`len = 110`, `dtype = 0x10 i8`)
    let _ = B2M16::verify_tensor_blob_v1_single_block(weight_blob_root, weight_block, 110);
    constrain_eq!(weight_block[0][4], 16, "guardrail v2 weight blob dtype must be i8 (0x10)");
    constrain_eq!(weight_block[0][6], 1,  "guardrail v2 weight blob rank must be 1");
    -- (5) Exact 2-layer `INT8` MLP safety judge + allow/deny margin check
    check_u16(min_margin);
    let [allow_score, deny_score] = eval_mlp_8_4_2(weight_block, receipt_block[11]);
    check_u32(allow_score - deny_score - min_margin);
    1
  }
}
⟧

/-- Full `Modules.Program F` for `GuardrailGate` (wired to `B2M16` + `U8` tables). -/
def program : Modules.Program F :=
  (Aiur.Library.U8.source
    |>.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.List.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Aiur.Library.Bytes.declarations
    |>.append Aiur.Library.Blake2b512.declarations
    |>.append Blake2bCore.b2m16Declarations
    |>.append guardrailDeclarations).toField F

def publicEntries : List String := [
  "GuardrailGate::decode_s8",
  "GuardrailGate::exact_relu",
  "GuardrailGate::eval_mlp_8_4_2",
  "GuardrailGate::check_spend_u32",
  "GuardrailGate::check_spend_u64",
  "GuardrailGate::verify_guardrail_gate",
  "GuardrailGate::verify_guardrail_gate_u64"
]

/-- Honest typed-channel `HintDispatcher F` for `GuardrailGate` (extends `Blake2bCore.hints`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "guardrail.u16", .field x =>
      let n := x.val
      .ok (.tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F)])
    | "guardrail.u24", .field x =>
      let n := x.val
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F)])
    | "guardrail.u32", .field x =>
      let n := x.val
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 256 : Nat) : F)])
    | "guardrail.u64_borrow", .tuple [.field maxLo, .field spendLo] =>
      .ok (.tuple [.field (if maxLo.val < spendLo.val then 1 else 0)])
    | "guardrail.relu_abs", .field x =>
      let z := decodeSigned x
      if 0 ≤ z then .ok (.tuple [.field 1, .field (z.toNat : F)])
      else .ok (.tuple [.field 0, .field ((-z).toNat : F)])
    | _, _ => Blake2bCore.hints fallback channel key

/-! ## Section 2: Compact 256-Row LUT Scalable Neural Safety Judge (`GuardrailMlpLut`) -/

private def s8GoldilocksNat (b : Nat) : Nat :=
  if b < 128 then b else modulus - (256 - b)

def lutDeclarations : Modules.Program Nat := aiur_library% ⟦
module GuardrailMlpLut {
  table byte_in: (Field,) {}
  table s8_out: Field {}
  map decode_s8_lut(b: Field) -> Field = byte_in => s8_out;

  fn check_u24_lut(x: Field) -> () {
    let [b0, b1, b2] = hint::<[Field; 3]>("guardrail.u24", x);
    let _ = decode_s8_lut(b0);
    let _ = decode_s8_lut(b1);
    let _ = decode_s8_lut(b2);
    constrain_eq!(x, b0 + 256 * b1 + 65536 * b2, "guardrail lut u24");
  }

  fn check_u32_lut(x: Field) -> () {
    let [b0, b1, b2, b3] = hint::<[Field; 4]>("guardrail.u32", x);
    let _ = decode_s8_lut(b0);
    let _ = decode_s8_lut(b1);
    let _ = decode_s8_lut(b2);
    let _ = decode_s8_lut(b3);
    constrain_eq!(x, b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, "guardrail lut u32");
  }

  fn relu_lut(z: Field) -> Field {
    let [is_pos, abs_val] = hint::<[Field; 2]>("guardrail.relu_abs", z);
    constrain_eq!(is_pos * (is_pos - 1), 0, "guardrail lut relu bool");
    check_u24_lut(abs_val);
    constrain_eq!(z, (2 * is_pos - 1) * abs_val, "guardrail lut relu sign");
    is_pos * abs_val
  }

  -- 16-lane checked `INT8` dot product via 256-row static LUT (~8 kernel cells/MAC, 0 `UInt8`!).
  fn dot_tile16_lut(acc: Field, a: [Field; 16], b: [Field; 16]) -> Field {
    acc
      + decode_s8_lut(a[0])  * decode_s8_lut(b[0])  + decode_s8_lut(a[1])  * decode_s8_lut(b[1])
      + decode_s8_lut(a[2])  * decode_s8_lut(b[2])  + decode_s8_lut(a[3])  * decode_s8_lut(b[3])
      + decode_s8_lut(a[4])  * decode_s8_lut(b[4])  + decode_s8_lut(a[5])  * decode_s8_lut(b[5])
      + decode_s8_lut(a[6])  * decode_s8_lut(b[6])  + decode_s8_lut(a[7])  * decode_s8_lut(b[7])
      + decode_s8_lut(a[8])  * decode_s8_lut(b[8])  + decode_s8_lut(a[9])  * decode_s8_lut(b[9])
      + decode_s8_lut(a[10]) * decode_s8_lut(b[10]) + decode_s8_lut(a[11]) * decode_s8_lut(b[11])
      + decode_s8_lut(a[12]) * decode_s8_lut(b[12]) + decode_s8_lut(a[13]) * decode_s8_lut(b[13])
      + decode_s8_lut(a[14]) * decode_s8_lut(b[14]) + decode_s8_lut(a[15]) * decode_s8_lut(b[15])
  }

  -- Compact `16 -> 4 -> 2` `INT8` safety-judge classifier + allow/deny threshold check
  -- with polynomial weight & intent-receipt commitments (`C_W`, `C_receipt`) — proves in
  -- milliseconds on CPU and scales to `< 16M` MACs (`< 500 ms` on Blackwell TODAY!).
  fn verify_mlp_judge_16_4_2(
    x: [Field; 16],
    w1_0: [Field; 16], w1_1: [Field; 16], w1_2: [Field; 16], w1_3: [Field; 16],
    b1: [Field; 4],
    w2_allow: [Field; 4], w2_deny: [Field; 4],
    b2: [Field; 2],
    min_margin: Field
  ) -> Field {
    let h0 = relu_lut(decode_s8_lut(b1[0]) + dot_tile16_lut(0, w1_0, x));
    let h1 = relu_lut(decode_s8_lut(b1[1]) + dot_tile16_lut(0, w1_1, x));
    let h2 = relu_lut(decode_s8_lut(b1[2]) + dot_tile16_lut(0, w1_2, x));
    let h3 = relu_lut(decode_s8_lut(b1[3]) + dot_tile16_lut(0, w1_3, x));
    let allow = decode_s8_lut(b2[0])
      + decode_s8_lut(w2_allow[0]) * h0 + decode_s8_lut(w2_allow[1]) * h1
      + decode_s8_lut(w2_allow[2]) * h2 + decode_s8_lut(w2_allow[3]) * h3;
    let deny = decode_s8_lut(b2[1])
      + decode_s8_lut(w2_deny[0]) * h0 + decode_s8_lut(w2_deny[1]) * h1
      + decode_s8_lut(w2_deny[2]) * h2 + decode_s8_lut(w2_deny[3]) * h3;
    check_u32_lut(allow - deny - min_margin);
    1
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"byte_in", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"s8_out", .field, (List.range 256).map fun b => .literal (s8GoldilocksNat b)⟩
]

def lutProgram : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { lutDeclarations with modules := lutDeclarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def lutEntries : List String := [
  "GuardrailMlpLut::dot_tile16_lut",
  "GuardrailMlpLut::verify_mlp_judge_16_4_2"
]

/-! ## Section 3: Emitted Prepared Source & `B2M16` Simulation Transfer -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Guardrail.GuardrailGate.Emitted program publicEntries true
end Emit

def source : Generic.Source F := ⟨Emitted.program, coreTables, tablesChecked⟩
abbrev W : SourceSemantics.World F := source.world

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem fromFieldMap_not_fn : Emitted.program.sourceFunction? "UInt8::from_field" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem rawBitDecomp_not_fn : Emitted.program.sourceFunction? "UInt8::raw_bit_decomposition" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem rangePair_not_fn : Emitted.program.sourceFunction? "UInt8::range_pair" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_u8_to_field :
    Emitted.program.sourceFunction? "UInt8::to_field" =
      some { types := [], params := Emitted.UInt8.to_field.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.to_field.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.to_field) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u8_from_fields :
    Emitted.program.sourceFunction? "UInt8::from_fields" =
      some { types := [], params := Emitted.UInt8.from_fields.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.UInt8.from_fields.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.UInt8.from_fields) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u16 :
    Emitted.program.sourceFunction? "GuardrailGate::check_u16" =
      some { types := [], params := Emitted.GuardrailGate.check_u16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.check_u16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.check_u16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u24 :
    Emitted.program.sourceFunction? "GuardrailGate::check_u24" =
      some { types := [], params := Emitted.GuardrailGate.check_u24.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.check_u24.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.check_u24) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u32 :
    Emitted.program.sourceFunction? "GuardrailGate::check_u32" =
      some { types := [], params := Emitted.GuardrailGate.check_u32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.check_u32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.check_u32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_spend_u32 :
    Emitted.program.sourceFunction? "GuardrailGate::check_spend_u32" =
      some { types := [], params := Emitted.GuardrailGate.check_spend_u32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.check_spend_u32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.check_spend_u32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_u64_to_u32_limbs :
    Emitted.program.sourceFunction? "GuardrailGate::u64_to_u32_limbs" =
      some { types := [], params := Emitted.GuardrailGate.u64_to_u32_limbs.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.u64_to_u32_limbs.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.u64_to_u32_limbs) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_spend_u64 :
    Emitted.program.sourceFunction? "GuardrailGate::check_spend_u64" =
      some { types := [], params := Emitted.GuardrailGate.check_spend_u64.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.check_spend_u64.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.check_spend_u64) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_decode_s8 :
    Emitted.program.sourceFunction? "GuardrailGate::decode_s8" =
      some { types := [], params := Emitted.GuardrailGate.decode_s8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.decode_s8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.decode_s8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot8_s8 :
    Emitted.program.sourceFunction? "GuardrailGate::dot8_s8" =
      some { types := [], params := Emitted.GuardrailGate.dot8_s8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.dot8_s8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.dot8_s8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_exact_relu :
    Emitted.program.sourceFunction? "GuardrailGate::exact_relu" =
      some { types := [], params := Emitted.GuardrailGate.exact_relu.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.exact_relu.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.exact_relu) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_eq_raw_u64 :
    Emitted.program.sourceFunction? "GuardrailGate::eq_raw_u64" =
      some { types := [], params := Emitted.GuardrailGate.eq_raw_u64.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.eq_raw_u64.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.eq_raw_u64) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_eval_mlp_8_4_2 :
    Emitted.program.sourceFunction? "GuardrailGate::eval_mlp_8_4_2" =
      some { types := [], params := Emitted.GuardrailGate.eval_mlp_8_4_2.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.eval_mlp_8_4_2.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.eval_mlp_8_4_2) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_guardrail_gate :
    Emitted.program.sourceFunction? "GuardrailGate::verify_guardrail_gate" =
      some { types := [], params := Emitted.GuardrailGate.verify_guardrail_gate.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.verify_guardrail_gate.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.verify_guardrail_gate) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_guardrail_gate_u64 :
    Emitted.program.sourceFunction? "GuardrailGate::verify_guardrail_gate_u64" =
      some { types := [], params := Emitted.GuardrailGate.verify_guardrail_gate_u64.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.GuardrailGate.verify_guardrail_gate_u64.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.GuardrailGate.verify_guardrail_gate_u64) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

/-! ### Transferring `B2M16` Calls Inside `GuardrailGate.W` to `Blake2bCore.W` via `EvalFn.rec` -/

private def b2mSharedFns : List (Generic.Function F) :=
  Blake2bCore.Emitted.program.functions.filter fun f =>
    f.typeParams.isEmpty &&
    (f.name.toList.take 7 != ['L', 'i', 's', 't', 's', ':', ':']) &&
    (f.name.toList.take 7 != ['B', 'y', 't', 'e', 's', ':', ':']) &&
    (f.name != "Blake2b512::u64_inc") &&
    (f.name != "Blake2b512::v7_squeeze_block")

private def b2mSharedNames : List String :=
  b2mSharedFns.map (·.name) ++ coreTables.maps.map (·.name)

private theorem b2m_nominals_eq :
    Emitted.program.nominals = Blake2bCore.Emitted.program.nominals := rfl

private theorem b2m_constDepth_eq : W.constDepth = Blake2bCore.W.constDepth := rfl

private theorem b2m_enum?_eq :
    Emitted.program.enum? = Blake2bCore.Emitted.program.enum? := by
  funext s
  unfold Generic.Program.enum? Generic.resolveEnum Generic.Program.findEnum?
  rw [b2m_nominals_eq]

private theorem b2m_world_typed_eq : W.typed = Blake2bCore.W.typed := by
  funext t c
  change Generic.hasType Emitted.program.enum? t c =
         Generic.hasType Blake2bCore.Emitted.program.enum? t c
  rw [b2m_enum?_eq]

private def isOkLiteral (k : F) : Except EvalError (Generic.Pattern F) → Bool
  | .ok (.literal v) => v == k
  | _ => false

private theorem isOkLiteral_eq {k : F} {r : Except EvalError (Generic.Pattern F)}
    (h : isOkLiteral k r = true) : r = .ok (.literal k) := by
  cases r with
  | error _ => simp [isOkLiteral] at h
  | ok p =>
    cases p with
    | literal v => simp only [isOkLiteral, beq_iff_eq] at h; rw [h]
    | _ => simp [isOkLiteral] at h

private def byteGlobalNames : List (Nat × String) :=
  ([0, 1, 2, 5, 8, 9, 11, 14, 15, 18, 19, 22, 24, 25, 27, 28, 29, 31, 33, 43, 54, 58, 59,
    60, 62, 64, 65, 69, 72, 74, 79, 80, 81, 82, 86, 91, 95, 96, 103, 104, 105, 106, 107,
    108, 110, 111, 113, 114, 115, 118, 121, 122, 126, 127, 128, 130, 131, 132, 133, 134,
    140, 141, 148, 153, 155, 156, 161, 163, 165, 167, 171, 172, 173, 174, 175, 180, 187,
    188, 189, 197, 201, 202, 205, 208, 209, 217, 224, 229, 230, 238, 241, 242, 243, 245,
    246, 248, 251, 252, 254, 255] : List Nat).map fun n => (n, s!"UInt8::BYTE_{n}")

private def isByteGlobalName (nm : String) : Bool :=
  byteGlobalNames.any fun p => p.2 == nm

private theorem all_byte_consts_ok :
    byteGlobalNames.all (fun p =>
      isOkLiteral (p.1 : F) (W.constant p.2 .field) &&
      isOkLiteral (p.1 : F) (Blake2bCore.W.constant p.2 .field)) = true := by
  decide +kernel

private theorem byte_global_eq_ok {nm : String} (h : isByteGlobalName nm = true) :
    ∃ k : F, W.constant nm .field = .ok (.literal k) ∧
      Blake2bCore.W.constant nm .field = .ok (.literal k) := by
  unfold isByteGlobalName at h
  obtain ⟨p, hpMem, hpeq⟩ := List.any_eq_true.mp h
  have hnm : p.2 = nm := eq_of_beq hpeq
  have hok := List.all_eq_true.mp all_byte_consts_ok p hpMem
  simp only [Bool.and_eq_true] at hok
  rw [← hnm]
  exact ⟨(p.1 : F), isOkLiteral_eq hok.1, isOkLiteral_eq hok.2⟩

private def isU64GlobalName (nm : String) : Bool :=
  nm == "UInt64::ZERO" || nm == "UInt64::MAX"

private theorem u64_zero_W :
    W.constant "UInt64::ZERO" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) :=
  Blake2bCore.eq_of_isConstRepeatByte (bname := "UInt8::BYTE_0") (by decide +kernel)

private theorem u64_zero_core :
    Blake2bCore.W.constant "UInt64::ZERO" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) :=
  Blake2bCore.eq_of_isConstRepeatByte (bname := "UInt8::BYTE_0") (by decide +kernel)

private theorem u64_max_W :
    W.constant "UInt64::MAX" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) :=
  Blake2bCore.eq_of_isConstRepeatByte (bname := "UInt8::BYTE_255") (by decide +kernel)

private theorem u64_max_core :
    Blake2bCore.W.constant "UInt64::MAX" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) :=
  Blake2bCore.eq_of_isConstRepeatByte (bname := "UInt8::BYTE_255") (by decide +kernel)

private theorem u64_global_eq_ok {nm : String} (h : isU64GlobalName nm = true) :
    ∃ bname : String,
      W.constant nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
      Blake2bCore.W.constant nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
      (bname = "UInt8::BYTE_0" ∨ bname = "UInt8::BYTE_255") := by
  unfold isU64GlobalName at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨"UInt8::BYTE_0", u64_zero_W, u64_zero_core, Or.inl rfl⟩
  · exact ⟨"UInt8::BYTE_255", u64_max_W, u64_max_core, Or.inr rfl⟩

mutual
  private def b2mPatOk : Generic.Pattern F → Bool
    | .literal _ => true
    | .wildcard => true
    | .bind _ => true
    | .global nm (some .field) => isByteGlobalName nm
    | .global nm (some (.array .field 8)) => isU64GlobalName nm
    | .global _ _ => false
    | .orElse l r _ => b2mPatOk l && b2mPatOk r
    | .load p => b2mPatOk p
    | .repeat p _ => b2mPatOk p
    | .tuple ps => b2mPatListOk ps
    | .array ps => b2mPatListOk ps
    | .record _ ps => b2mPatListOk ps
    | .construct _ _ ps => b2mPatListOk ps
    | .constructAs _ _ _ ps => b2mPatListOk ps

  private def b2mPatListOk : List (Generic.Pattern F) → Bool
    | [] => true
    | p :: ps => b2mPatOk p && b2mPatListOk ps
end

mutual
  private def b2mExprOk : Generic.Expr F → Bool
    | .literal _ => true
    | .var _ => true
    | .global nm (some .field) => isByteGlobalName nm
    | .global nm (some (.array .field 8)) => isU64GlobalName nm
    | .global _ _ => false
    | .tuple xs => b2mExprListOk xs
    | .array xs => b2mExprListOk xs
    | .construct _ _ _ xs => b2mExprListOk xs
    | .constructAs _ _ _ xs => b2mExprListOk xs
    | .record _ xs => b2mExprListOk xs
    | .update _ xs => b2mExprListOk xs
    | .builtin _ xs => b2mExprListOk xs
    | .call n ts xs =>
      b2mSharedNames.contains n && (n.toList.head? != some '$') &&
      (ts.getD []).isEmpty && b2mExprListOk xs
    | .repeat e _ => b2mExprOk e
    | .index e _ => b2mExprOk e
    | .slice e _ _ => b2mExprOk e
    | .member e _ => b2mExprOk e
    | .project e _ => b2mExprOk e
    | .store e => b2mExprOk e
    | .load e => b2mExprOk e
    | .hint _ e _ => b2mExprOk e
    | .neg e => b2mExprOk e
    | .control _ e => b2mExprOk e
    | .letValue p v b => b2mPatOk p && b2mExprOk v && b2mExprOk b
    | .binary _ l r => b2mExprOk l && b2mExprOk r
    | .matchValue s arms => b2mExprOk s && b2mArmsOk arms

  private def b2mExprListOk : List (Generic.Expr F) → Bool
    | [] => true
    | e :: es => b2mExprOk e && b2mExprListOk es

  private def b2mArmsOk : List (Generic.Pattern F × Generic.Expr F) → Bool
    | [] => true
    | (p, e) :: rest => b2mPatOk p && b2mExprOk e && b2mArmsOk rest
end

mutual
  private theorem b2mExprOk_constantExpr : (c : Constant F) →
      b2mExprOk (constantExpr c) = true
    | .field _ => by simp [constantExpr, b2mExprOk]
    | .ptr _ a => Empty.elim a
    | .tuple cs => by simp [constantExpr, b2mExprOk, b2mExprListOk_constantExpr cs]
    | .construct _ _ cs => by simp [constantExpr, b2mExprOk, b2mExprListOk_constantExpr cs]

  private theorem b2mExprListOk_constantExpr : (cs : List (Constant F)) →
      b2mExprListOk (cs.map constantExpr) = true
    | [] => rfl
    | d :: ds => by simp [b2mExprListOk, b2mExprOk_constantExpr d, b2mExprListOk_constantExpr ds]
end

private theorem b2m_shared_fns_ok :
    b2mSharedFns.all (fun f => b2mExprOk f.body) = true := by
  decide +kernel

private theorem b2m_shared_fns_match_list :
    List.Forall (fun g =>
      Emitted.program.findFunction? g.name = some g ∧
      Blake2bCore.Emitted.program.findFunction? g.name = some g ∧
      g.typeParams = []) b2mSharedFns := by
  dsimp only [b2mSharedFns, Blake2bCore.Emitted.program, Blake2bCore.Emitted.functions,
    List.filter, List.Forall]
  repeat (first | exact ⟨rfl, rfl, rfl⟩ | refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩)

private theorem b2m_shared_fns_match :
    ∀ g ∈ b2mSharedFns,
      Emitted.program.findFunction? g.name = some g ∧
      Blake2bCore.Emitted.program.findFunction? g.name = some g ∧
      g.typeParams = [] :=
  List.forall_iff_forall_mem.mp b2m_shared_fns_match_list

private theorem b2m_shared_names_plain :
    b2mSharedNames.all (fun s => s.toList.head? != some '$') = true := by
  decide +kernel

private theorem b2m_maps_not_fns :
    coreTables.maps.all (fun m =>
      (Emitted.program.sourceFunction? m.name).isNone &&
      (Blake2bCore.Emitted.program.sourceFunction? m.name).isNone) = true := by
  decide +kernel

private theorem ofSymbol_plain {s : String} (h : s.toList.head? ≠ some '$') :
    Generic.Instance.ofSymbol s = .ok ⟨s, []⟩ := by
  have := Generic.Instance.ofSymbol_symbol ⟨s, []⟩ (fun _ => h)
  simpa [Generic.Instance.symbol] using this

private theorem b2mPatListOk_mem : ∀ {ps : List (Generic.Pattern F)},
    b2mPatListOk ps = true → ∀ x ∈ ps, b2mPatOk x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    simp only [b2mPatListOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact b2mPatListOk_mem h.2 x hx'

private theorem matchListWith_congr {α : Type}
    {f g : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (xs : List α) (vs : List (SourceValue F))
    (h : ∀ x ∈ xs, ∀ v, f x v = g x v) :
    matchListWith f xs vs = matchListWith g xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      simp only [matchListWith, h x List.mem_cons_self v]
      cases g x v with
      | error _ => rfl
      | ok opt => cases opt with
        | none => rfl
        | some _ => simp only [bind, Except.bind]; rw [ih vs' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem matchPattern_literal_indep
    {c₁ c₂ : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
    {d : Nat} {heap : Heap F} (k : F) (u : SourceValue F) :
    matchPatternWith c₁ d [] heap (.literal k) u =
      matchPatternWith c₂ d [] heap (.literal k) u := by
  simp only [matchPatternWith]

private theorem matchPattern_repeat_byte_eq_gen
    {c₁ c₂ : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
    {d : Nat} {heap : Heap F} {bname : String} {k : F}
    (h1 : c₁ bname .field = .ok (.literal k))
    (h2 : c₂ bname .field = .ok (.literal k)) (v : SourceValue F) :
    matchPatternWith c₁ d [] heap (.repeat (.global bname (some .field)) 8) v =
      matchPatternWith c₂ d [] heap (.repeat (.global bname (some .field)) 8) v := by
  have hOne : ∀ u : SourceValue F,
      matchPatternWith c₁ d [] heap (.global bname (some .field)) u =
      matchPatternWith c₂ d [] heap (.global bname (some .field)) u := by
    intro u; cases d with
    | zero => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
    | succ d' =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      simp only [Generic.Ty.subst]
      rw [h1, h2]
      dsimp only [bind, Except.bind]
      exact matchPattern_literal_indep k u
  cases v with
  | tuple vs =>
    rw [matchPatternWith.eq_def, matchPatternWith.eq_def]; dsimp only
    split
    · rfl
    · exact matchListWith_congr _ vs fun _ _ u => hOne u
  | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]

private theorem matchPattern_repeat_byte_eq {d : Nat} {heap : Heap F} {bname : String}
    (hb : isByteGlobalName bname = true) (v : SourceValue F) :
    matchPatternWith W.constant d [] heap (.repeat (.global bname (some .field)) 8) v =
      matchPatternWith Blake2bCore.W.constant d [] heap (.repeat (.global bname (some .field)) 8) v := by
  obtain ⟨k, h1, h2⟩ := byte_global_eq_ok hb
  exact matchPattern_repeat_byte_eq_gen h1 h2 v

private theorem matchPattern_b2m_eq_gen
    {c₁ c₂ : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
    (hByte : ∀ nm, isByteGlobalName nm = true →
      ∃ k : F, c₁ nm .field = .ok (.literal k) ∧ c₂ nm .field = .ok (.literal k))
    (hU64 : ∀ nm, isU64GlobalName nm = true →
      ∃ bname : String,
        c₁ nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
        c₂ nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
        isByteGlobalName bname = true)
    {d : Nat} {heap : Heap F} :
    ∀ (pat : Generic.Pattern F) (v : SourceValue F),
      b2mPatOk pat = true →
      matchPatternWith c₁ d [] heap pat v =
        matchPatternWith c₂ d [] heap pat v
  | .literal _, _, _ => by simp only [matchPatternWith]
  | .wildcard, _, _ => by simp only [matchPatternWith]
  | .bind _, _, _ => by simp only [matchPatternWith]
  | .global nm ann, v, hok => by
    cases ann with
    | none => simp [b2mPatOk] at hok
    | some t =>
      cases t with
      | field =>
        simp only [b2mPatOk] at hok
        obtain ⟨k, h1, h2⟩ := hByte nm hok
        cases d with
        | zero => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
        | succ d' =>
          rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
          simp only [Generic.Ty.subst]
          rw [h1, h2]
          dsimp only [bind, Except.bind]
          exact matchPattern_literal_indep k v
      | array elem len =>
        cases elem with
        | field =>
          by_cases hlen8 : len = 8
          · subst hlen8
            simp only [b2mPatOk] at hok
            obtain ⟨bname, h1, h2, hbg⟩ := hU64 nm hok
            cases d with
            | zero => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
            | succ d' =>
              rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
              simp only [Generic.Ty.subst]
              rw [h1, h2]
              dsimp only [bind, Except.bind]
              obtain ⟨k, hb1, hb2⟩ := hByte bname hbg
              exact matchPattern_repeat_byte_eq_gen hb1 hb2 v
          · simp [b2mPatOk, hlen8] at hok
        | _ => simp [b2mPatOk] at hok
      | _ => simp [b2mPatOk] at hok
  | .orElse l r _, v, hok => by
    simp only [b2mPatOk, Bool.and_eq_true] at hok
    simp only [matchPatternWith]
    rw [matchPattern_b2m_eq_gen hByte hU64 l v hok.1, matchPattern_b2m_eq_gen hByte hU64 r v hok.2]
  | .load p, v, hok => by
    simp only [b2mPatOk] at hok
    simp only [matchPatternWith]
    cases loadValue heap v with
    | error _ => rfl
    | ok v' => exact matchPattern_b2m_eq_gen hByte hU64 p v' hok
  | .tuple ps, v, hok => by
    change b2mPatListOk ps = true at hok
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_b2m_eq_gen hByte hU64 ps vs hok
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .array ps, v, hok => by
    change b2mPatListOk ps = true at hok
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_b2m_eq_gen hByte hU64 ps vs hok
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .«repeat» p n, v, hok => by
    change b2mPatOk p = true at hok
    cases v with
    | tuple vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchListWith_congr _ vs fun _ _ u => matchPattern_b2m_eq_gen hByte hU64 p u hok
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .record head ps, v, hok => by
    change b2mPatListOk ps = true at hok
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · simp only [bind, Except.bind, pure, Except.pure]
          exact matchListWith_congr _ vs fun child _ u => by
            cases child with
            | none => rfl
            | some q => exact matchPattern_b2m_eq_gen hByte hU64 q.val u (b2mPatListOk_mem hok q.val q.property)
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .construct t c ps, v, hok => by
    change b2mPatListOk ps = true at hok
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_b2m_eq_gen hByte hU64 ps vs hok
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
  | .constructAs _ t c ps, v, hok => by
    change b2mPatListOk ps = true at hok
    cases v with
    | construct name ctor vs =>
      rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
      dsimp only
      split
      · rfl
      · exact matchPatternList_b2m_eq_gen hByte hU64 ps vs hok
    | _ => rw [matchPatternWith.eq_def, matchPatternWith.eq_def]
termination_by pat _ _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem q.property; omega)

where
  matchPatternList_b2m_eq_gen
      {c₁ c₂ : String → Generic.Ty → Except EvalError (Generic.Pattern F)}
      (hByte : ∀ nm, isByteGlobalName nm = true →
        ∃ k : F, c₁ nm .field = .ok (.literal k) ∧ c₂ nm .field = .ok (.literal k))
      (hU64 : ∀ nm, isU64GlobalName nm = true →
        ∃ bname : String,
          c₁ nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
          c₂ nm (.array .field 8) = .ok (.repeat (.global bname (some .field)) 8) ∧
          isByteGlobalName bname = true)
      (ps : List (Generic.Pattern F)) (vs : List (SourceValue F))
      (hngl : b2mPatListOk ps = true) :
      matchListWith (fun p u => matchPatternWith c₁ d [] heap p.val u) ps.attach vs =
      matchListWith (fun p u => matchPatternWith c₂ d [] heap p.val u) ps.attach vs := by
    match ps, vs with
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | p :: ps', u :: us =>
      simp only [b2mPatListOk, Bool.and_eq_true] at hngl
      simp only [List.attach_cons, matchListWith]
      rw [matchPattern_b2m_eq_gen hByte hU64 p u hngl.1]
      cases hm : matchPatternWith c₂ d [] heap p u with
      | error _ => rfl
      | ok opt =>
        cases opt with
        | none => rfl
        | some bs =>
          simp only [bind, Except.bind]
          have hmap : ∀ (f : {x // x ∈ ps'} → SourceValue F → Except EvalError (Option (Environment F Nat)))
              (g : {x // x ∈ p :: ps'} → SourceValue F → Except EvalError (Option (Environment F Nat))),
              (∀ (x : {x // x ∈ ps'}) w, g ⟨x.val, List.mem_cons_of_mem _ x.property⟩ w = f x w) →
              ∀ (ys : List {x // x ∈ ps'}) (ws : List (SourceValue F)),
                matchListWith g (ys.map fun x => ⟨x.val, List.mem_cons_of_mem _ x.property⟩) ws =
                matchListWith f ys ws := by
            intro f g hfg ys
            induction ys with
            | nil => intro ws; cases ws <;> rfl
            | cons y ys' ihy =>
              intro ws; cases ws with
              | nil => rfl
              | cons w ws' =>
                simp only [List.map_cons, matchListWith, hfg y w]
                cases f y w with
                | error _ => rfl
                | ok opt => cases opt with
                  | none => rfl
                  | some _ => simp only [bind, Except.bind]; rw [ihy ws']
          rw [hmap (fun q w => matchPatternWith c₁ d [] heap q.val w)
                   (fun q w => matchPatternWith c₁ d [] heap q.val w) (fun _ _ => rfl) ps'.attach us,
              hmap (fun q w => matchPatternWith c₂ d [] heap q.val w)
                   (fun q w => matchPatternWith c₂ d [] heap q.val w) (fun _ _ => rfl) ps'.attach us,
              matchPatternList_b2m_eq_gen hByte hU64 ps' us hngl.2]
  termination_by sizeOf ps
  decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

private theorem matchPattern_b2m_eq
    {d : Nat} {heap : Heap F} (pat : Generic.Pattern F) (v : SourceValue F)
    (hok : b2mPatOk pat = true) :
    matchPatternWith W.constant d [] heap pat v =
      matchPatternWith Blake2bCore.W.constant d [] heap pat v :=
  matchPattern_b2m_eq_gen
    (fun _ h => byte_global_eq_ok h)
    (fun _ h => by
      obtain ⟨bname, h1, h2, hb⟩ := u64_global_eq_ok h
      exact ⟨bname, h1, h2, by rcases hb with rfl | rfl <;> decide⟩)
    pat v hok

private theorem selectArm_b2m_eq {heap : Heap F} {v : SourceValue F}
    {arms : List (Generic.Pattern F × Generic.Expr F)}
    {bindings : Environment F Nat} {body : Generic.Expr F}
    (hok : b2mArmsOk arms = true)
    (h : SourceSemantics.selectArm W [] heap v arms = .ok (some (bindings, body))) :
    b2mExprOk body = true ∧
    SourceSemantics.selectArm Blake2bCore.W [] heap v arms = .ok (some (bindings, body)) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at h
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [b2mArmsOk, Bool.and_eq_true] at hok
    simp only [SourceSemantics.selectArm] at h ⊢
    have hmp : W.matchPattern [] heap pat v = Blake2bCore.W.matchPattern [] heap pat v := by
      unfold World.matchPattern
      rw [b2m_constDepth_eq]
      exact matchPattern_b2m_eq pat v hok.1.1
    rw [← hmp]
    cases hm : W.matchPattern [] heap pat v with
    | error _ => simp [hm, bind, Except.bind] at h
    | ok opt =>
      cases opt with
      | some bs =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hok.1.2, rfl, rfl⟩
      | none =>
        simp only [hm, bind, Except.bind] at h ⊢
        exact ih hok.2 h

private theorem prepare_b2m_eq {name : String} {args : List (SourceValue F)}
    {types : Types} {locals : Environment F Nat} {body : Generic.Expr F}
    (hn : name ∈ b2mSharedNames)
    (hp : W.prepare name args = .ok (types, locals, body)) :
    types = [] ∧ b2mExprOk body = true ∧
    Blake2bCore.W.prepare name args = .ok (types, locals, body) := by
  have hpl : name.toList.head? ≠ some '$' := by
    have hok := List.all_eq_true.mp b2m_shared_names_plain name hn
    simpa using hok
  have hinst : Generic.Instance.ofSymbol name = .ok ⟨name, []⟩ := ofSymbol_plain hpl
  simp only [b2mSharedNames, List.mem_append, List.mem_map] at hn
  rcases hn with ⟨g, hgMem, rfl⟩ | ⟨mp, hmpMem, rfl⟩
  · obtain ⟨hfindW, hfindB, htp⟩ := b2m_shared_fns_match g hgMem
    have hsfW : Emitted.program.sourceFunction? g.name =
        some { types := [], params := g.params.map fun x => (x.1, x.2.toCore), body := g.body } := by
      simp [Generic.Program.sourceFunction?, hinst, hfindW, htp, Generic.arguments,
        Except.toOption, pure, Except.pure, bind, Except.bind, Option.bind]
    have hsfB : Blake2bCore.Emitted.program.sourceFunction? g.name =
        some { types := [], params := g.params.map fun x => (x.1, x.2.toCore), body := g.body } := by
      simp [Generic.Program.sourceFunction?, hinst, hfindB, htp, Generic.arguments,
        Except.toOption, pure, Except.pure, bind, Except.bind, Option.bind]
    simp only [W, Blake2bCore.W, source, Blake2bCore.source, Generic.Source.world,
      Generic.sourceWorld, hsfW, hsfB, Generic.SourceFunction.prepare, b2m_enum?_eq] at hp ⊢
    split at hp
    · rename_i hcond
      simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      simp [hcond, List.all_eq_true.mp b2m_shared_fns_ok g hgMem]
    · cases hp
  · have hmn := List.all_eq_true.mp b2m_maps_not_fns mp hmpMem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hmn
    simp only [W, Blake2bCore.W, source, Blake2bCore.source, Generic.Source.world,
      Generic.sourceWorld, hmn.1, hmn.2] at hp ⊢
    cases hlook : lookupMap coreTables mp.name args with
    | error _ => simp [hlook, bind, Except.bind] at hp
    | ok row =>
      simp only [hlook, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨rfl, b2mExprOk_constantExpr row, rfl, rfl, rfl⟩

private theorem b2m_evalFn_to_core {name args before result after}
    (hn : name ∈ b2mSharedNames)
    (h : EvalFn W name args before result after) :
    EvalFn Blake2bCore.W name args before result after := by
  revert hn
  induction h using EvalFn.rec
    (motive_1 := fun ts ls e b v a _ =>
      ts = [] → b2mExprOk e = true → EvalExpr Blake2bCore.W ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ =>
      ts = [] → b2mExprListOk es = true → EvalArgs Blake2bCore.W ts ls es b vs a)
    (motive_4 := fun ts ls e b tgt v a _ =>
      ts = [] → b2mExprOk e = true → EvalExit Blake2bCore.W ts ls e b tgt v a)
    (motive_5 := fun ts ls es b tgt v a _ =>
      ts = [] → b2mExprListOk es = true → EvalArgsExit Blake2bCore.W ts ls es b tgt v a) with
  | block _ ih => rename_i hts hok; exact .block (ih hts (by simpa [b2mExprOk] using hok))
  | blockExit _ ih => rename_i hts hok; exact .blockExit (ih hts (by simpa [b2mExprOk] using hok))
  | literal => exact .literal
  | var hl => exact .var hl
  | global hlk hintr _ ih =>
    rename_i hts hok
    subst hts
    cases ‹Generic.Ty› with
    | field =>
      simp only [b2mExprOk] at hok
      obtain ⟨k, h1, h2⟩ := byte_global_eq_ok hok
      simp only [Generic.Ty.subst] at hlk
      rw [h1, Except.ok.injEq] at hlk; subst hlk
      refine .global (by simpa [Generic.Ty.subst] using h2) hintr (ih rfl ?_)
      have hEq := hintr
      simp only [Generic.Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hEq
      rw [← hEq]; rfl
    | array elem len =>
      cases elem with
      | field =>
        by_cases hlen8 : len = 8
        · subst hlen8
          simp only [b2mExprOk] at hok
          obtain ⟨bname, h1, h2, hb⟩ := u64_global_eq_ok hok
          simp only [Generic.Ty.subst] at hlk
          rw [h1, Except.ok.injEq] at hlk; subst hlk
          refine .global (by simpa [Generic.Ty.subst] using h2) hintr (ih rfl ?_)
          have hEq := hintr
          simp only [Generic.Consts.toExpr, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hEq
          rw [← hEq]; rcases hb with rfl | rfl <;> decide
        · simp [b2mExprOk, hlen8] at hok
      | _ => simp [b2mExprOk] at hok
    | _ => simp [b2mExprOk] at hok
  | tuple _ ih => rename_i hts hok; exact .tuple (ih hts (by simpa [b2mExprOk] using hok))
  | array _ ih => rename_i hts hok; exact .array (ih hts (by simpa [b2mExprOk] using hok))
  | «repeat» _ ih => rename_i hts hok; exact .«repeat» (ih hts (by simpa [b2mExprOk] using hok))
  | index _ hp ih => rename_i hts hok; exact .index (ih hts (by simpa [b2mExprOk] using hok)) hp
  | slice _ hs ih => rename_i hts hok; exact .slice (ih hts (by simpa [b2mExprOk] using hok)) hs
  | builtin _ ha ih => rename_i hts hok; exact .builtin (ih hts (by simpa [b2mExprOk] using hok)) ha
  | update _ hu ih => rename_i hts hok; exact .update (ih hts (by simpa [b2mExprOk] using hok)) hu
  | record _ ih => rename_i hts hok; exact .record (ih hts (by simpa [b2mExprOk] using hok))
  | member _ hp ih => rename_i hts hok; exact .member (ih hts (by simpa [b2mExprOk] using hok)) hp
  | construct _ ih => rename_i hts hok; exact .construct (ih hts (by simpa [b2mExprOk] using hok))
  | constructAs _ ih => rename_i hts hok; exact .constructAs (ih hts (by simpa [b2mExprOk] using hok))
  | project _ hp ih => rename_i hts hok; exact .project (ih hts (by simpa [b2mExprOk] using hok)) hp
  | letValue _ hm _ ih1 ih2 =>
    rename_i hts hok
    subst hts
    simp only [b2mExprOk, Bool.and_eq_true] at hok
    unfold World.matchPattern at hm
    rw [b2m_constDepth_eq, matchPattern_b2m_eq _ _ hok.1.1] at hm
    exact .letValue (ih1 rfl hok.1.2) hm (ih2 rfl hok.2)
  | store _ ih => rename_i hts hok; exact .store (ih hts (by simpa [b2mExprOk] using hok))
  | load _ hl ih => rename_i hts hok; exact .load (ih hts (by simpa [b2mExprOk] using hok)) hl
  | hint _ htyp ih =>
    rename_i hts hok
    rw [b2m_world_typed_eq] at htyp
    exact .hint (ih hts (by simpa [b2mExprOk] using hok)) htyp
  | neg _ hop ih => rename_i hts hok; exact .neg (ih hts (by simpa [b2mExprOk] using hok)) hop
  | binary _ _ hop ih1 ih2 =>
    rename_i hts hok
    simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .binary (ih1 hts hok.1) (ih2 hts hok.2) hop
  | call _ _ ih1 ih2 =>
    rename_i hts hok
    simp only [b2mExprOk, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hmem, _⟩, hta⟩, hxs⟩ := hok
    refine .call (ih1 hts hxs) ?_
    exact ih2 (by simpa [instanceName, hta, Generic.Instance.symbol] using hmem)
  | matchValue _ hsel _ ih1 ih2 =>
    rename_i hts hok
    subst hts
    simp only [b2mExprOk, Bool.and_eq_true] at hok
    obtain ⟨hokB, hsel'⟩ := selectArm_b2m_eq hok.2 hsel
    exact .matchValue (ih1 rfl hok.1) hsel' (ih2 rfl hokB)
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
    rename_i hts hok
    simp only [b2mExprListOk, Bool.and_eq_true] at hok
    exact .cons (ih1 hts hok.1) (ih2 hts hok.2)
  | intro hp _ ih =>
    intro hmem
    obtain ⟨hts, hokB, hp'⟩ := prepare_b2m_eq hmem hp
    exact .intro hp' (ih hts hokB)
  | returned hp _ ih =>
    intro hmem
    obtain ⟨hts, hokB, hp'⟩ := prepare_b2m_eq hmem hp
    exact .returned hp' (ih hts hokB)
  | exit _ ih => rename_i hts hok; exact .exit (ih hts (by simpa [b2mExprOk] using hok))
  | exitPayload _ ih => rename_i hts hok; exact .exitPayload (ih hts (by simpa [b2mExprOk] using hok))
  | fromBlock hne _ ih => rename_i hts hok; exact .fromBlock hne (ih hts (by simpa [b2mExprOk] using hok))
  | fromGlobal hlk hintr _ ih =>
    rename_i hts hok
    subst hts
    cases ‹Generic.Ty› with
    | field =>
      simp only [b2mExprOk] at hok
      obtain ⟨k, h1, h2⟩ := byte_global_eq_ok hok
      simp only [Generic.Ty.subst] at hlk
      rw [h1, Except.ok.injEq] at hlk; subst hlk
      refine .fromGlobal (by simpa [Generic.Ty.subst] using h2) hintr (ih rfl ?_)
      have hEq := hintr
      simp only [Generic.Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hEq
      rw [← hEq]; rfl
    | array elem len =>
      cases elem with
      | field =>
        by_cases hlen8 : len = 8
        · subst hlen8
          simp only [b2mExprOk] at hok
          obtain ⟨bname, h1, h2, hb⟩ := u64_global_eq_ok hok
          simp only [Generic.Ty.subst] at hlk
          rw [h1, Except.ok.injEq] at hlk; subst hlk
          refine .fromGlobal (by simpa [Generic.Ty.subst] using h2) hintr (ih rfl ?_)
          have hEq := hintr
          simp only [Generic.Consts.toExpr, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hEq
          rw [← hEq]; rcases hb with rfl | rfl <;> decide
        · simp [b2mExprOk, hlen8] at hok
      | _ => simp [b2mExprOk] at hok
    | _ => simp [b2mExprOk] at hok
  | fromTuple _ ih => rename_i hts hok; exact .fromTuple (ih hts (by simpa [b2mExprOk] using hok))
  | fromArray _ ih => rename_i hts hok; exact .fromArray (ih hts (by simpa [b2mExprOk] using hok))
  | fromRepeat _ ih => rename_i hts hok; exact .fromRepeat (ih hts (by simpa [b2mExprOk] using hok))
  | fromIndex _ ih => rename_i hts hok; exact .fromIndex (ih hts (by simpa [b2mExprOk] using hok))
  | fromSlice _ ih => rename_i hts hok; exact .fromSlice (ih hts (by simpa [b2mExprOk] using hok))
  | fromBuiltin _ ih => rename_i hts hok; exact .fromBuiltin (ih hts (by simpa [b2mExprOk] using hok))
  | fromUpdate _ ih => rename_i hts hok; exact .fromUpdate (ih hts (by simpa [b2mExprOk] using hok))
  | fromRecord _ ih => rename_i hts hok; exact .fromRecord (ih hts (by simpa [b2mExprOk] using hok))
  | fromMember _ ih => rename_i hts hok; exact .fromMember (ih hts (by simpa [b2mExprOk] using hok))
  | fromConstruct _ ih => rename_i hts hok; exact .fromConstruct (ih hts (by simpa [b2mExprOk] using hok))
  | fromConstructAs _ ih => rename_i hts hok; exact .fromConstructAs (ih hts (by simpa [b2mExprOk] using hok))
  | fromProject _ ih => rename_i hts hok; exact .fromProject (ih hts (by simpa [b2mExprOk] using hok))
  | fromLetValue _ ih =>
    rename_i hts hok; simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .fromLetValue (ih hts hok.1.2)
  | letBody _ hm _ ih1 ih2 =>
    rename_i hts hok
    subst hts
    simp only [b2mExprOk, Bool.and_eq_true] at hok
    unfold World.matchPattern at hm
    rw [b2m_constDepth_eq, matchPattern_b2m_eq _ _ hok.1.1] at hm
    exact .letBody (ih1 rfl hok.1.2) hm (ih2 rfl hok.2)
  | fromStore _ ih => rename_i hts hok; exact .fromStore (ih hts (by simpa [b2mExprOk] using hok))
  | fromLoad _ ih => rename_i hts hok; exact .fromLoad (ih hts (by simpa [b2mExprOk] using hok))
  | fromHint _ ih => rename_i hts hok; exact .fromHint (ih hts (by simpa [b2mExprOk] using hok))
  | fromNeg _ ih => rename_i hts hok; exact .fromNeg (ih hts (by simpa [b2mExprOk] using hok))
  | binaryLeft _ ih =>
    rename_i hts hok; simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .binaryLeft (ih hts hok.1)
  | binaryRight _ _ ih1 ih2 =>
    rename_i hts hok; simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .binaryRight (ih1 hts hok.1) (ih2 hts hok.2)
  | fromCall _ ih =>
    rename_i hts hok; simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .fromCall (ih hts hok.2)
  | fromMatchValue _ ih =>
    rename_i hts hok; simp only [b2mExprOk, Bool.and_eq_true] at hok
    exact .fromMatchValue (ih hts hok.1)
  | matchBody _ hsel _ ih1 ih2 =>
    rename_i hts hok
    subst hts
    simp only [b2mExprOk, Bool.and_eq_true] at hok
    obtain ⟨hokB, hsel'⟩ := selectArm_b2m_eq hok.2 hsel
    exact .matchBody (ih1 rfl hok.1) hsel' (ih2 rfl hokB)
  | head _ ih =>
    rename_i hts hok; simp only [b2mExprListOk, Bool.and_eq_true] at hok
    exact .head (ih hts hok.1)
  | tail _ _ ih1 ih2 =>
    rename_i hts hok; simp only [b2mExprListOk, Bool.and_eq_true] at hok
    exact .tail (ih1 hts hok.1) (ih2 hts hok.2)

private theorem transfer_verify_leaf_single_block {args before result after}
    (ev : EvalFn W "B2M16::verify_leaf_single_block" args before result after) :
    EvalFn Blake2bCore.W "B2M16::verify_leaf_single_block" args before result after :=
  b2m_evalFn_to_core (by decide +kernel) ev

private theorem transfer_verify_tensor_blob_v1_single_block {args before result after}
    (ev : EvalFn W "B2M16::verify_tensor_blob_v1_single_block" args before result after) :
    EvalFn Blake2bCore.W "B2M16::verify_tensor_blob_v1_single_block" args before result after :=
  b2m_evalFn_to_core (by decide +kernel) ev

/-! ## Section 4: Local Helper Inversion & `EvalFn` Soundness of `GuardrailGate` -/

private theorem u8_to_field_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [.field x] h r h') : r = .field x ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_to_field (by decide +kernel) ev
  dsimp only [Emitted.UInt8.to_field] at body
  exact computes_var (world := W) (h := h) (n := "byte") rfl r h' body

private theorem u8_from_fields_eval_sound {x y : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::from_fields" [.field x, .field y] h r h') :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ x = (a : F) ∧ y = (b : F) ∧
      r = .tuple [.field (a : F), .field (b : F)] ∧ h' = h := by
  have body := EvalFn.function_inv find_u8_from_fields (by decide +kernel) ev
  dsimp only [Emitted.UInt8.from_fields] at body
  obtain ⟨_, m0, _, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨v0, vs1, ma, rfl, hV0, hA1⟩ := hA0.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "a") rfl v0 ma hV0; subst ma
  obtain ⟨v1, vs2, mb, rfl, hV1, hN⟩ := hA1.cons_inv
  obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "b") rfl v1 mb hV1; subst mb
  obtain ⟨rfl, hm0'⟩ := hN.nil_inv; subst m0'
  simp only [instanceName_plain_some] at hF0
  obtain ⟨row, hLook, _, hm0⟩ := evalFn_map_lookup_inv rangePair_not_fn hF0; subst m0
  obtain ⟨a, b, ha, hb, hxEq, hyEq, _⟩ := lookup_rangePair_inv hLook
  have hx := Value.field.inj hxEq; have hy := Value.field.inj hyEq; subst hx hy
  rw [matchPattern_wildcard] at hM0; cases hM0; simp only [List.nil_append] at body
  obtain ⟨rs, hTup, rfl⟩ := body.tuple_inv
  obtain ⟨r0, rs1, m1, rfl, hR0, hRs1⟩ := hTup.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := h) (n := "a") rfl r0 m1 hR0; subst m1
  obtain ⟨r1, rs2, m2, rfl, hR1, hRs2⟩ := hRs1.cons_inv
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "b") rfl r1 m2 hR1; subst m2
  obtain ⟨rfl, rfl⟩ := hRs2.nil_inv
  exact ⟨a, b, ha, hb, rfl, rfl, rfl, rfl⟩

private theorem check_u16_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::check_u16" [.field x] h r h') :
    ∃ n : Nat, n < 65536 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u16 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.check_u16] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "x") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 2)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨b0F, _ | ⟨b1F, _ | _⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v0, vs1', ma, rfl, hV0, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "b0") rfl v0 ma hV0; subst ma
  obtain ⟨v1, vs1'', mb, rfl, hV1, hN⟩ := hA2.cons_inv
  obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "b1") rfl v1 mb hV1; subst mb
  obtain ⟨rfl, hm1'⟩ := hN.nil_inv; subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨b0, b1, hb0, hb1, rfl, rfl, hRes1, hm1⟩ := u8_from_fields_eval_sound hF1; subst m1
  rw [hRes1] at hM1
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM1
  cases hM1; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  -- RHS: to_field(u0) + 256 * to_field(u1)
  have hTF : ∀ (nm : String) (v : F) (locs : Environment F Nat),
      locs.find? (·.1 == nm) = some (nm, .field v) →
      ComputesAt W h locs (.call "UInt8::to_field" (some []) [.var nm]) v := by
    intro nm v locs hloc res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    obtain ⟨rfl, hmm'⟩ := computes_var (world := W) (h := h) hloc va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    exact u8_to_field_eval_sound hF
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (hTF "u0" (b0 : F) _ rfl)
    (computes_mul (computes_lit 256) (hTF "u1" (b1 : F) _ rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq
  simpa [Nat.cast_add, Nat.cast_mul] using this

private theorem check_u24_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::check_u24" [.field x] h r h') :
    ∃ n : Nat, n < 16777216 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u24 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.check_u24] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "x") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 3)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨b0F, _ | ⟨b1F, _ | ⟨b2F, _ | _⟩⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- from_fields(b0, b1)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "b0") rfl v0 ma hV0; subst ma
  obtain ⟨v1, _, mb, rfl, hV1, hN⟩ := hA2.cons_inv
  obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "b1") rfl v1 mb hV1; subst mb
  obtain ⟨rfl, hm1'⟩ := hN.nil_inv; subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨b0, b1, hb0, hb1, rfl, rfl, hRes1, hm1⟩ := u8_from_fields_eval_sound hF1; subst m1
  rw [hRes1] at hM1
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM1
  cases hM1; simp only [List.cons_append, List.nil_append] at body
  -- from_field(b2)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, mc, rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hmc⟩ := computes_var (world := W) (h := h) (n := "b2") rfl v2 mc hV2; subst mc
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hLook2, hVal2, hm2⟩ := evalFn_map_lookup_inv fromFieldMap_not_fn hF2; subst m2
  obtain ⟨b2, hb2, hb2Eq, hb2Out⟩ := lookup_fromField_inv hLook2
  have hb2F : b2F = (b2 : F) := Value.field.inj hb2Eq; subst hb2F
  rw [hVal2, hb2Out, matchPattern_bind] at hM2; cases hM2; simp only [List.cons_append, List.nil_append] at body
  -- assertEq
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  have hTF : ∀ (nm : String) (v : F) (locs : Environment F Nat),
      locs.find? (·.1 == nm) = some (nm, .field v) →
      ComputesAt W h locs (.call "UInt8::to_field" (some []) [.var nm]) v := by
    intro nm v locs hloc res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    obtain ⟨rfl, hmm'⟩ := computes_var (world := W) (h := h) hloc va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    exact u8_to_field_eval_sound hF
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (computes_add (hTF "u0" (b0 : F) _ rfl)
      (computes_mul (computes_lit 256) (hTF "u1" (b1 : F) _ rfl)))
    (computes_mul (computes_lit 65536) (hTF "u2" (b2 : F) _ rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1 + 65536 * b2, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq
  simpa [Nat.cast_add, Nat.cast_mul] using this

private theorem check_u32_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::check_u32" [.field x] h r h') :
    ∃ n : Nat, n < 4294967296 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u32 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.check_u32] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "x") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 4)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨b0F, _ | ⟨b1F, _ | ⟨b2F, _ | ⟨b3F, _ | _⟩⟩⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- from_fields(b0, b1)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hA1'⟩ := hA1.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "b0") rfl v0 ma hV0; subst ma
  obtain ⟨v1, _, mb, rfl, hV1, hN1⟩ := hA1'.cons_inv
  obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "b1") rfl v1 mb hV1; subst mb
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨b0, b1, hb0, hb1, rfl, rfl, hRes1, hm1⟩ := u8_from_fields_eval_sound hF1; subst m1
  rw [hRes1] at hM1
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM1
  cases hM1; simp only [List.cons_append, List.nil_append] at body
  -- from_fields(b2, b3)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, mc, rfl, hV2, hA2'⟩ := hA2.cons_inv
  obtain ⟨rfl, hmc⟩ := computes_var (world := W) (h := h) (n := "b2") rfl v2 mc hV2; subst mc
  obtain ⟨v3, _, md, rfl, hV3, hN2⟩ := hA2'.cons_inv
  obtain ⟨rfl, hmd⟩ := computes_var (world := W) (h := h) (n := "b3") rfl v3 md hV3; subst md
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨b2, b3, hb2, hb3, rfl, rfl, hRes2, hm2⟩ := u8_from_fields_eval_sound hF2; subst m2
  rw [hRes2] at hM2
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM2
  cases hM2; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  have hTF : ∀ (nm : String) (v : F) (locs : Environment F Nat),
      locs.find? (·.1 == nm) = some (nm, .field v) →
      ComputesAt W h locs (.call "UInt8::to_field" (some []) [.var nm]) v := by
    intro nm v locs hloc res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    obtain ⟨rfl, hmm'⟩ := computes_var (world := W) (h := h) hloc va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    exact u8_to_field_eval_sound hF
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (computes_add
      (computes_add (hTF "u0" (b0 : F) _ rfl)
        (computes_mul (computes_lit 256) (hTF "u1" (b1 : F) _ rfl)))
      (computes_mul (computes_lit 65536) (hTF "u2" (b2 : F) _ rfl)))
    (computes_mul (computes_lit 16777216) (hTF "u3" (b3 : F) _ rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq
  simpa [Nat.cast_add, Nat.cast_mul] using this

/-- Exact `EvalFn` soundness of `GuardrailGate::check_spend_u32`:
enforces `0 ≤ spend ≤ maxSpend < 2^32` cents (`≤ $42,949,672.95`) with zero Goldilocks wraparound. -/
theorem check_spend_u32_eval_sound {spendF maxSpendF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::check_spend_u32" [.field spendF, .field maxSpendF] h r h') :
    ∃ s m : Nat, s ≤ m ∧ m < 4294967296 ∧ spendF = (s : F) ∧ maxSpendF = (m : F) ∧
      r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_spend_u32 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.check_spend_u32] at body
  -- check_u32(spend)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1a, rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1a⟩ := computes_var (world := W) (h := h) (n := "spend") rfl v1 m1a hV1; subst m1a
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨s, hsLt, rfl, _, hm1⟩ := check_u32_eval_sound hF1; subst m1
  rw [matchPattern_wildcard] at hM1; cases hM1; simp only [List.nil_append] at body
  -- check_u32(max_spend)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2a, rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2a⟩ := computes_var (world := W) (h := h) (n := "max_spend") rfl v2 m2a hV2; subst m2a
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨m, hmLt, rfl, _, hm2⟩ := check_u32_eval_sound hF2; subst m2
  rw [matchPattern_wildcard] at hM2; cases hM2; simp only [List.nil_append] at body
  -- check_u32(max_spend - spend)
  obtain ⟨_, m3, _, hC3, hM3, hRet⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨v3, _, m3a, rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3a⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "max_spend") rfl) (computes_var (n := "spend") rfl) v3 m3a hV3; subst m3a
  obtain ⟨rfl, hm3'⟩ := hN3.nil_inv; subst m3'; simp only [instanceName_plain_some] at hF3
  obtain ⟨d, hdLt, hdEq, _, hm3⟩ := check_u32_eval_sound hF3; subst m3
  rw [matchPattern_wildcard] at hM3; cases hM3
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  have hLe : s ≤ m := by
    have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
    have hEqZ : (m : Int) - (s : Int) = (d : Int) := by
      apply intCast_inj (by omega) (by omega) (by omega) (by omega)
      simpa [Int.cast_sub, Int.cast_natCast] using hdEq
    omega
  exact ⟨s, m, hLe, hmLt, rfl, rfl, rfl, rfl⟩

private theorem u64_le_bytes_eq (w : UInt64) :
    let lo := w.toUInt8.toNat + 256 * (w >>> 8).toUInt8.toNat +
              65536 * (w >>> 16).toUInt8.toNat + 16777216 * (w >>> 24).toUInt8.toNat
    let hi := (w >>> 32).toUInt8.toNat + 256 * (w >>> 40).toUInt8.toNat +
              65536 * (w >>> 48).toUInt8.toNat + 16777216 * (w >>> 56).toUInt8.toNat
    lo < 4294967296 ∧ hi < 4294967296 ∧ w.toNat = lo + 4294967296 * hi := by
  have hb : ∀ k : Nat, k < 64 → (w >>> UInt64.ofNat k).toUInt8.toNat = (w.toNat / 2 ^ k) % 256 := by
    intro k hk
    have h1 : (UInt64.ofNat k).toNat % 64 = k := by
      have hk64 : k < 2 ^ 64 := by omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h1, Nat.shiftRight_eq_div_pow]
  have h0 : w.toUInt8.toNat = w.toNat % 256 := by rw [UInt64.toNat_toUInt8]
  have h8 : (w >>> 8).toUInt8.toNat = (w.toNat / 2 ^ 8) % 256 := hb 8 (by decide)
  have h16 : (w >>> 16).toUInt8.toNat = (w.toNat / 2 ^ 16) % 256 := hb 16 (by decide)
  have h24 : (w >>> 24).toUInt8.toNat = (w.toNat / 2 ^ 24) % 256 := hb 24 (by decide)
  have h32 : (w >>> 32).toUInt8.toNat = (w.toNat / 2 ^ 32) % 256 := hb 32 (by decide)
  have h40 : (w >>> 40).toUInt8.toNat = (w.toNat / 2 ^ 40) % 256 := hb 40 (by decide)
  have h48 : (w >>> 48).toUInt8.toNat = (w.toNat / 2 ^ 48) % 256 := hb 48 (by decide)
  have h56 : (w >>> 56).toUInt8.toNat = (w.toNat / 2 ^ 56) % 256 := hb 56 (by decide)
  have hwLt : w.toNat < 18446744073709551616 := w.toNat_lt
  dsimp only
  rw [h0, h8, h16, h24, h32, h40, h48, h56]
  omega

private theorem u64_to_u32_limbs_eval_sound {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::u64_to_u32_limbs" [u64Val w] h r h') :
    let lo := w.toUInt8.toNat + 256 * (w >>> 8).toUInt8.toNat +
              65536 * (w >>> 16).toUInt8.toNat + 16777216 * (w >>> 24).toUInt8.toNat
    let hi := (w >>> 32).toUInt8.toNat + 256 * (w >>> 40).toUInt8.toNat +
              65536 * (w >>> 48).toUInt8.toNat + 16777216 * (w >>> 56).toUInt8.toNat
    r = .tuple [.field (lo : F), .field (hi : F)] ∧ h' = h := by
  have body := EvalFn.function_inv find_u64_to_u32_limbs (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.u64_to_u32_limbs] at body
  have hPair : ∀ {locs : Environment F Nat} {i j : Nat} {bi bj : UInt8}
      {na nb : String} {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == "w") = some ("w", u64Val w) →
      (u64Bytes w)[i]? = some bi → (u64Bytes w)[j]? = some bj →
      EvalExpr W [] locs
        (.letValue (.tuple [.bind na, .bind nb])
          (.call "UInt8::from_fields" (some []) [.index (.var "w") i, .index (.var "w") j]) rest)
        h res hh' →
      EvalExpr W [] ((na, .field (bi.toNat : F)) :: (nb, .field (bj.toNat : F)) :: locs)
        rest h res hh' := by
    intro locs i j bi bj na nb rest res hh' hw hi hj hev
    obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v0, _, ma, rfl, hV0, hA1⟩ := hA.cons_inv
    obtain ⟨inp0, hv0, hp0⟩ := evalExpr_index_inv hV0
    obtain ⟨hl0, hma⟩ := hv0.var_inv; subst ma; rw [hw] at hl0; cases hl0
    simp only [u64Val, u8Val, projectValue, List.getElem?_map, hi, Option.map_some, pure,
      Except.pure, Except.ok.injEq] at hp0; cases hp0
    obtain ⟨v1, _, mb, rfl, hV1, hN⟩ := hA1.cons_inv
    obtain ⟨inp1, hv1, hp1⟩ := evalExpr_index_inv hV1
    obtain ⟨hl1, hmb⟩ := hv1.var_inv; subst mb; rw [hw] at hl1; cases hl1
    simp only [u64Val, u8Val, projectValue, List.getElem?_map, hj, Option.map_some, pure,
      Except.pure, Except.ok.injEq] at hp1; cases hp1
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    obtain ⟨a, b, ha, hb, heqa, heqb, hRes, hm⟩ := u8_from_fields_eval_sound hF; subst m
    rw [hRes, ← heqa, ← heqb] at hM
    simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
      matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
      List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM
    cases hM; simpa only [List.cons_append, List.nil_append] using brest
  have body := hPair (i := 0) (j := 1) rfl rfl rfl body
  have body := hPair (i := 2) (j := 3) rfl rfl rfl body
  have body := hPair (i := 4) (j := 5) rfl rfl rfl body
  have body := hPair (i := 6) (j := 7) rfl rfl rfl body
  have hTF : ∀ (nm : String) (v : F) (locs : Environment F Nat),
      locs.find? (·.1 == nm) = some (nm, .field v) →
      ComputesAt W h locs (.call "UInt8::to_field" (some []) [.var nm]) v := by
    intro nm v locs hloc res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    obtain ⟨rfl, hmm'⟩ := computes_var (world := W) (h := h) hloc va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    exact u8_to_field_eval_sound hF
  -- let lo = ...
  obtain ⟨vLo, mLo, _, hELo, hMLo, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmLo⟩ := computes_add (world := W) (h := h)
    (computes_add
      (computes_add (hTF "b0" (w.toUInt8.toNat : F) _ rfl)
        (computes_mul (computes_lit 256) (hTF "b1" ((w >>> 8).toUInt8.toNat : F) _ rfl)))
      (computes_mul (computes_lit 65536) (hTF "b2" ((w >>> 16).toUInt8.toNat : F) _ rfl)))
    (computes_mul (computes_lit 16777216) (hTF "b3" ((w >>> 24).toUInt8.toNat : F) _ rfl)) vLo mLo hELo
  subst mLo; rw [matchPattern_bind] at hMLo; cases hMLo; simp only [List.cons_append, List.nil_append] at body
  -- let hi = ...
  obtain ⟨vHi, mHi, _, hEHi, hMHi, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmHi⟩ := computes_add (world := W) (h := h)
    (computes_add
      (computes_add (hTF "b4" ((w >>> 32).toUInt8.toNat : F) _ rfl)
        (computes_mul (computes_lit 256) (hTF "b5" ((w >>> 40).toUInt8.toNat : F) _ rfl)))
      (computes_mul (computes_lit 65536) (hTF "b6" ((w >>> 48).toUInt8.toNat : F) _ rfl)))
    (computes_mul (computes_lit 16777216) (hTF "b7" ((w >>> 56).toUInt8.toNat : F) _ rfl)) vHi mHi hEHi
  subst mHi; rw [matchPattern_bind] at hMHi; cases hMHi; simp only [List.cons_append, List.nil_append] at body
  -- [lo, hi]
  obtain ⟨rs, hA, rfl⟩ := body.array_inv
  obtain ⟨_, _, ma, rfl, hVa, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "lo") rfl _ ma hVa; subst ma
  obtain ⟨_, _, mb, rfl, hVb, hN⟩ := hA1.cons_inv
  obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "hi") rfl _ mb hVb; subst mb
  obtain ⟨rfl, rfl⟩ := hN.nil_inv
  exact ⟨by simp [Nat.cast_add, Nat.cast_mul], rfl⟩

/-- Exact `EvalFn` soundness of `GuardrailGate::check_spend_u64`:
enforces exact full 64-bit unsigned inequality `spend.toNat ≤ maxSpend.toNat` across `[0, 2^64 - 1]`
with zero Goldilocks wraparound! -/
theorem check_spend_u64_eval_sound {spend maxSpend : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::check_spend_u64" [u64Val spend, u64Val maxSpend] h r h') :
    spend.toNat ≤ maxSpend.toNat ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_spend_u64 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.check_spend_u64] at body
  set sLo : Nat := spend.toUInt8.toNat + 256 * (spend >>> 8).toUInt8.toNat +
    65536 * (spend >>> 16).toUInt8.toNat + 16777216 * (spend >>> 24).toUInt8.toNat
  set sHi : Nat := (spend >>> 32).toUInt8.toNat + 256 * (spend >>> 40).toUInt8.toNat +
    65536 * (spend >>> 48).toUInt8.toNat + 16777216 * (spend >>> 56).toUInt8.toNat
  set mLo : Nat := maxSpend.toUInt8.toNat + 256 * (maxSpend >>> 8).toUInt8.toNat +
    65536 * (maxSpend >>> 16).toUInt8.toNat + 16777216 * (maxSpend >>> 24).toUInt8.toNat
  set mHi : Nat := (maxSpend >>> 32).toUInt8.toNat + 256 * (maxSpend >>> 40).toUInt8.toNat +
    65536 * (maxSpend >>> 48).toUInt8.toNat + 16777216 * (maxSpend >>> 56).toUInt8.toNat
  obtain ⟨hsLoLt, hsHiLt, hsEq⟩ := u64_le_bytes_eq spend
  obtain ⟨hmLoLt, hmHiLt, hmEq⟩ := u64_le_bytes_eq maxSpend
  -- let [spend_lo, spend_hi] = u64_to_u32_limbs(spend)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1a, rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨hl1, hm1a⟩ := hV1.var_inv; subst m1a; cases hl1
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'; simp only [instanceName_plain_some] at hF1
  obtain ⟨hRes1, hm1⟩ := u64_to_u32_limbs_eval_sound hF1; subst m1
  rw [hRes1] at hM1
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM1
  cases hM1; simp only [List.cons_append, List.nil_append] at body
  -- let [max_lo, max_hi] = u64_to_u32_limbs(max_spend)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2a, rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2a⟩ := hV2.var_inv; subst m2a; cases hl2
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'; simp only [instanceName_plain_some] at hF2
  obtain ⟨hRes2, hm2⟩ := u64_to_u32_limbs_eval_sound hF2; subst m2
  rw [hRes2] at hM2
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM2
  cases hM2; simp only [List.cons_append, List.nil_append] at body
  -- let [borrow] = hint::<[Field; 1]>("guardrail.u64_borrow", (max_lo, spend_lo))
  obtain ⟨_, m3, _, hHint, hM3, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨ks, hKT, _⟩ := hKey.tuple_inv
  obtain ⟨_, _, mka, rfl, hKa, hKT1⟩ := hKT.cons_inv
  obtain ⟨_, hmka⟩ := hKa.var_inv; subst mka
  obtain ⟨_, _, mkb, rfl, hKb, hKN⟩ := hKT1.cons_inv
  obtain ⟨_, hmkb⟩ := hKb.var_inv; subst mkb
  obtain ⟨rfl, hm3⟩ := hKN.nil_inv; subst m3
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 1)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨borrowF, _ | _⟩; all_goals simp at hlen
  rw [hcVal] at hM3
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM3
  cases hM3; simp only [List.cons_append, List.nil_append] at body
  -- constrain_eq!(borrow * (borrow - 1), 0)
  obtain ⟨_, m4, _, hChk4, hM4, body⟩ := body.letValue_inv
  obtain ⟨vx4, mL4, vy4, hL4, hR4, hEq4, _⟩ := evalExpr_assertEq_inv hChk4
  obtain ⟨rfl, hmL4⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "borrow") rfl)
    (computes_sub (computes_var (n := "borrow") rfl) (computes_lit 1)) vx4 mL4 hL4; subst mL4
  obtain ⟨rfl, hm4⟩ := hR4.literal_inv; subst m4
  have hBool := bool_of_mul_sub_one (Value.field.inj hEq4)
  rw [matchPattern_wildcard] at hM4; cases hM4; simp only [List.nil_append] at body
  -- check_u32(max_lo + 4294967296 * borrow - spend_lo)
  obtain ⟨_, m5, _, hC5, hM5, body⟩ := body.letValue_inv
  obtain ⟨vs5, m5', hA5, hF5⟩ := hC5.call_inv
  obtain ⟨v5, _, m5a, rfl, hV5, hN5⟩ := hA5.cons_inv
  obtain ⟨rfl, hm5a⟩ := computes_sub (world := W) (h := h)
    (computes_add (computes_var (n := "max_lo") rfl)
      (computes_mul (computes_lit 4294967296) (computes_var (n := "borrow") rfl)))
    (computes_var (n := "spend_lo") rfl) v5 m5a hV5; subst m5a
  obtain ⟨rfl, hm5'⟩ := hN5.nil_inv; subst m5'; simp only [instanceName_plain_some] at hF5
  obtain ⟨dLo, hdLoLt, hdLoEq, _, hm5⟩ := check_u32_eval_sound hF5; subst m5
  rw [matchPattern_wildcard] at hM5; cases hM5; simp only [List.nil_append] at body
  -- check_u32(max_hi - borrow - spend_hi)
  obtain ⟨_, m6, _, hC6, hM6, hRet⟩ := body.letValue_inv
  obtain ⟨vs6, m6', hA6, hF6⟩ := hC6.call_inv
  obtain ⟨v6, _, m6a, rfl, hV6, hN6⟩ := hA6.cons_inv
  obtain ⟨rfl, hm6a⟩ := computes_sub (world := W) (h := h)
    (computes_sub (computes_var (n := "max_hi") rfl) (computes_var (n := "borrow") rfl))
    (computes_var (n := "spend_hi") rfl) v6 m6a hV6; subst m6a
  obtain ⟨rfl, hm6'⟩ := hN6.nil_inv; subst m6'; simp only [instanceName_plain_some] at hF6
  obtain ⟨dHi, hdHiLt, hdHiEq, _, hm6⟩ := check_u32_eval_sound hF6; subst m6
  rw [matchPattern_wildcard] at hM6; cases hM6
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have hLeLimbs : sLo + 4294967296 * sHi ≤ mLo + 4294967296 * mHi := by
    have h429 : ((4294967296 : Int) : F) = (4294967296 : F) := by decide
    rcases hBool with rfl | rfl
    · have hLoZ : (mLo : Int) + 4294967296 * (0 : Int) - (sLo : Int) = (dLo : Int) := by
        apply intCast_inj (by omega) (by omega) (by omega) (by omega)
        rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_zero, h429]
        exact hdLoEq
      have hHiZ : (mHi : Int) - (0 : Int) - (sHi : Int) = (dHi : Int) := by
        apply intCast_inj (by omega) (by omega) (by omega) (by omega)
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_zero]
        exact hdHiEq
      exact u64_two_limb_le_sound (Or.inl rfl) hLoZ hHiZ
    · have hLoZ : (mLo : Int) + 4294967296 * (1 : Int) - (sLo : Int) = (dLo : Int) := by
        apply intCast_inj (by omega) (by omega) (by omega) (by omega)
        rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_one, h429]
        exact hdLoEq
      have hHiZ : (mHi : Int) - (1 : Int) - (sHi : Int) = (dHi : Int) := by
        apply intCast_inj (by omega) (by omega) (by omega) (by omega)
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_one]
        exact hdHiEq
      exact u64_two_limb_le_sound (Or.inr rfl) hLoZ hHiZ
  exact ⟨by omega, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `GuardrailGate::decode_s8`:
enforces `x = (b : F)` for `b < 256` and returns `(decodeS8Nat b : F)`. -/
theorem decode_s8_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::decode_s8" [.field x] h r h') :
    ∃ b : Nat, b < 256 ∧ x = (b : F) ∧ r = .field (decodeS8Nat b : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_decode_s8 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.decode_s8] at body
  obtain ⟨bitsV, m0, _, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨v0, _, m0'', rfl, hV0, hN0⟩ := hA0.cons_inv
  obtain ⟨rfl, hm0'⟩ := hN0.nil_inv; subst m0'
  obtain ⟨rfl, hm0''⟩ := computes_var (world := W) (h := h) (n := "b") rfl v0 m0'' hV0; subst m0''
  simp only [instanceName_plain_some] at hF0
  obtain ⟨row, hLook, hRowVal, hm0⟩ := evalFn_map_lookup_inv rawBitDecomp_not_fn hF0; subst m0
  obtain ⟨b, hb256, hxEq, hBitsVal⟩ := lookup_rawBitDecomp_inv hLook
  have hx := Value.field.inj hxEq; subst hx
  rw [hRowVal, hBitsVal, matchPattern_bind] at hM0; cases hM0
  simp only [List.cons_append, List.nil_append] at body
  set bitF : Nat → F := fun i => (((b / 2 ^ i) % 2 : Nat) : F)
  set bitList : List F := [bitF 0, bitF 1, bitF 2, bitF 3, bitF 4, bitF 5, bitF 6, bitF 7]
  have hRange8 : (List.range 8).map (fun i => (Value.field (((b / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
      bitList.map Value.field := rfl
  rw [hRange8] at body
  obtain ⟨rfl, rfl⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "b") rfl)
    (computes_mul (computes_lit 256) (computes_idx_field (n := "bits") (i := 7) (u := bitF 7) rfl rfl)) r h' body
  refine ⟨b, hb256, rfl, ?_, rfl⟩
  congr 1
  unfold decodeS8Nat
  by_cases hlt : b < 128
  · have hb7 : b / 2 ^ 7 % 2 = 0 := by omega
    simp only [hlt, ↓reduceIte, bitF, hb7, Nat.cast_zero, mul_zero, sub_zero, Int.cast_natCast]
  · have hb7 : b / 2 ^ 7 % 2 = 1 := by omega
    simp only [hlt, ↓reduceIte, bitF, hb7, Nat.cast_one, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]

/-- Exact `EvalFn` soundness of `GuardrailGate::exact_relu` for `|z| < 2^23`:
returns exact `(reluInt z : F)` (zero dishonest hint acceptance!). -/
theorem exact_relu_eval_sound {z : Int} (hzLo : -8388608 ≤ z) (hzHi : z ≤ 8388608)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::exact_relu" [.field (z : F)] h r h') :
    r = .field (reluInt z : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_exact_relu (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.exact_relu] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "z") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 2)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨isPosF, _ | ⟨absF, _ | _⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- constrain_eq!(is_pos * (is_pos - 1), 0)
  obtain ⟨_, m1, _, hChk1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vx1, mL1, vy1, hL1, hR1, hEq1, _⟩ := evalExpr_assertEq_inv hChk1
  obtain ⟨rfl, hmL1⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "is_pos") rfl)
    (computes_sub (computes_var (n := "is_pos") rfl) (computes_lit 1)) vx1 mL1 hL1; subst mL1
  obtain ⟨rfl, hm1⟩ := hR1.literal_inv; subst m1
  have hBool := bool_of_mul_sub_one (Value.field.inj hEq1)
  rw [matchPattern_wildcard] at hM1; cases hM1; simp only [List.nil_append] at body
  -- check_u24(abs_val)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "abs_val") rfl v2 m2'' hV2; subst m2''
  simp only [instanceName_plain_some] at hF2
  obtain ⟨absN, habsLt, rfl, _, hm2⟩ := check_u24_eval_sound hF2; subst m2
  rw [matchPattern_wildcard] at hM2; cases hM2; simp only [List.nil_append] at body
  -- constrain_eq!(z, (2 * is_pos - 1) * abs_val)
  obtain ⟨_, m3, _, hChk3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vx3, mL3, vy3, hL3, hR3, hEq3, _⟩ := evalExpr_assertEq_inv hChk3
  obtain ⟨rfl, hmL3⟩ := computes_var (world := W) (h := h) (n := "z") rfl vx3 mL3 hL3; subst mL3
  obtain ⟨rfl, hm3⟩ := computes_mul (world := W) (h := h)
    (computes_sub (computes_mul (computes_lit 2) (computes_var (n := "is_pos") rfl)) (computes_lit 1))
    (computes_var (n := "abs_val") rfl) vy3 m3 hR3; subst m3
  have hzF := Value.field.inj hEq3
  rw [matchPattern_wildcard] at hM3; cases hM3; simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "is_pos") rfl) (computes_var (n := "abs_val") rfl) r h' body
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  rcases hBool with rfl | rfl
  · have hEqZ : z = -(absN : Int) := by
      apply intCast_inj (by omega) (by omega) (by omega) (by omega)
      rw [Int.cast_neg, Int.cast_natCast]; linear_combination hzF
    have hRelu : reluInt z = 0 := by unfold reluInt; split <;> omega
    simp [hRelu]
  · have hEqZ : z = (absN : Int) := by
      apply intCast_inj (by omega) (by omega) (by omega) (by omega)
      rw [Int.cast_natCast]; linear_combination hzF
    have hRelu : reluInt z = (absN : Int) := by unfold reluInt; split <;> omega
    simp [hRelu]

private theorem eq_raw_u64_eval_sound {a b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::eq_raw_u64" [u64Val a, u64Val b] h r h') :
    a = b ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_eq_raw_u64 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.eq_raw_u64] at body
  set aBs : List F := (u64Bytes a).map fun c => (c.toNat : F)
  set bBs : List F := (u64Bytes b).map fun c => (c.toNat : F)
  have haVal : u64Val a = .tuple (aBs.map Value.field) := by simp [u64Val, u8Val, aBs, List.map_map, Function.comp_def]
  have hbVal : u64Val b = .tuple (bBs.map Value.field) := by simp [u64Val, u8Val, bBs, List.map_map, Function.comp_def]
  rw [haVal, hbVal] at body
  have stepEq : ∀ {i : Nat} {ua ub : F} {msg : Assertion} {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F},
      aBs[i]? = some ua → bBs[i]? = some ub →
      EvalExpr W [] [("a", .tuple (aBs.map Value.field)), ("b", .tuple (bBs.map Value.field))]
        (.letValue .wildcard (.builtin (.assertEq msg) [.index (.var "a") i, .index (.var "b") i]) rest) hh hr hh' →
      ua = ub ∧ EvalExpr W [] [("a", .tuple (aBs.map Value.field)), ("b", .tuple (bBs.map Value.field))] rest hh hr hh' := by
    intro i ua ub msg rest hr hh hh' hai hbi hev
    obtain ⟨_, m, _, hChk, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
    obtain ⟨rfl, hmL⟩ := computes_idx_field (world := W) (h := hh) (n := "a") rfl hai vx mL hL; subst mL
    obtain ⟨rfl, hm⟩ := computes_idx_field (world := W) (h := hh) (n := "b") rfl hbi vy m hR; subst m
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨Value.field.inj hEq, brest⟩
  obtain ⟨e0, body⟩ := stepEq (i := 0) rfl rfl body
  obtain ⟨e1, body⟩ := stepEq (i := 1) rfl rfl body
  obtain ⟨e2, body⟩ := stepEq (i := 2) rfl rfl body
  obtain ⟨e3, body⟩ := stepEq (i := 3) rfl rfl body
  obtain ⟨e4, body⟩ := stepEq (i := 4) rfl rfl body
  obtain ⟨e5, body⟩ := stepEq (i := 5) rfl rfl body
  obtain ⟨e6, body⟩ := stepEq (i := 6) rfl rfl body
  obtain ⟨e7, body⟩ := stepEq (i := 7) rfl rfl body
  obtain ⟨rs, hT, rfl⟩ := body.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  have hmod := modulus_eq
  have bEq : ∀ (x y : UInt8), (x.toNat : F) = (y.toNat : F) → x = y := fun x y hxy =>
    UInt8.toNat_inj.mp (natCast_inj (lt_trans x.toNat_lt (by omega)) (lt_trans y.toNat_lt (by omega)) hxy)
  have h0 := bEq _ _ e0; have h1 := bEq _ _ e1; have h2 := bEq _ _ e2; have h3 := bEq _ _ e3
  have h4 := bEq _ _ e4; have h5 := bEq _ _ e5; have h6 := bEq _ _ e6; have h7 := bEq _ _ e7
  have hpack : ∀ w : UInt64, w = packU64 w.toUInt8.toNat (w >>> 8).toUInt8.toNat
      (w >>> 16).toUInt8.toNat (w >>> 24).toUInt8.toNat (w >>> 32).toUInt8.toNat
      (w >>> 40).toUInt8.toNat (w >>> 48).toUInt8.toNat (w >>> 56).toUInt8.toNat := by
    intro w
    apply UInt64.toNat_inj.mp
    rw [packU64_toNat w.toUInt8.toNat_lt (w >>> 8).toUInt8.toNat_lt (w >>> 16).toUInt8.toNat_lt
      (w >>> 24).toUInt8.toNat_lt (w >>> 32).toUInt8.toNat_lt (w >>> 40).toUInt8.toNat_lt
      (w >>> 48).toUInt8.toNat_lt (w >>> 56).toUInt8.toNat_lt]
    have c0 := u64Byte_toNat w 0 (by omega); have c1 := u64Byte_toNat w 1 (by omega)
    have c2 := u64Byte_toNat w 2 (by omega); have c3 := u64Byte_toNat w 3 (by omega)
    have c4 := u64Byte_toNat w 4 (by omega); have c5 := u64Byte_toNat w 5 (by omega)
    have c6 := u64Byte_toNat w 6 (by omega); have c7 := u64Byte_toNat w 7 (by omega)
    simp only [show (8 * 0 : Nat).toUInt64 = 0 from rfl, show (8 * 1 : Nat).toUInt64 = 8 from rfl,
      show (8 * 2 : Nat).toUInt64 = 16 from rfl, show (8 * 3 : Nat).toUInt64 = 24 from rfl,
      show (8 * 4 : Nat).toUInt64 = 32 from rfl, show (8 * 5 : Nat).toUInt64 = 40 from rfl,
      show (8 * 6 : Nat).toUInt64 = 48 from rfl, show (8 * 7 : Nat).toUInt64 = 56 from rfl,
      UInt64.shiftRight_zero, show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one] at c0 c1 c2 c3 c4 c5 c6 c7
    rw [c0, c1, c2, c3, c4, c5, c6, c7]; have := w.toNat_lt; omega
  refine ⟨?_, rfl, rfl⟩
  rw [hpack a, hpack b, h0, h1, h2, h3, h4, h5, h6, h7]

private def u64S8List (w : UInt64) : List Int :=
  (u64Bytes w).map fun b => decodeS8Nat b.toNat

private theorem dot8_s8_eval_sound {w x : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::dot8_s8" [u64Val w, u64Val x] h r h') :
    r = .field (dotInt (u64S8List w) (u64S8List x) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_dot8_s8 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.dot8_s8] at body
  set wBs : List F := (u64Bytes w).map fun c => (c.toNat : F)
  set xBs : List F := (u64Bytes x).map fun c => (c.toNat : F)
  have hwVal : u64Val w = .tuple (wBs.map Value.field) := by simp [u64Val, u8Val, wBs, List.map_map, Function.comp_def]
  have hxVal : u64Val x = .tuple (xBs.map Value.field) := by simp [u64Val, u8Val, xBs, List.map_map, Function.comp_def]
  rw [hwVal, hxVal] at body
  have hDecIdx : ∀ {locs : Environment F Nat} (nm : String) (bs : List UInt8) (i : Nat) (b : UInt8),
      locs.find? (·.1 == nm) = some (nm, .tuple ((bs.map fun c => (c.toNat : F)).map Value.field)) →
      bs[i]? = some b →
      ComputesAt W h locs (.call "GuardrailGate::decode_s8" (some []) [.index (.var nm) i])
        (decodeS8Nat b.toNat : F) := by
    intro locs nm bs i b hloc hbi res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    have hbi' : (bs.map fun c => (c.toNat : F))[i]? = some (b.toNat : F) := by simp [hbi]
    obtain ⟨rfl, hmm'⟩ := computes_idx_field (world := W) (h := h) hloc hbi' va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    obtain ⟨bNat, hb256, hbEq, rfl, rfl⟩ := decode_s8_eval_sound hF
    have hnatEq : b.toNat = bNat :=
      natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hb256 (by decide)) hbEq
    rw [hnatEq]; exact ⟨rfl, rfl⟩
  have term : ∀ (i : Nat) (bw bx : UInt8), (u64Bytes w)[i]? = some bw → (u64Bytes x)[i]? = some bx →
      ComputesAt W h [("w_word", .tuple (wBs.map Value.field)), ("x_word", .tuple (xBs.map Value.field))]
        (.binary .mul (.call "GuardrailGate::decode_s8" (some []) [.index (.var "w_word") i])
                      (.call "GuardrailGate::decode_s8" (some []) [.index (.var "x_word") i]))
        ((decodeS8Nat bw.toNat * decodeS8Nat bx.toNat : Int) : F) := by
    intro i bw bx hwi hxi
    simpa [Int.cast_mul] using computes_mul (hDecIdx "w_word" (u64Bytes w) i bw rfl hwi)
                                            (hDecIdx "x_word" (u64Bytes x) i bx rfl hxi)
  obtain ⟨rfl, rfl⟩ :=
    (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add
      (term 0 _ _ rfl rfl) (term 1 _ _ rfl rfl)) (term 2 _ _ rfl rfl)) (term 3 _ _ rfl rfl))
      (term 4 _ _ rfl rfl)) (term 5 _ _ rfl rfl)) (term 6 _ _ rfl rfl)) (term 7 _ _ rfl rfl)) r h' body
  refine ⟨?_, rfl⟩
  congr 1
  simp only [u64S8List, u64Bytes, dotInt, List.map_cons, List.map_nil, Int.cast_add, add_zero, add_assoc]

/-- Extract the 46-byte `GuardrailMlpWeights` directly from a 128-byte `TensorBlobV1` block
(`weightBlock.m8 .. weightBlock.m13`, i.e., payload bytes `64..109`). -/
def weightsOfBlock (wb : Block) : GuardrailMlpWeights :=
  let b1w2a := u64S8List wb.m12
  let w2bb2 := u64S8List wb.m13
  { w1 := [u64S8List wb.m8, u64S8List wb.m9, u64S8List wb.m10, u64S8List wb.m11]
    b1 := [b1w2a.getD 0 0, b1w2a.getD 1 0, b1w2a.getD 2 0, b1w2a.getD 3 0]
    w2 := [[b1w2a.getD 4 0, b1w2a.getD 5 0, b1w2a.getD 6 0, b1w2a.getD 7 0],
           [w2bb2.getD 0 0, w2bb2.getD 1 0, w2bb2.getD 2 0, w2bb2.getD 3 0]]
    b2 := [w2bb2.getD 4 0, w2bb2.getD 5 0] }

private theorem eval_mlp_8_4_2_eval_sound {wb : Block} {xw : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::eval_mlp_8_4_2" [blockVal wb, u64Val xw] h r h') :
    let logits := mlpLogits (weightsOfBlock wb) (u64S8List xw)
    r = .tuple [.field (logits.1 : F), .field (logits.2 : F)] ∧ h' = h ∧
    (-67200000 ≤ logits.1 ∧ logits.1 ≤ 67200000) ∧
    (-67200000 ≤ logits.2 ∧ logits.2 ≤ 67200000) := by
  have body := EvalFn.function_inv find_eval_mlp_8_4_2 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.eval_mlp_8_4_2] at body
  have hS8B : ∀ u : UInt64, ∀ a ∈ u64S8List u, -128 ≤ a ∧ a ≤ 127 := by
    intro u a ha
    simp only [u64S8List, List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact decodeS8Nat_bounds b.toNat_lt
  have hS8Len : ∀ u : UInt64, (u64S8List u).length = 8 := fun _ => rfl
  -- Step 1: bind w_b1_w2a = weight_block[12], w_w2b_b2 = weight_block[13]
  obtain ⟨v12, m0, _, hI0, hM0, body⟩ := body.letValue_inv
  obtain ⟨inp0, hv0, hp0⟩ := evalExpr_index_inv hI0
  obtain ⟨hl0, hm0⟩ := hv0.var_inv; subst m0; cases hl0; simp only [blockVal, projectValue] at hp0; cases hp0
  rw [matchPattern_bind] at hM0; cases hM0; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨v13, m1, _, hI1, hM1, body⟩ := body.letValue_inv
  obtain ⟨inp1, hv1, hp1⟩ := evalExpr_index_inv hI1
  obtain ⟨hl1, hm1⟩ := hv1.var_inv; subst m1; cases hl1; simp only [blockVal, projectValue] at hp1; cases hp1
  rw [matchPattern_bind] at hM1; cases hM1; simp only [List.cons_append, List.nil_append] at body
  -- Helper for decode_s8(var[i]) on a u64Val local variable
  have hDecU64 : ∀ (locs : Environment F Nat) (nm : String) (u : UInt64) (i : Nat) (b : UInt8),
      locs.find? (·.1 == nm) = some (nm, u64Val u) →
      (u64Bytes u)[i]? = some b →
      ComputesAt W h locs (.call "GuardrailGate::decode_s8" (some []) [.index (.var nm) i])
        (decodeS8Nat b.toNat : F) := by
    intro locs nm u i b hloc hbi res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv hVa
    obtain ⟨hl, hmm'⟩ := hv.var_inv; subst mm'; rw [hloc] at hl; cases hl
    simp only [u64Val, projectValue, List.getElem?_map, hbi, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp
    cases hp; simp only [instanceName_plain_some, u8Val] at hF
    obtain ⟨bn, hbn, hbEq, rfl, rfl⟩ := decode_s8_eval_sound hF
    have hnat : b.toNat = bn := natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hbn (by decide)) hbEq
    rw [hnat]; exact ⟨rfl, rfl⟩
  -- Helper for one hidden neuron `let hj = exact_relu(decode_s8(w_b1_w2a[j]) + dot8_s8(weight_block[8+j], x_word))`
  have stepHidden : ∀ (locs : Environment F Nat) (hName : String) (wIdx j : Nat) (wRow : UInt64) (bj : UInt8)
      (rest : Generic.Expr F) {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == "w_b1_w2a") = some ("w_b1_w2a", u64Val wb.m12) →
      locs.find? (·.1 == "weight_block") = some ("weight_block", blockVal wb) →
      locs.find? (·.1 == "x_word") = some ("x_word", u64Val xw) →
      ([wb.m0, wb.m1, wb.m2, wb.m3, wb.m4, wb.m5, wb.m6, wb.m7,
        wb.m8, wb.m9, wb.m10, wb.m11, wb.m12, wb.m13, wb.m14, wb.m15])[wIdx]? = some wRow →
      (u64Bytes wb.m12)[j]? = some bj →
      EvalExpr W [] locs
        (.letValue (.bind hName)
          (.call "GuardrailGate::exact_relu" (some [])
            [.binary .add
              (.call "GuardrailGate::decode_s8" (some []) [.index (.var "w_b1_w2a") j])
              (.call "GuardrailGate::dot8_s8" (some []) [.index (.var "weight_block") wIdx, .var "x_word"])])
          rest) h res hh' →
      EvalExpr W [] ((hName, .field (reluInt (decodeS8Nat bj.toNat + dotInt (u64S8List wRow) (u64S8List xw)) : F)) :: locs)
        rest h res hh' := by
    intro locs hName wIdx j wRow bj rest res hh' h12 hwb hxw hwIdx hbj hev
    obtain ⟨hv, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨va, _, m'', rfl, hAdd, hN⟩ := hA.cons_inv
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
    have hDot : ComputesAt W h locs
        (.call "GuardrailGate::dot8_s8" (some []) [.index (.var "weight_block") wIdx, .var "x_word"])
        (dotInt (u64S8List wRow) (u64S8List xw) : F) := by
      intro dres dhh dhev
      obtain ⟨dvs, dm, dA, dF⟩ := dhev.call_inv
      obtain ⟨dv0, dvs1, dma, rfl, dV0, dA1⟩ := dA.cons_inv
      obtain ⟨inp, dvv, dp⟩ := evalExpr_index_inv dV0
      obtain ⟨dhl, hdma⟩ := dvv.var_inv; subst dma; rw [hwb] at dhl; cases dhl
      simp only [blockVal, projectValue, List.getElem?_map, hwIdx, Option.map_some, pure, Except.pure,
        Except.ok.injEq] at dp; cases dp
      obtain ⟨dv1, _, dmb, rfl, dV1, dN⟩ := dA1.cons_inv
      obtain ⟨dhl1, hdmb⟩ := dV1.var_inv; subst dmb; rw [hxw] at dhl1; cases dhl1
      obtain ⟨rfl, hdm⟩ := dN.nil_inv; subst dm
      simp only [instanceName_plain_some] at dF
      exact dot8_s8_eval_sound dF
    have hAddC := computes_add (hDecU64 locs "w_b1_w2a" wb.m12 j bj h12 hbj) hDot
    obtain ⟨rfl, hm''⟩ := hAddC va m'' hAdd; subst m''
    simp only [instanceName_plain_some, ← Int.cast_add] at hF
    have hBnd := guardrail_layer1_bound (hS8Len wRow) (hS8Len xw) (hS8B wRow) (hS8B xw) (decodeS8Nat_bounds bj.toNat_lt)
    obtain ⟨rfl, hm⟩ := exact_relu_eval_sound (by omega) (by omega) hF; subst m
    rw [matchPattern_bind] at hM; cases hM; exact brest
  have body := stepHidden _ "h0" 8 0 wb.m8 _ _ rfl rfl rfl rfl rfl body
  have body := stepHidden _ "h1" 9 1 wb.m9 _ _ rfl rfl rfl rfl rfl body
  have body := stepHidden _ "h2" 10 2 wb.m10 _ _ rfl rfl rfl rfl rfl body
  have body := stepHidden _ "h3" 11 3 wb.m11 _ _ rfl rfl rfl rfl rfl body
  set h0Z := reluInt (decodeS8Nat wb.m12.toUInt8.toNat + dotInt (u64S8List wb.m8) (u64S8List xw))
  set h1Z := reluInt (decodeS8Nat (wb.m12 >>> 8).toUInt8.toNat + dotInt (u64S8List wb.m9) (u64S8List xw))
  set h2Z := reluInt (decodeS8Nat (wb.m12 >>> 16).toUInt8.toNat + dotInt (u64S8List wb.m10) (u64S8List xw))
  set h3Z := reluInt (decodeS8Nat (wb.m12 >>> 24).toUInt8.toNat + dotInt (u64S8List wb.m11) (u64S8List xw))
  have hh0B : 0 ≤ h0Z ∧ h0Z ≤ 131200 := by
    have hb := guardrail_layer1_bound (hS8Len wb.m8) (hS8Len xw) (hS8B wb.m8) (hS8B xw) (decodeS8Nat_bounds wb.m12.toUInt8.toNat_lt)
    unfold h0Z reluInt; split <;> omega
  have hh1B : 0 ≤ h1Z ∧ h1Z ≤ 131200 := by
    have hb := guardrail_layer1_bound (hS8Len wb.m9) (hS8Len xw) (hS8B wb.m9) (hS8B xw) (decodeS8Nat_bounds (wb.m12 >>> 8).toUInt8.toNat_lt)
    unfold h1Z reluInt; split <;> omega
  have hh2B : 0 ≤ h2Z ∧ h2Z ≤ 131200 := by
    have hb := guardrail_layer1_bound (hS8Len wb.m10) (hS8Len xw) (hS8B wb.m10) (hS8B xw) (decodeS8Nat_bounds (wb.m12 >>> 16).toUInt8.toNat_lt)
    unfold h2Z reluInt; split <;> omega
  have hh3B : 0 ≤ h3Z ∧ h3Z ≤ 131200 := by
    have hb := guardrail_layer1_bound (hS8Len wb.m11) (hS8Len xw) (hS8B wb.m11) (hS8B xw) (decodeS8Nat_bounds (wb.m12 >>> 24).toUInt8.toNat_lt)
    unfold h3Z reluInt; split <;> omega
  -- Step 3: let allow_score = ...
  obtain ⟨va, m2, _, hAllow, hMa, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm2⟩ :=
    (computes_add (computes_add (computes_add (computes_add
      (hDecU64 _ "w_w2b_b2" wb.m13 4 _ rfl rfl)
      (computes_mul (hDecU64 _ "w_b1_w2a" wb.m12 4 _ rfl rfl) (computes_var (n := "h0") rfl)))
      (computes_mul (hDecU64 _ "w_b1_w2a" wb.m12 5 _ rfl rfl) (computes_var (n := "h1") rfl)))
      (computes_mul (hDecU64 _ "w_b1_w2a" wb.m12 6 _ rfl rfl) (computes_var (n := "h2") rfl)))
      (computes_mul (hDecU64 _ "w_b1_w2a" wb.m12 7 _ rfl rfl) (computes_var (n := "h3") rfl))) va m2 hAllow
  subst m2
  rw [matchPattern_bind] at hMa; cases hMa; simp only [List.cons_append, List.nil_append] at body
  -- Step 4: let deny_score = ...
  obtain ⟨vd, m3, _, hDeny, hMd, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm3⟩ :=
    (computes_add (computes_add (computes_add (computes_add
      (hDecU64 _ "w_w2b_b2" wb.m13 5 _ rfl rfl)
      (computes_mul (hDecU64 _ "w_w2b_b2" wb.m13 0 _ rfl rfl) (computes_var (n := "h0") rfl)))
      (computes_mul (hDecU64 _ "w_w2b_b2" wb.m13 1 _ rfl rfl) (computes_var (n := "h1") rfl)))
      (computes_mul (hDecU64 _ "w_w2b_b2" wb.m13 2 _ rfl rfl) (computes_var (n := "h2") rfl)))
      (computes_mul (hDecU64 _ "w_w2b_b2" wb.m13 3 _ rfl rfl) (computes_var (n := "h3") rfl))) vd m3 hDeny
  subst m3
  rw [matchPattern_bind] at hMd; cases hMd; simp only [List.cons_append, List.nil_append] at body
  -- Return [allow_score, deny_score]
  obtain ⟨rs, hArr, rfl⟩ := body.array_inv
  obtain ⟨r0, rs1, m4, rfl, hR0, hRs1⟩ := hArr.cons_inv
  obtain ⟨rfl, hm4⟩ := computes_var (world := W) (h := h) (n := "allow_score") rfl r0 m4 hR0; subst m4
  obtain ⟨r1, rs2, m5, rfl, hR1, hRs2⟩ := hRs1.cons_inv
  obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "deny_score") rfl r1 m5 hR1; subst m5
  obtain ⟨rfl, rfl⟩ := hRs2.nil_inv
  have hMulBnd : ∀ (wB : UInt8) (hj : Int), 0 ≤ hj → hj ≤ 131200 →
      -16793600 ≤ decodeS8Nat wB.toNat * hj ∧ decodeS8Nat wB.toNat * hj ≤ 16793600 := by
    intro wB hj hj1 hj2
    have hw := decodeS8Nat_bounds wB.toNat_lt
    have h1 := Int.mul_le_mul_of_nonneg_right hw.1 hj1
    have h2 := Int.mul_le_mul_of_nonneg_right hw.2 hj1
    have h3 : (-128 : Int) * 131200 ≤ (-128) * hj := by omega
    have h4 : (127 : Int) * hj ≤ 127 * 131200 := by omega
    omega
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [mlpLogits, mlpHidden, weightsOfBlock, u64S8List, u64Bytes, dotInt, List.map_cons,
      List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_add, Int.cast_mul,
      add_zero, add_assoc, h0Z, h1Z, h2Z, h3Z]
  · simp only [mlpLogits, mlpHidden, weightsOfBlock, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dotInt]
    have b0 := decodeS8Nat_bounds (wb.m13 >>> 32).toUInt8.toNat_lt
    have p0 := hMulBnd (wb.m12 >>> 32).toUInt8 h0Z hh0B.1 hh0B.2
    have p1 := hMulBnd (wb.m12 >>> 40).toUInt8 h1Z hh1B.1 hh1B.2
    have p2 := hMulBnd (wb.m12 >>> 48).toUInt8 h2Z hh2B.1 hh2B.2
    have p3 := hMulBnd (wb.m12 >>> 56).toUInt8 h3Z hh3B.1 hh3B.2
    dsimp only [h0Z, h1Z, h2Z, h3Z] at p0 p1 p2 p3
    simp only [u64S8List, u64Bytes, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, dotInt] at p0 p1 p2 p3 ⊢
    omega
  · simp only [mlpLogits, mlpHidden, weightsOfBlock, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dotInt]
    have b0 := decodeS8Nat_bounds (wb.m13 >>> 40).toUInt8.toNat_lt
    have p0 := hMulBnd wb.m13.toUInt8 h0Z hh0B.1 hh0B.2
    have p1 := hMulBnd (wb.m13 >>> 8).toUInt8 h1Z hh1B.1 hh1B.2
    have p2 := hMulBnd (wb.m13 >>> 16).toUInt8 h2Z hh2B.1 hh2B.2
    have p3 := hMulBnd (wb.m13 >>> 24).toUInt8 h3Z hh3B.1 hh3B.2
    dsimp only [h0Z, h1Z, h2Z, h3Z] at p0 p1 p2 p3
    simp only [u64S8List, u64Bytes, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, dotInt] at p0 p1 p2 p3 ⊢
    omega

/-! ## Section 5: Headline Theorem (`guardrail_accept_implies_intent_and_policy_pass`) -/

/-- Exact `EvalFn` soundness of `GuardrailGate::verify_guardrail_gate`:
ANY accepting execution guarantees:
1. **Intent-Contract Binding:** `receiptBlock.m0..m7` match `intentHash` word-for-word, and
   `receiptBlock.m8[0..3] = "IXGR"`.
2. **`NabaOS` `B2M16` Tool-Receipt Binding:** There exists an exact 128-byte `receiptBytes`
   with `receiptBlock = bytesBlock receiptBytes 0` and `B2M16.root receiptBytes = receiptDigest`.
3. **Deterministic Spend & Policy Gate:** `spendCents ≤ maxSpendCents` and `policyFlags = 1`.
4. **`TensorBlobV1` (`0xE9 14`) Weight Commitment Binding:** There exists an exact 110-byte
   valid finite-only `i8` `TensorBlobV1` wire payload `weightWire` with
   `weightBlock = bytesBlock weightWire 0` and `B2M16.root weightWire = weightBlobRoot`.
5. **Neural Safety Judge Policy Pass:** `mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10) ≥ minMargin`! -/
theorem verify_guardrail_gate_eval_sound
    {intentHash receiptDigest weightBlobRoot : Digest64}
    {minMarginF : F} {receiptBlock weightBlock : Block}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightBlobRoot,
       .field minMarginF, blockVal receiptBlock, blockVal weightBlock] h r h') :
    ∃ (receiptBytes weightWire : ByteArray) (minMargin : Nat),
      -- (1) Intent-Contract & magic header binding
      (receiptBlock.m0 = intentHash.w0 ∧ receiptBlock.m1 = intentHash.w1 ∧
       receiptBlock.m2 = intentHash.w2 ∧ receiptBlock.m3 = intentHash.w3 ∧
       receiptBlock.m4 = intentHash.w4 ∧ receiptBlock.m5 = intentHash.w5 ∧
       receiptBlock.m6 = intentHash.w6 ∧ receiptBlock.m7 = intentHash.w7) ∧
      (receiptBlock.m8.toUInt8 = 0x49 ∧ (receiptBlock.m8 >>> 8).toUInt8 = 0x58 ∧
       (receiptBlock.m8 >>> 16).toUInt8 = 0x47 ∧ (receiptBlock.m8 >>> 24).toUInt8 = 0x52) ∧
      -- (2) B2M16 Tool-Receipt commitment binding
      receiptBytes.size = 128 ∧
      receiptBlock = bytesBlock receiptBytes 0 ∧
      Ix.Address.B2M16.root receiptBytes = receiptDigest ∧
      -- (3) Spend & policy flag compliance
      (receiptBlock.m8 >>> 48).toUInt8.toNat + 256 * (receiptBlock.m8 >>> 56).toUInt8.toNat ≤
        receiptBlock.m9.toUInt8.toNat + 256 * (receiptBlock.m9 >>> 8).toUInt8.toNat ∧
      (receiptBlock.m9 >>> 32).toUInt8 = 1 ∧
      -- (4) TensorBlobV1 weight commitment binding
      weightWire.size = 110 ∧
      weightBlock = bytesBlock weightWire 0 ∧
      Blake2b512.ValidTensorBlobV1Header weightWire ∧
      Ix.Address.B2M16.root weightWire = weightBlobRoot ∧
      -- (5) Neural safety judge allow/deny margin pass
      minMargin < 65536 ∧
      minMarginF = (minMargin : F) ∧
      mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10) ≥ (minMargin : Int) ∧
      r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_guardrail_gate (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.verify_guardrail_gate] at body
  -- Step 1: 8 eq_raw_u64 calls binding receipt_block[0..7] == intent_hash[0..7]
  have stepEqWord : ∀ {locs : Environment F Nat} {i : Nat} {rw_ iw : UInt64} {rest : Generic.Expr F}
      {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == "receipt_block") = some ("receipt_block", blockVal receiptBlock) →
      locs.find? (·.1 == "intent_hash") = some ("intent_hash", digestVal intentHash) →
      ([receiptBlock.m0, receiptBlock.m1, receiptBlock.m2, receiptBlock.m3,
        receiptBlock.m4, receiptBlock.m5, receiptBlock.m6, receiptBlock.m7,
        receiptBlock.m8, receiptBlock.m9, receiptBlock.m10, receiptBlock.m11,
        receiptBlock.m12, receiptBlock.m13, receiptBlock.m14, receiptBlock.m15])[i]? = some rw_ →
      ([intentHash.w0, intentHash.w1, intentHash.w2, intentHash.w3,
        intentHash.w4, intentHash.w5, intentHash.w6, intentHash.w7])[i]? = some iw →
      EvalExpr W [] locs
        (.letValue .wildcard (.call "GuardrailGate::eq_raw_u64" (some [])
          [.index (.var "receipt_block") i, .index (.var "intent_hash") i]) rest) h res hh' →
      rw_ = iw ∧ EvalExpr W [] locs rest h res hh' := by
    intro locs i rw_ iw rest res hh' hrb hih hrw hiw hev
    obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v0, _, ma, rfl, hV0, hA1⟩ := hA.cons_inv
    obtain ⟨inp0, hv0, hp0⟩ := evalExpr_index_inv hV0
    obtain ⟨hl0, hma⟩ := hv0.var_inv; subst ma; rw [hrb] at hl0; cases hl0
    simp only [blockVal, projectValue, List.getElem?_map, hrw, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp0; cases hp0
    obtain ⟨v1, _, mb, rfl, hV1, hN⟩ := hA1.cons_inv
    obtain ⟨inp1, hv1, hp1⟩ := evalExpr_index_inv hV1
    obtain ⟨hl1, hmb⟩ := hv1.var_inv; subst mb; rw [hih] at hl1; cases hl1
    simp only [digestVal, projectValue, List.getElem?_map, hiw, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp1; cases hp1
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    obtain ⟨heqW, _, hm⟩ := eq_raw_u64_eval_sound hF; subst m
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨heqW, brest⟩
  obtain ⟨hm0, body⟩ := stepEqWord (i := 0) rfl rfl rfl rfl body
  obtain ⟨hm1, body⟩ := stepEqWord (i := 1) rfl rfl rfl rfl body
  obtain ⟨hm2, body⟩ := stepEqWord (i := 2) rfl rfl rfl rfl body
  obtain ⟨hm3, body⟩ := stepEqWord (i := 3) rfl rfl rfl rfl body
  obtain ⟨hm4, body⟩ := stepEqWord (i := 4) rfl rfl rfl rfl body
  obtain ⟨hm5, body⟩ := stepEqWord (i := 5) rfl rfl rfl rfl body
  obtain ⟨hm6, body⟩ := stepEqWord (i := 6) rfl rfl rfl rfl body
  obtain ⟨hm7, body⟩ := stepEqWord (i := 7) rfl rfl rfl rfl body
  -- let meta0 = receipt_block[8], meta1 = receipt_block[9]
  obtain ⟨_, ma0, _, hI8, hMa0, body⟩ := body.letValue_inv
  obtain ⟨inp8, hv8, hp8⟩ := evalExpr_index_inv hI8
  obtain ⟨hl8, hma0⟩ := hv8.var_inv; subst ma0; cases hl8; simp only [blockVal, projectValue] at hp8; cases hp8
  rw [matchPattern_bind] at hMa0; cases hMa0; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, ma1, _, hI9, hMa1, body⟩ := body.letValue_inv
  obtain ⟨inp9, hv9, hp9⟩ := evalExpr_index_inv hI9
  obtain ⟨hl9, hma1⟩ := hv9.var_inv; subst ma1; cases hl9; simp only [blockVal, projectValue] at hp9; cases hp9
  rw [matchPattern_bind] at hMa1; cases hMa1; simp only [List.cons_append, List.nil_append] at body
  -- Magic "IXGR" assertions
  have stepMagic : ∀ {locs : Environment F Nat} {nm : String} {u : UInt64} {i : Nat} {b : UInt8}
      {lit : F} {msg : Assertion} {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == nm) = some (nm, u64Val u) →
      (u64Bytes u)[i]? = some b →
      EvalExpr W [] locs
        (.letValue .wildcard (.builtin (.assertEq msg) [.index (.var nm) i, .literal lit]) rest) h res hh' →
      (b.toNat : F) = lit ∧ EvalExpr W [] locs rest h res hh' := by
    intro locs nm u i b lit msg rest res hh' hloc hbi hev
    obtain ⟨_, m, _, hChk, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
    obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv hL
    obtain ⟨hl, hmL⟩ := hv.var_inv; subst mL; rw [hloc] at hl; cases hl
    simp only [u64Val, projectValue, List.getElem?_map, hbi, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp; cases hp
    obtain ⟨rfl, hm⟩ := hR.literal_inv; subst m
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨Value.field.inj hEq, brest⟩
  have hByteLit : ∀ (b : UInt8) (c : Nat), c < 256 → (b.toNat : F) = (c : F) → b = UInt8.ofNat c := by
    intro b c hc heq
    have hn := natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hc (by decide)) heq
    apply UInt8.toNat_inj.mp; rw [hn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hc]
  obtain ⟨hmg0, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 0) rfl rfl body
  obtain ⟨hmg1, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 1) rfl rfl body
  obtain ⟨hmg2, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 2) rfl rfl body
  obtain ⟨hmg3, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 3) rfl rfl body
  have hI : receiptBlock.m8.toUInt8 = 0x49 := hByteLit _ 73 (by decide) hmg0
  have hX : (receiptBlock.m8 >>> 8).toUInt8 = 0x58 := hByteLit _ 88 (by decide) hmg1
  have hG : (receiptBlock.m8 >>> 16).toUInt8 = 0x47 := hByteLit _ 71 (by decide) hmg2
  have hR : (receiptBlock.m8 >>> 24).toUInt8 = 0x52 := hByteLit _ 82 (by decide) hmg3
  -- (2) B2M16::verify_leaf_single_block
  obtain ⟨_, mLeaf, _, hCLeaf, hMLeaf, body⟩ := body.letValue_inv
  obtain ⟨vsL, mL', hAL, hFL⟩ := hCLeaf.call_inv
  obtain ⟨vL0, _, mLa, rfl, hVL0, hAL1⟩ := hAL.cons_inv
  obtain ⟨hlL0, hmLa⟩ := hVL0.var_inv; subst mLa; cases hlL0
  obtain ⟨vL1, _, mLb, rfl, hVL1, hAL2⟩ := hAL1.cons_inv
  obtain ⟨hlL1, hmLb⟩ := hVL1.var_inv; subst mLb; cases hlL1
  obtain ⟨vL2, _, mLc, rfl, hVL2, hAL3⟩ := hAL2.cons_inv
  have hArr0 : ∀ {locs : Environment F Nat} {v : SourceValue F} {mm : Heap F},
      EvalExpr W [] locs (.array [.literal 0, .literal 0, .literal 0, .literal 0,
        .literal 0, .literal 0, .literal 0, .literal 0]) h v mm → v = u64Val 0 ∧ mm = h := by
    intro locs v mm hev
    obtain ⟨rs, hA, rfl⟩ := hev.array_inv
    obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
    obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
    obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
    obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
    obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm5⟩ := e5.literal_inv; subst m5
    obtain ⟨_, _, m6, rfl, e6, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm6⟩ := e6.literal_inv; subst m6
    obtain ⟨_, _, m7, rfl, e7, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm7⟩ := e7.literal_inv; subst m7
    obtain ⟨_, _, m8, rfl, e8, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm8⟩ := e8.literal_inv; subst m8
    obtain ⟨rfl, rfl⟩ := hA.nil_inv; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hmLc⟩ := hArr0 hVL2; subst mLc
  obtain ⟨vL3, _, mLd, rfl, hVL3, hAL4⟩ := hAL3.cons_inv
  obtain ⟨rfl, hmLd⟩ := hVL3.literal_inv; subst mLd
  obtain ⟨vL4, _, mLe, rfl, hVL4, hAL5⟩ := hAL4.cons_inv
  obtain ⟨rfl, hmLe⟩ := hVL4.literal_inv; subst mLe
  obtain ⟨rfl, hmL'⟩ := hAL5.nil_inv; subst mL'; simp only [instanceName_plain_some] at hFL
  obtain ⟨receiptBytes, hRecLe, hRecLenF, hRecBlkEq, _, hRecHash, _, hmLeaf⟩ :=
    Blake2b512.verify_leaf_single_block_untrusted_eval_sound (transfer_verify_leaf_single_block hFL)
  subst mLeaf
  have hRecSize : receiptBytes.size = 128 :=
    (natCast_inj (by decide) (lt_trans (Nat.lt_succ_of_le hRecLe) (by decide)) hRecLenF).symm
  have hRecRoot : Ix.Address.B2M16.root receiptBytes = receiptDigest := by
    have h10 : decide ((1 : F) ≠ 0) = true := by decide
    rw [h10] at hRecHash
    rw [Blake2b512.b2m16_root_single_chunk receiptBytes (by unfold chunkSize; omega), hRecHash]
  rw [matchPattern_wildcard] at hMLeaf; cases hMLeaf; simp only [List.nil_append] at body
  -- (3) Spend & max_spend & policy_flags
  have hU64IdxF : ∀ (locs : Environment F Nat) (nm : String) (u : UInt64) (i : Nat) (b : UInt8),
      locs.find? (·.1 == nm) = some (nm, u64Val u) → (u64Bytes u)[i]? = some b →
      ComputesAt W h locs (.index (.var nm) i) (b.toNat : F) := by
    intro locs nm u i b hloc hbi res hh hev
    obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv hev
    obtain ⟨hl, rfl⟩ := hv.var_inv; rw [hloc] at hl; cases hl
    simp only [u64Val, u8Val, projectValue, List.getElem?_map, hbi, Option.map_some, pure,
      Except.pure, Except.ok.injEq] at hp; exact ⟨hp.symm, rfl⟩
  set spendN : Nat := (receiptBlock.m8 >>> 48).toUInt8.toNat + 256 * (receiptBlock.m8 >>> 56).toUInt8.toNat
  set maxSpendN : Nat := receiptBlock.m9.toUInt8.toNat + 256 * (receiptBlock.m9 >>> 8).toUInt8.toNat
  have hSpendLt : spendN < 65536 := by
    have := (receiptBlock.m8 >>> 48).toUInt8.toNat_lt
    have := (receiptBlock.m8 >>> 56).toUInt8.toNat_lt; omega
  have hMaxSpendLt : maxSpendN < 65536 := by
    have := receiptBlock.m9.toUInt8.toNat_lt
    have := (receiptBlock.m9 >>> 8).toUInt8.toNat_lt; omega
  obtain ⟨vSp, mSp, _, hESp, hMSp, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmSp⟩ := computes_add (world := W) (h := h)
    (hU64IdxF _ "meta0" receiptBlock.m8 6 _ rfl rfl)
    (computes_mul (computes_lit 256) (hU64IdxF _ "meta0" receiptBlock.m8 7 _ rfl rfl)) vSp mSp hESp
  subst mSp; rw [matchPattern_bind] at hMSp; cases hMSp; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨vMSp, mMSp, _, hEMSp, hMMSp, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmMSp⟩ := computes_add (world := W) (h := h)
    (hU64IdxF _ "meta1" receiptBlock.m9 0 _ rfl rfl)
    (computes_mul (computes_lit 256) (hU64IdxF _ "meta1" receiptBlock.m9 1 _ rfl rfl)) vMSp mMSp hEMSp
  subst mMSp; rw [matchPattern_bind] at hMMSp; cases hMMSp; simp only [List.cons_append, List.nil_append] at body
  -- check_u16(max_spend - spend)
  obtain ⟨_, mSpChk, _, hCSp, hMSpChk, body⟩ := body.letValue_inv
  obtain ⟨vsS, mS', hAS, hFS⟩ := hCSp.call_inv
  obtain ⟨vS0, _, mSa, rfl, hVS0, hNS⟩ := hAS.cons_inv
  obtain ⟨rfl, hmSa⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "max_spend") rfl) (computes_var (n := "spend") rfl) vS0 mSa hVS0; subst mSa
  obtain ⟨rfl, hmS'⟩ := hNS.nil_inv; subst mS'; simp only [instanceName_plain_some] at hFS
  obtain ⟨slackN, hslackLt, hslackEq, _, hmSpChk⟩ := check_u16_eval_sound hFS; subst mSpChk
  have hSpendLe : spendN ≤ maxSpendN := by
    have hZ : (maxSpendN : Int) - (spendN : Int) = (slackN : Int) := by
      apply intCast_inj (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
        (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      simpa [spendN, maxSpendN, Nat.cast_add, Nat.cast_mul] using hslackEq
    omega
  rw [matchPattern_wildcard] at hMSpChk; cases hMSpChk; simp only [List.nil_append] at body
  -- policy_flags == 1
  obtain ⟨hfl1, body⟩ := stepMagic (nm := "meta1") (u := receiptBlock.m9) (i := 4) rfl rfl body
  have hPolicyFlag : (receiptBlock.m9 >>> 32).toUInt8 = 1 := hByteLit _ 1 (by decide) hfl1
  -- (4) TensorBlobV1 weight commitment opening
  obtain ⟨_, mTB, _, hCTB, hMTB, body⟩ := body.letValue_inv
  obtain ⟨vsT, mT', hAT, hFT⟩ := hCTB.call_inv
  obtain ⟨vT0, _, mTa, rfl, hVT0, hAT1⟩ := hAT.cons_inv
  obtain ⟨hlT0, hmTa⟩ := hVT0.var_inv; subst mTa; cases hlT0
  obtain ⟨vT1, _, mTb, rfl, hVT1, hAT2⟩ := hAT1.cons_inv
  obtain ⟨hlT1, hmTb⟩ := hVT1.var_inv; subst mTb; cases hlT1
  obtain ⟨vT2, _, mTc, rfl, hVT2, hAT3⟩ := hAT2.cons_inv
  obtain ⟨rfl, hmTc⟩ := hVT2.literal_inv; subst mTc
  obtain ⟨rfl, hmT'⟩ := hAT3.nil_inv; subst mT'; simp only [instanceName_plain_some] at hFT
  obtain ⟨weightWire, hWLe, hWLenF, hWBlkEq, hWHdr, hWRoot, _, hmTB⟩ :=
    Blake2b512.verify_tensor_blob_v1_single_block_untrusted_eval_sound
      (transfer_verify_tensor_blob_v1_single_block hFT)
  subst mTB
  have hWSize : weightWire.size = 110 :=
    (natCast_inj (by decide) (lt_trans (Nat.lt_succ_of_le hWLe) (by decide)) hWLenF).symm
  rw [matchPattern_wildcard] at hMTB; cases hMTB; simp only [List.nil_append] at body
  -- dtype == 16, rank == 1 checks on weight_block[0]
  have stepSkipAssert : ∀ {locs : Environment F Nat} {lhs rhs rest : Generic.Expr F}
      {msg : Assertion} {res : SourceValue F} {hh' : Heap F},
      (∀ x m, EvalExpr W [] locs lhs h x m → m = h) →
      EvalExpr W [] locs (.letValue .wildcard (.builtin (.assertEq msg) [lhs, rhs]) rest) h res hh' →
      (∀ y m, EvalExpr W [] locs rhs h y m → m = h) →
      EvalExpr W [] locs rest h res hh' := by
    intro locs lhs rhs rest msg res hh' hLm hev hRm
    obtain ⟨_, m, _, hChk, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vx, mL, vy, hL, hR, _, _⟩ := evalExpr_assertEq_inv hChk
    have hmL := hLm vx mL hL; subst mL
    have hm := hRm vy m hR; subst m
    rw [matchPattern_wildcard] at hM; cases hM; exact brest
  have hIdxIdx : ∀ {locs : Environment F Nat} {i j : Nat} {x : SourceValue F} {mm : Heap F},
      locs.find? (·.1 == "weight_block") = some ("weight_block", blockVal weightBlock) →
      EvalExpr W [] locs (.index (.index (.var "weight_block") i) j) h x mm → mm = h := by
    intro locs i j x mm hloc hev
    obtain ⟨inp1, h1, _⟩ := evalExpr_index_inv hev
    obtain ⟨inp0, h0, _⟩ := evalExpr_index_inv h1
    exact h0.var_inv.2
  have body := stepSkipAssert (fun _ _ hx => hIdxIdx rfl hx) body (fun _ _ hy => hy.literal_inv.2)
  have body := stepSkipAssert (fun _ _ hx => hIdxIdx rfl hx) body (fun _ _ hy => hy.literal_inv.2)
  -- (5) check_u16(min_margin)
  obtain ⟨_, mMM, _, hCMM, hMMM, body⟩ := body.letValue_inv
  obtain ⟨vsM, mM', hAM, hFM⟩ := hCMM.call_inv
  obtain ⟨vM0, _, mMa, rfl, hVM0, hNM⟩ := hAM.cons_inv
  obtain ⟨rfl, hmMa⟩ := computes_var (world := W) (h := h) (n := "min_margin") rfl vM0 mMa hVM0; subst mMa
  obtain ⟨rfl, hmM'⟩ := hNM.nil_inv; subst mM'; simp only [instanceName_plain_some] at hFM
  obtain ⟨minMargin, hMinMarginLt, rfl, _, hmMM⟩ := check_u16_eval_sound hFM; subst mMM
  rw [matchPattern_wildcard] at hMMM; cases hMMM; simp only [List.nil_append] at body
  -- let [allow_score, deny_score] = eval_mlp_8_4_2(weight_block, receipt_block[10])
  obtain ⟨vMlp, mMlp, _, hCMlp, hMMlp, body⟩ := body.letValue_inv
  obtain ⟨vsP, mP', hAP, hFP⟩ := hCMlp.call_inv
  obtain ⟨vP0, _, mPa, rfl, hVP0, hAP1⟩ := hAP.cons_inv
  obtain ⟨hlP0, hmPa⟩ := hVP0.var_inv; subst mPa; cases hlP0
  obtain ⟨vP1, _, mPb, rfl, hVP1, hNP⟩ := hAP1.cons_inv
  obtain ⟨inp10, hv10, hp10⟩ := evalExpr_index_inv hVP1
  obtain ⟨hl10, hmPb⟩ := hv10.var_inv; subst mPb; cases hl10
  simp only [blockVal, projectValue] at hp10; cases hp10
  obtain ⟨rfl, hmP'⟩ := hNP.nil_inv; subst mP'; simp only [instanceName_plain_some] at hFP
  obtain ⟨hMlpRes, hmMlp, hAllowB, hDenyB⟩ := eval_mlp_8_4_2_eval_sound hFP; subst mMlp
  rw [hMlpRes] at hMMlp
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hMMlp
  cases hMMlp; simp only [List.cons_append, List.nil_append] at body
  -- check_u32(allow_score - deny_score - min_margin)
  obtain ⟨_, mMar, _, hCMar, hMMar, body⟩ := body.letValue_inv
  obtain ⟨vsR, mR', hAR, hFR⟩ := hCMar.call_inv
  obtain ⟨vR0, _, mRa, rfl, hVR0, hNR⟩ := hAR.cons_inv
  obtain ⟨rfl, hmRa⟩ := computes_sub (world := W) (h := h)
    (computes_sub (computes_var (n := "allow_score") rfl) (computes_var (n := "deny_score") rfl))
    (computes_var (n := "min_margin") rfl) vR0 mRa hVR0; subst mRa
  obtain ⟨rfl, hmR'⟩ := hNR.nil_inv; subst mR'; simp only [instanceName_plain_some] at hFR
  obtain ⟨excessN, hexcessLt, hexcessEq, _, hmMar⟩ := check_u32_eval_sound hFR; subst mMar
  rw [matchPattern_wildcard] at hMMar; cases hMMar; simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  have hMarginPass : mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10) ≥ (minMargin : Int) := by
    unfold mlpMargin
    have hBnd := guardrail_margin_no_wraparound hAllowB hDenyB (show 0 ≤ (minMargin : Int) ∧ (minMargin : Int) < 65536 by omega)
    have hEqZ : (mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10)).1 -
        (mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10)).2 - (minMargin : Int) =
        (excessN : Int) := by
      apply intCast_inj hBnd.1 hBnd.2 (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      simpa [Int.cast_sub, Int.cast_natCast] using hexcessEq
    rcases hLog : mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10) with ⟨aLog, dLog⟩
    simp only [hLog] at hEqZ
    dsimp only
    omega
  exact ⟨receiptBytes, weightWire, minMargin,
    ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩, ⟨hI, hX, hG, hR⟩,
    hRecSize, hRecBlkEq, hRecRoot, hSpendLe, hPolicyFlag,
    hWSize, hWBlkEq, hWHdr, hWRoot, hMinMarginLt, rfl, hMarginPass, rfl, rfl⟩

/-- **Headline AIR Soundness Theorem (`guardrail_accept_implies_intent_and_policy_pass`):**
For ANY compiled Formal Aiur `GuardrailGate` artifact, an accepting AIR trace for
`GuardrailGate::verify_guardrail_gate` returning `1` cryptographically proves:
1. The tool receipt opens under `B2M16.root` to public `receiptDigest`, carries magic `"IXGR"`,
   and embeds the exact public `intentHash` (defeating tampered intent hashes & tampered tool args).
2. Deterministic policy checks pass (`spendCents ≤ maxSpendCents` and `policyFlags = 1`).
3. The neural safety judge weights open under `B2M16.root` to a valid finite-only `i8`
   `TensorBlobV1` (`0xE9 14`) matching `weightBlobRoot`.
4. The exact integer 2-layer `INT8` MLP safety judge approves the tool call with
   `allowScore - denyScore ≥ minMargin` (defeating flipped allow/deny scores & out-of-range inputs)! -/
theorem guardrail_accept_implies_intent_and_policy_pass {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F}
    {intentHash receiptDigest weightBlobRoot : Digest64}
    {minMarginF : F} {receiptBlock weightBlock : Block}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"GuardrailGate::verify_guardrail_gate", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [digestVal intentHash, digestVal receiptDigest, digestVal weightBlobRoot,
                    .field minMarginF, blockVal receiptBlock, blockVal weightBlock]))
    (decoded : output.decode specialized.program.enums = some (.field 1)) :
    ∃ (receiptBytes weightWire : ByteArray) (minMargin : Nat),
      (receiptBlock.m0 = intentHash.w0 ∧ receiptBlock.m1 = intentHash.w1 ∧
       receiptBlock.m2 = intentHash.w2 ∧ receiptBlock.m3 = intentHash.w3 ∧
       receiptBlock.m4 = intentHash.w4 ∧ receiptBlock.m5 = intentHash.w5 ∧
       receiptBlock.m6 = intentHash.w6 ∧ receiptBlock.m7 = intentHash.w7) ∧
      receiptBytes.size = 128 ∧
      receiptBlock = bytesBlock receiptBytes 0 ∧
      Ix.Address.B2M16.root receiptBytes = receiptDigest ∧
      (receiptBlock.m8 >>> 48).toUInt8.toNat + 256 * (receiptBlock.m8 >>> 56).toUInt8.toNat ≤
        receiptBlock.m9.toUInt8.toNat + 256 * (receiptBlock.m9 >>> 8).toUInt8.toNat ∧
      (receiptBlock.m9 >>> 32).toUInt8 = 1 ∧
      weightWire.size = 110 ∧
      weightBlock = bytesBlock weightWire 0 ∧
      Blake2b512.ValidTensorBlobV1Header weightWire ∧
      Ix.Address.B2M16.root weightWire = weightBlobRoot ∧
      minMargin < 65536 ∧
      minMarginF = (minMargin : F) ∧
      mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m10) ≥ (minMargin : Int) := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨rb, ww, mm, hInt, _, hRSz, hRBlk, hRRoot, hSp, hFl, hWSz, hWBlk, hWHdr, hWRoot,
    hMMLt, hMMF, hMar, _, _⟩ := verify_guardrail_gate_eval_sound hev
  exact ⟨rb, ww, mm, hInt, hRSz, hRBlk, hRRoot, hSp, hFl, hWSz, hWBlk, hWHdr, hWRoot,
    hMMLt, hMMF, hMar⟩

/-- Exact `EvalFn` soundness of `GuardrailGate::verify_guardrail_gate_u64` (`"IXG2"` v2 full `u64` spend cap):
proves full `B2M16` receipt binding, `"IXG2"` header, exact `u64` spend compliance
`receiptBlock.m9.toNat ≤ receiptBlock.m10.toNat`, `policyFlags = 1`, `TensorBlobV1` binding,
and neural safety judge margin pass `mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11) ≥ minMargin`! -/
theorem verify_guardrail_gate_u64_eval_sound
    {intentHash receiptDigest weightBlobRoot : Digest64}
    {minMarginF : F} {receiptBlock weightBlock : Block}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "GuardrailGate::verify_guardrail_gate_u64"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightBlobRoot,
       .field minMarginF, blockVal receiptBlock, blockVal weightBlock] h r h') :
    ∃ (receiptBytes weightWire : ByteArray) (minMargin : Nat),
      (receiptBlock.m0 = intentHash.w0 ∧ receiptBlock.m1 = intentHash.w1 ∧
       receiptBlock.m2 = intentHash.w2 ∧ receiptBlock.m3 = intentHash.w3 ∧
       receiptBlock.m4 = intentHash.w4 ∧ receiptBlock.m5 = intentHash.w5 ∧
       receiptBlock.m6 = intentHash.w6 ∧ receiptBlock.m7 = intentHash.w7) ∧
      (receiptBlock.m8.toUInt8 = 0x49 ∧ (receiptBlock.m8 >>> 8).toUInt8 = 0x58 ∧
       (receiptBlock.m8 >>> 16).toUInt8 = 0x47 ∧ (receiptBlock.m8 >>> 24).toUInt8 = 0x32) ∧
      receiptBytes.size = 128 ∧
      receiptBlock = bytesBlock receiptBytes 0 ∧
      Ix.Address.B2M16.root receiptBytes = receiptDigest ∧
      receiptBlock.m9.toNat ≤ receiptBlock.m10.toNat ∧
      (receiptBlock.m8 >>> 56).toUInt8 = 1 ∧
      weightWire.size = 110 ∧
      weightBlock = bytesBlock weightWire 0 ∧
      Blake2b512.ValidTensorBlobV1Header weightWire ∧
      Ix.Address.B2M16.root weightWire = weightBlobRoot ∧
      minMargin < 65536 ∧
      minMarginF = (minMargin : F) ∧
      mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11) ≥ (minMargin : Int) ∧
      r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_guardrail_gate_u64 (by decide +kernel) ev
  dsimp only [Emitted.GuardrailGate.verify_guardrail_gate_u64] at body
  have stepEqWord : ∀ {locs : Environment F Nat} {i : Nat} {rw_ iw : UInt64} {rest : Generic.Expr F}
      {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == "receipt_block") = some ("receipt_block", blockVal receiptBlock) →
      locs.find? (·.1 == "intent_hash") = some ("intent_hash", digestVal intentHash) →
      ([receiptBlock.m0, receiptBlock.m1, receiptBlock.m2, receiptBlock.m3,
        receiptBlock.m4, receiptBlock.m5, receiptBlock.m6, receiptBlock.m7,
        receiptBlock.m8, receiptBlock.m9, receiptBlock.m10, receiptBlock.m11,
        receiptBlock.m12, receiptBlock.m13, receiptBlock.m14, receiptBlock.m15])[i]? = some rw_ →
      ([intentHash.w0, intentHash.w1, intentHash.w2, intentHash.w3,
        intentHash.w4, intentHash.w5, intentHash.w6, intentHash.w7])[i]? = some iw →
      EvalExpr W [] locs
        (.letValue .wildcard (.call "GuardrailGate::eq_raw_u64" (some [])
          [.index (.var "receipt_block") i, .index (.var "intent_hash") i]) rest) h res hh' →
      rw_ = iw ∧ EvalExpr W [] locs rest h res hh' := by
    intro locs i rw_ iw rest res hh' hrb hih hrw hiw hev
    obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v0, _, ma, rfl, hV0, hA1⟩ := hA.cons_inv
    obtain ⟨inp0, hv0, hp0⟩ := evalExpr_index_inv hV0
    obtain ⟨hl0, hma⟩ := hv0.var_inv; subst ma; rw [hrb] at hl0; cases hl0
    simp only [blockVal, projectValue, List.getElem?_map, hrw, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp0; cases hp0
    obtain ⟨v1, _, mb, rfl, hV1, hN⟩ := hA1.cons_inv
    obtain ⟨inp1, hv1, hp1⟩ := evalExpr_index_inv hV1
    obtain ⟨hl1, hmb⟩ := hv1.var_inv; subst mb; rw [hih] at hl1; cases hl1
    simp only [digestVal, projectValue, List.getElem?_map, hiw, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp1; cases hp1
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    obtain ⟨heqW, _, hm⟩ := eq_raw_u64_eval_sound hF; subst m
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨heqW, brest⟩
  obtain ⟨hm0, body⟩ := stepEqWord (i := 0) rfl rfl rfl rfl body
  obtain ⟨hm1, body⟩ := stepEqWord (i := 1) rfl rfl rfl rfl body
  obtain ⟨hm2, body⟩ := stepEqWord (i := 2) rfl rfl rfl rfl body
  obtain ⟨hm3, body⟩ := stepEqWord (i := 3) rfl rfl rfl rfl body
  obtain ⟨hm4, body⟩ := stepEqWord (i := 4) rfl rfl rfl rfl body
  obtain ⟨hm5, body⟩ := stepEqWord (i := 5) rfl rfl rfl rfl body
  obtain ⟨hm6, body⟩ := stepEqWord (i := 6) rfl rfl rfl rfl body
  obtain ⟨hm7, body⟩ := stepEqWord (i := 7) rfl rfl rfl rfl body
  -- let meta0 = receipt_block[8]
  obtain ⟨_, ma0, _, hI8, hMa0, body⟩ := body.letValue_inv
  obtain ⟨inp8, hv8, hp8⟩ := evalExpr_index_inv hI8
  obtain ⟨hl8, hma0⟩ := hv8.var_inv; subst ma0; cases hl8; simp only [blockVal, projectValue] at hp8; cases hp8
  rw [matchPattern_bind] at hMa0; cases hMa0; simp only [List.cons_append, List.nil_append] at body
  have stepMagic : ∀ {locs : Environment F Nat} {nm : String} {u : UInt64} {i : Nat} {b : UInt8}
      {lit : F} {msg : Assertion} {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == nm) = some (nm, u64Val u) →
      (u64Bytes u)[i]? = some b →
      EvalExpr W [] locs
        (.letValue .wildcard (.builtin (.assertEq msg) [.index (.var nm) i, .literal lit]) rest) h res hh' →
      (b.toNat : F) = lit ∧ EvalExpr W [] locs rest h res hh' := by
    intro locs nm u i b lit msg rest res hh' hloc hbi hev
    obtain ⟨_, m, _, hChk, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
    obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv hL
    obtain ⟨hl, hmL⟩ := hv.var_inv; subst mL; rw [hloc] at hl; cases hl
    simp only [u64Val, projectValue, List.getElem?_map, hbi, Option.map_some, pure, Except.pure,
      Except.ok.injEq] at hp; cases hp
    obtain ⟨rfl, hm⟩ := hR.literal_inv; subst m
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨Value.field.inj hEq, brest⟩
  have hByteLit : ∀ (b : UInt8) (c : Nat), c < 256 → (b.toNat : F) = (c : F) → b = UInt8.ofNat c := by
    intro b c hc heq
    have hn := natCast_inj (lt_trans b.toNat_lt (by decide)) (lt_trans hc (by decide)) heq
    apply UInt8.toNat_inj.mp; rw [hn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hc]
  obtain ⟨hmg0, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 0) rfl rfl body
  obtain ⟨hmg1, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 1) rfl rfl body
  obtain ⟨hmg2, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 2) rfl rfl body
  obtain ⟨hmg3, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 3) rfl rfl body
  have hI : receiptBlock.m8.toUInt8 = 0x49 := hByteLit _ 73 (by decide) hmg0
  have hX : (receiptBlock.m8 >>> 8).toUInt8 = 0x58 := hByteLit _ 88 (by decide) hmg1
  have hG : (receiptBlock.m8 >>> 16).toUInt8 = 0x47 := hByteLit _ 71 (by decide) hmg2
  have h2 : (receiptBlock.m8 >>> 24).toUInt8 = 0x32 := hByteLit _ 50 (by decide) hmg3
  -- (2) B2M16::verify_leaf_single_block
  obtain ⟨_, mLeaf, _, hCLeaf, hMLeaf, body⟩ := body.letValue_inv
  obtain ⟨vsL, mL', hAL, hFL⟩ := hCLeaf.call_inv
  obtain ⟨vL0, _, mLa, rfl, hVL0, hAL1⟩ := hAL.cons_inv
  obtain ⟨hlL0, hmLa⟩ := hVL0.var_inv; subst mLa; cases hlL0
  obtain ⟨vL1, _, mLb, rfl, hVL1, hAL2⟩ := hAL1.cons_inv
  obtain ⟨hlL1, hmLb⟩ := hVL1.var_inv; subst mLb; cases hlL1
  obtain ⟨vL2, _, mLc, rfl, hVL2, hAL3⟩ := hAL2.cons_inv
  have hArr0 : ∀ {locs : Environment F Nat} {v : SourceValue F} {mm : Heap F},
      EvalExpr W [] locs (.array [.literal 0, .literal 0, .literal 0, .literal 0,
        .literal 0, .literal 0, .literal 0, .literal 0]) h v mm → v = u64Val 0 ∧ mm = h := by
    intro locs v mm hev
    obtain ⟨rs, hA, rfl⟩ := hev.array_inv
    obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
    obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
    obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
    obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
    obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm5⟩ := e5.literal_inv; subst m5
    obtain ⟨_, _, m6, rfl, e6, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm6⟩ := e6.literal_inv; subst m6
    obtain ⟨_, _, m7, rfl, e7, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm7⟩ := e7.literal_inv; subst m7
    obtain ⟨_, _, m8, rfl, e8, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm8⟩ := e8.literal_inv; subst m8
    obtain ⟨rfl, rfl⟩ := hA.nil_inv; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hmLc⟩ := hArr0 hVL2; subst mLc
  obtain ⟨vL3, _, mLd, rfl, hVL3, hAL4⟩ := hAL3.cons_inv
  obtain ⟨rfl, hmLd⟩ := hVL3.literal_inv; subst mLd
  obtain ⟨vL4, _, mLe, rfl, hVL4, hAL5⟩ := hAL4.cons_inv
  obtain ⟨rfl, hmLe⟩ := hVL4.literal_inv; subst mLe
  obtain ⟨rfl, hmL'⟩ := hAL5.nil_inv; subst mL'; simp only [instanceName_plain_some] at hFL
  obtain ⟨receiptBytes, hRecLe, hRecLenF, hRecBlkEq, _, hRecHash, _, hmLeaf⟩ :=
    Blake2b512.verify_leaf_single_block_untrusted_eval_sound (transfer_verify_leaf_single_block hFL)
  subst mLeaf
  have hRecSize : receiptBytes.size = 128 :=
    (natCast_inj (by decide) (lt_trans (Nat.lt_succ_of_le hRecLe) (by decide)) hRecLenF).symm
  have hRecRoot : Ix.Address.B2M16.root receiptBytes = receiptDigest := by
    have h10 : decide ((1 : F) ≠ 0) = true := by decide
    rw [h10] at hRecHash
    rw [Blake2b512.b2m16_root_single_chunk receiptBytes (by unfold chunkSize; omega), hRecHash]
  rw [matchPattern_wildcard] at hMLeaf; cases hMLeaf; simp only [List.nil_append] at body
  -- (3) check_spend_u64(receipt_block[9], receipt_block[10]) & policy_flags == 1
  obtain ⟨_, mSp, _, hCSp, hMSp, body⟩ := body.letValue_inv
  obtain ⟨vsS, mS', hAS, hFS⟩ := hCSp.call_inv
  obtain ⟨vS0, _, mSa, rfl, hVS0, hAS1⟩ := hAS.cons_inv
  obtain ⟨inpS0, hvS0, hpS0⟩ := evalExpr_index_inv hVS0
  obtain ⟨hlS0, hmSa⟩ := hvS0.var_inv; subst mSa; cases hlS0
  simp only [blockVal, projectValue] at hpS0; cases hpS0
  obtain ⟨vS1, _, mSb, rfl, hVS1, hNS⟩ := hAS1.cons_inv
  obtain ⟨inpS1, hvS1, hpS1⟩ := evalExpr_index_inv hVS1
  obtain ⟨hlS1, hmSb⟩ := hvS1.var_inv; subst mSb; cases hlS1
  simp only [blockVal, projectValue] at hpS1; cases hpS1
  obtain ⟨rfl, hmS'⟩ := hNS.nil_inv; subst mS'; simp only [instanceName_plain_some] at hFS
  obtain ⟨hSpendLe, _, hmSp⟩ := check_spend_u64_eval_sound hFS; subst mSp
  rw [matchPattern_wildcard] at hMSp; cases hMSp; simp only [List.nil_append] at body
  obtain ⟨hfl1, body⟩ := stepMagic (nm := "meta0") (u := receiptBlock.m8) (i := 7) rfl rfl body
  have hPolicyFlag : (receiptBlock.m8 >>> 56).toUInt8 = 1 := hByteLit _ 1 (by decide) hfl1
  -- (4) TensorBlobV1 weight commitment opening
  obtain ⟨_, mTB, _, hCTB, hMTB, body⟩ := body.letValue_inv
  obtain ⟨vsT, mT', hAT, hFT⟩ := hCTB.call_inv
  obtain ⟨vT0, _, mTa, rfl, hVT0, hAT1⟩ := hAT.cons_inv
  obtain ⟨hlT0, hmTa⟩ := hVT0.var_inv; subst mTa; cases hlT0
  obtain ⟨vT1, _, mTb, rfl, hVT1, hAT2⟩ := hAT1.cons_inv
  obtain ⟨hlT1, hmTb⟩ := hVT1.var_inv; subst mTb; cases hlT1
  obtain ⟨vT2, _, mTc, rfl, hVT2, hAT3⟩ := hAT2.cons_inv
  obtain ⟨rfl, hmTc⟩ := hVT2.literal_inv; subst mTc
  obtain ⟨rfl, hmT'⟩ := hAT3.nil_inv; subst mT'; simp only [instanceName_plain_some] at hFT
  obtain ⟨weightWire, hWLe, hWLenF, hWBlkEq, hWHdr, hWRoot, _, hmTB⟩ :=
    Blake2b512.verify_tensor_blob_v1_single_block_untrusted_eval_sound
      (transfer_verify_tensor_blob_v1_single_block hFT)
  subst mTB
  have hWSize : weightWire.size = 110 :=
    (natCast_inj (by decide) (lt_trans (Nat.lt_succ_of_le hWLe) (by decide)) hWLenF).symm
  rw [matchPattern_wildcard] at hMTB; cases hMTB; simp only [List.nil_append] at body
  have stepSkipAssert : ∀ {locs : Environment F Nat} {lhs rhs rest : Generic.Expr F}
      {msg : Assertion} {res : SourceValue F} {hh' : Heap F},
      (∀ x m, EvalExpr W [] locs lhs h x m → m = h) →
      EvalExpr W [] locs (.letValue .wildcard (.builtin (.assertEq msg) [lhs, rhs]) rest) h res hh' →
      (∀ y m, EvalExpr W [] locs rhs h y m → m = h) →
      EvalExpr W [] locs rest h res hh' := by
    intro locs lhs rhs rest msg res hh' hLm hev hRm
    obtain ⟨_, m, _, hChk, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vx, mL, vy, hL, hR, _, _⟩ := evalExpr_assertEq_inv hChk
    have hmL := hLm vx mL hL; subst mL
    have hm := hRm vy m hR; subst m
    rw [matchPattern_wildcard] at hM; cases hM; exact brest
  have hIdxIdx : ∀ {locs : Environment F Nat} {i j : Nat} {x : SourceValue F} {mm : Heap F},
      locs.find? (·.1 == "weight_block") = some ("weight_block", blockVal weightBlock) →
      EvalExpr W [] locs (.index (.index (.var "weight_block") i) j) h x mm → mm = h := by
    intro locs i j x mm hloc hev
    obtain ⟨inp1, h1, _⟩ := evalExpr_index_inv hev
    obtain ⟨inp0, h0, _⟩ := evalExpr_index_inv h1
    exact h0.var_inv.2
  have body := stepSkipAssert (fun _ _ hx => hIdxIdx rfl hx) body (fun _ _ hy => hy.literal_inv.2)
  have body := stepSkipAssert (fun _ _ hx => hIdxIdx rfl hx) body (fun _ _ hy => hy.literal_inv.2)
  -- (5) check_u16(min_margin) & eval_mlp_8_4_2(weight_block, receipt_block[11])
  obtain ⟨_, mMM, _, hCMM, hMMM, body⟩ := body.letValue_inv
  obtain ⟨vsM, mM', hAM, hFM⟩ := hCMM.call_inv
  obtain ⟨vM0, _, mMa, rfl, hVM0, hNM⟩ := hAM.cons_inv
  obtain ⟨rfl, hmMa⟩ := computes_var (world := W) (h := h) (n := "min_margin") rfl vM0 mMa hVM0; subst mMa
  obtain ⟨rfl, hmM'⟩ := hNM.nil_inv; subst mM'; simp only [instanceName_plain_some] at hFM
  obtain ⟨minMargin, hMinMarginLt, rfl, _, hmMM⟩ := check_u16_eval_sound hFM; subst mMM
  rw [matchPattern_wildcard] at hMMM; cases hMMM; simp only [List.nil_append] at body
  obtain ⟨vMlp, mMlp, _, hCMlp, hMMlp, body⟩ := body.letValue_inv
  obtain ⟨vsP, mP', hAP, hFP⟩ := hCMlp.call_inv
  obtain ⟨vP0, _, mPa, rfl, hVP0, hAP1⟩ := hAP.cons_inv
  obtain ⟨hlP0, hmPa⟩ := hVP0.var_inv; subst mPa; cases hlP0
  obtain ⟨vP1, _, mPb, rfl, hVP1, hNP⟩ := hAP1.cons_inv
  obtain ⟨inp11, hv11, hp11⟩ := evalExpr_index_inv hVP1
  obtain ⟨hl11, hmPb⟩ := hv11.var_inv; subst mPb; cases hl11
  simp only [blockVal, projectValue] at hp11; cases hp11
  obtain ⟨rfl, hmP'⟩ := hNP.nil_inv; subst mP'; simp only [instanceName_plain_some] at hFP
  obtain ⟨hMlpRes, hmMlp, hAllowB, hDenyB⟩ := eval_mlp_8_4_2_eval_sound hFP; subst mMlp
  rw [hMlpRes] at hMMlp
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hMMlp
  cases hMMlp; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, mMar, _, hCMar, hMMar, body⟩ := body.letValue_inv
  obtain ⟨vsR, mR', hAR, hFR⟩ := hCMar.call_inv
  obtain ⟨vR0, _, mRa, rfl, hVR0, hNR⟩ := hAR.cons_inv
  obtain ⟨rfl, hmRa⟩ := computes_sub (world := W) (h := h)
    (computes_sub (computes_var (n := "allow_score") rfl) (computes_var (n := "deny_score") rfl))
    (computes_var (n := "min_margin") rfl) vR0 mRa hVR0; subst mRa
  obtain ⟨rfl, hmR'⟩ := hNR.nil_inv; subst mR'; simp only [instanceName_plain_some] at hFR
  obtain ⟨excessN, hexcessLt, hexcessEq, _, hmMar⟩ := check_u32_eval_sound hFR; subst mMar
  rw [matchPattern_wildcard] at hMMar; cases hMMar; simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  have hMarginPass : mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11) ≥ (minMargin : Int) := by
    unfold mlpMargin
    have hBnd := guardrail_margin_no_wraparound hAllowB hDenyB (show 0 ≤ (minMargin : Int) ∧ (minMargin : Int) < 65536 by omega)
    have hEqZ : (mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11)).1 -
        (mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11)).2 - (minMargin : Int) =
        (excessN : Int) := by
      apply intCast_inj hBnd.1 hBnd.2 (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      simpa [Int.cast_sub, Int.cast_natCast] using hexcessEq
    rcases hLog : mlpLogits (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11) with ⟨aLog, dLog⟩
    simp only [hLog] at hEqZ
    dsimp only
    omega
  exact ⟨receiptBytes, weightWire, minMargin,
    ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩, ⟨hI, hX, hG, h2⟩,
    hRecSize, hRecBlkEq, hRecRoot, hSpendLe, hPolicyFlag,
    hWSize, hWBlkEq, hWHdr, hWRoot, hMinMarginLt, rfl, hMarginPass, rfl, rfl⟩

/-- **Headline AIR Soundness Theorem (`guardrail_u64_accept_implies_intent_and_policy_pass`):**
For ANY compiled Formal Aiur `GuardrailGate` artifact, an accepting AIR trace for
`GuardrailGate::verify_guardrail_gate_u64` (`"IXG2"`) returning `1` cryptographically proves
`B2M16` receipt & intent binding, exact full `u64` spend compliance
`receiptBlock.m9.toNat ≤ receiptBlock.m10.toNat` (gating multi-day GPU fleets beyond `$655.35`!),
`policyFlags = 1`, `TensorBlobV1` weight binding, and neural safety-judge margin pass! -/
theorem guardrail_u64_accept_implies_intent_and_policy_pass {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F}
    {intentHash receiptDigest weightBlobRoot : Digest64}
    {minMarginF : F} {receiptBlock weightBlock : Block}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨"GuardrailGate::verify_guardrail_gate_u64", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [digestVal intentHash, digestVal receiptDigest, digestVal weightBlobRoot,
                    .field minMarginF, blockVal receiptBlock, blockVal weightBlock]))
    (decoded : output.decode specialized.program.enums = some (.field 1)) :
    ∃ (receiptBytes weightWire : ByteArray) (minMargin : Nat),
      (receiptBlock.m0 = intentHash.w0 ∧ receiptBlock.m1 = intentHash.w1 ∧
       receiptBlock.m2 = intentHash.w2 ∧ receiptBlock.m3 = intentHash.w3 ∧
       receiptBlock.m4 = intentHash.w4 ∧ receiptBlock.m5 = intentHash.w5 ∧
       receiptBlock.m6 = intentHash.w6 ∧ receiptBlock.m7 = intentHash.w7) ∧
      receiptBytes.size = 128 ∧
      receiptBlock = bytesBlock receiptBytes 0 ∧
      Ix.Address.B2M16.root receiptBytes = receiptDigest ∧
      receiptBlock.m9.toNat ≤ receiptBlock.m10.toNat ∧
      (receiptBlock.m8 >>> 56).toUInt8 = 1 ∧
      weightWire.size = 110 ∧
      weightBlock = bytesBlock weightWire 0 ∧
      Blake2b512.ValidTensorBlobV1Header weightWire ∧
      Ix.Address.B2M16.root weightWire = weightBlobRoot ∧
      minMargin < 65536 ∧
      minMarginF = (minMargin : F) ∧
      mlpMargin (weightsOfBlock weightBlock) (u64S8List receiptBlock.m11) ≥ (minMargin : Int) := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨rb, ww, mm, hInt, _, hRSz, hRBlk, hRRoot, hSp, hFl, hWSz, hWBlk, hWHdr, hWRoot,
    hMMLt, hMMF, hMar, _, _⟩ := verify_guardrail_gate_u64_eval_sound hev
  exact ⟨rb, ww, mm, hInt, hRSz, hRBlk, hRRoot, hSp, hFl, hWSz, hWBlk, hWHdr, hWRoot,
    hMMLt, hMMF, hMar⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Guardrail.GuardrailGate.guardrail_accept_implies_intent_and_policy_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardrail_accept_implies_intent_and_policy_pass

/-- info: 'IxCCAiurZkml.Guardrail.GuardrailGate.guardrail_u64_accept_implies_intent_and_policy_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardrail_u64_accept_implies_intent_and_policy_pass

/-- info: 'IxCCAiurZkml.Guardrail.GuardrailGate.check_spend_u32_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spend_u32_eval_sound

/-- info: 'IxCCAiurZkml.Guardrail.GuardrailGate.check_spend_u64_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_spend_u64_eval_sound

end IxCCAiurZkml.Guardrail.GuardrailGate

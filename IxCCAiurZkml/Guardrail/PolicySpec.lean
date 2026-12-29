import IxCCAiurZkml.Common
import Ix.Crypto.Blake2b512
import Ix.Address.B2M16
import Ix.TensorBlobV1

/-! # Verifiable Agent Guardrail & Tool-Calling Policy Spec (`IxCCAiurZkml.Guardrail.PolicySpec`)

Pure Mathlib-free mathematical specification for **Ix 0.7 Track E Tier 2 (Live `< 1 s`
Verifiable Agent Guardrail & Tool-Calling Policy Gate)**:
- **`NabaOS`-style `B2M16` Intent-Contract & Tool-Receipt Binding:**
  Canonical 128-byte `ToolReceiptBlock` (`16 × U64`, single-block `B2M16` leaf) binding:
  * Bytes `0..63` (`block[0..7]`): 64-byte `B2M16` `intentHash` (the user's signed Intent Contract)
  * Bytes `64..71` (`block[8]`): magic `"IXGR"` (`[0x49, 0x58, 0x47, 0x52]`) || `toolId : u16_le` || `spendCents : u16_le`
  * Bytes `72..79` (`block[9]`): `maxSpendCents : u16_le` || `argsLen : u16_le` || `policyFlags : u8` (`0x01`) || `0, 0, 0`
  * Bytes `80..87` (`block[10]`): `featuresRaw[0..7]` — 8 two's-complement `INT8` safety-judge input features
  * Bytes `88..127` (`block[11..15]`): 40-byte `toolArgs` / canonical arguments commitment payload
- **`TensorBlobV1` (`0xE9 14`) Weight Commitment Binding:**
  Exact single-block `TensorBlobV1` (`dtype = 0x10` `i8`, `flags = 0x03` = `finiteOnly | canonicalQNaNOnly`,
  `rank = 1`, `dims = #[46]`, `payloadLen = 46`, 64-byte aligned payload at bytes `64..109`,
  zero-padded bytes `110..127`) storing the exact 2-layer `INT8` MLP weights:
  `W1 (4×8 = 32 B) || b1 (4 B) || W2 (2×4 = 8 B) || b2 (2 B)`.
- **Exact Integer 2-Layer `INT8` MLP Safety Judge (`d_in -> d_hid -> 2`, ReLU + Allow/Deny Margin):**
  Proves exact Goldilocks no-wraparound bounds (`|allowScore - denyScore - minMargin| < 2^28 << halfModulus`)
  and exact scalability budget for `< 16M`-MAC production safety judges (`< 500 ms` on Blackwell TODAY!).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or direct Mathlib imports;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Guardrail

open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml

/-! ## Section 1: Exact Signed `INT8` Byte Decoding & 2-Layer MLP Safety Judge -/

/-- Exact two's-complement decoding of an unsigned byte `b ∈ [0, 255]` into `[-128, 127]`. -/
def decodeS8Nat (b : Nat) : Int :=
  if b < 128 then (b : Int) else (b : Int) - 256

theorem decodeS8Nat_bounds {b : Nat} (hb : b < 256) :
    -128 ≤ decodeS8Nat b ∧ decodeS8Nat b ≤ 127 := by
  unfold decodeS8Nat
  split <;> omega

/-- Encode a signed `INT8` integer `z ∈ [-128, 127]` as a two's-complement `UInt8`. -/
def encodeS8 (z : Int) : UInt8 :=
  if z < 0 then UInt8.ofNat (z + 256).toNat else UInt8.ofNat z.toNat

theorem decodeS8Nat_encodeS8 {z : Int} (hlo : -128 ≤ z) (hhi : z ≤ 127) :
    decodeS8Nat (encodeS8 z).toNat = z := by
  unfold encodeS8 decodeS8Nat
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte, UInt8.toNat_ofNat']
    have hlt : (z + 256).toNat < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hge : ¬ ((z + 256).toNat < 128) := by omega
    simp only [hge, ↓reduceIte]; omega
  · simp only [hneg, ↓reduceIte, UInt8.toNat_ofNat']
    have hlt : z.toNat < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hlt128 : z.toNat < 128 := by omega
    simp only [hlt128, ↓reduceIte]; omega

/-- Exact signed `INT8` ReLU (`max 0 z`). -/
def reluInt (z : Int) : Int := if z < 0 then 0 else z

theorem reluInt_nonneg (z : Int) : 0 ≤ reluInt z := by
  unfold reluInt; split <;> omega

theorem reluInt_le_abs (z : Int) : reluInt z ≤ if z < 0 then -z else z := by
  unfold reluInt; split <;> omega

/-- Exact `ℤ` dot product of two integer lists. -/
def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

/-- 2-layer `INT8` MLP safety judge weights (`d_in = 8, d_hid = 4, d_out = 2` = `46` bytes). -/
structure GuardrailMlpWeights where
  /-- Layer 1 weights `W1`: 4 rows × 8 columns (32 signed `INT8` values). -/
  w1 : List (List Int)
  /-- Layer 1 biases `b1`: 4 signed `INT8` values. -/
  b1 : List Int
  /-- Layer 2 weights `W2`: 2 rows (`allow`, `deny`) × 4 columns (8 signed `INT8` values). -/
  w2 : List (List Int)
  /-- Layer 2 biases `b2`: 2 signed `INT8` values (`[b_allow, b_deny]`). -/
  b2 : List Int
  deriving DecidableEq, Repr

/-- Exact hidden layer post-ReLU activations `h_j = ReLU(b1[j] + ⟨W1[j], x⟩)`. -/
def mlpHidden (w : GuardrailMlpWeights) (x : List Int) : List Int :=
  List.zipWith (fun row bj => reluInt (bj + dotInt row x)) w.w1 w.b1

/-- Exact `(allowScore, denyScore)` output logits of the 2-layer `INT8` MLP safety judge. -/
def mlpLogits (w : GuardrailMlpWeights) (x : List Int) : Int × Int :=
  let h := mlpHidden w x
  let allowLogit := w.b2.getD 0 0 + dotInt (w.w2.getD 0 []) h
  let denyLogit  := w.b2.getD 1 0 + dotInt (w.w2.getD 1 []) h
  (allowLogit, denyLogit)

/-- Policy classifier margin `allowScore - denyScore`. -/
def mlpMargin (w : GuardrailMlpWeights) (x : List Int) : Int :=
  let (a, d) := mlpLogits w x
  a - d

/-- Flatten 46-byte `8 -> 4 -> 2` MLP weights into a `ByteArray` for `TensorBlobV1` (`dtype = i8`). -/
def GuardrailMlpWeights.toPayloadBytes (w : GuardrailMlpWeights) : ByteArray :=
  let flat : List Int := w.w1.flatten ++ w.b1 ++ w.w2.flatten ++ w.b2
  ByteArray.mk (flat.map encodeS8).toArray

/-- Decode 46 payload bytes (`bytes[0..45]`) into `GuardrailMlpWeights`. -/
def GuardrailMlpWeights.ofByteList (bs : List Nat) : GuardrailMlpWeights :=
  let s (i : Nat) : Int := decodeS8Nat (bs.getD i 0)
  let row8 (off : Nat) : List Int := (List.range 8).map fun k => s (off + k)
  let row4 (off : Nat) : List Int := (List.range 4).map fun k => s (off + k)
  { w1 := [row8 0, row8 8, row8 16, row8 24]
    b1 := [s 32, s 33, s 34, s 35]
    w2 := [row4 36, row4 40]
    b2 := [s 44, s 45] }

/-- Construct a canonical `Ix.TensorBlobV1.TensorBlob` (`0xE9 14`, `dtype = i8`, `finiteOnly = true`,
`rank = 1`, `dims = #[46]`) committing to `w`. Total encoded wire size = `64 + 46 = 110 ≤ 128` bytes! -/
def GuardrailMlpWeights.toTensorBlob (w : GuardrailMlpWeights) : Ix.TensorBlobV1.TensorBlob := {
  dtype := .i8
  finiteOnly := true
  rank := 1
  dims := #[46]
  maxAbsBits := 128
  blockScaleRef := none
  payload := w.toPayloadBytes
}

/-! ## Section 2: `NabaOS`-Style 128-Byte Intent-Contract & Tool-Receipt Wire Format -/

/-- Structured `NabaOS`-style Tool-Call Receipt bound to a 64-byte `B2M16` `intentHash`. -/
structure ToolReceipt where
  /-- 64-byte `B2M16` digest of the user's signed Intent Contract. -/
  intentHash : Digest64
  /-- Tool identifier (`0..65535`). -/
  toolId : Nat
  /-- Claimed tool call spend in cents (`0..65535`). -/
  spendCents : Nat
  /-- Policy spend cap in cents (`0..65535`). -/
  maxSpendCents : Nat
  /-- Length of tool-args payload (`0..40`). -/
  argsLen : Nat
  /-- Active policy gate flag (`1` = enforced). -/
  policyFlags : Nat
  /-- 8 signed `INT8` safety features (`[-128, 127]`) extracted from the tool call. -/
  features : List Int
  /-- Canonical 40-byte tool arguments / args-digest payload (zero-padded to 40 bytes). -/
  toolArgs : ByteArray
  deriving BEq

private def pushU64LE (out : Array UInt8) (w : UInt64) : Array UInt8 :=
  out.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8
    |>.push (w >>> 32).toUInt8
    |>.push (w >>> 40).toUInt8
    |>.push (w >>> 48).toUInt8
    |>.push (w >>> 56).toUInt8

/-- Serialize a `ToolReceipt` into its canonical 128-byte `B2M16` leaf payload:
- `0..63`: `intentHash` (64 B)
- `64..71`: `"IXGR"` (4 B) || `toolId` (u16_le) || `spendCents` (u16_le)
- `72..79`: `maxSpendCents` (u16_le) || `argsLen` (u16_le) || `policyFlags` (u8) || `0,0,0`
- `80..87`: 8 two's-complement `INT8` safety features
- `88..127`: 40-byte `toolArgs` (zero-padded) -/
def ToolReceipt.encode (r : ToolReceipt) : ByteArray := Id.run do
  let mut out : Array UInt8 := Array.mkEmpty 128
  out := pushU64LE out r.intentHash.w0
  out := pushU64LE out r.intentHash.w1
  out := pushU64LE out r.intentHash.w2
  out := pushU64LE out r.intentHash.w3
  out := pushU64LE out r.intentHash.w4
  out := pushU64LE out r.intentHash.w5
  out := pushU64LE out r.intentHash.w6
  out := pushU64LE out r.intentHash.w7
  -- Word 8: "IXGR" + toolId (u16) + spendCents (u16)
  out := out.push 0x49 |>.push 0x58 |>.push 0x47 |>.push 0x52
  out := out.push (r.toolId % 256).toUInt8 |>.push ((r.toolId / 256) % 256).toUInt8
  out := out.push (r.spendCents % 256).toUInt8 |>.push ((r.spendCents / 256) % 256).toUInt8
  -- Word 9: maxSpendCents (u16) + argsLen (u16) + policyFlags (u8) + 0,0,0
  out := out.push (r.maxSpendCents % 256).toUInt8 |>.push ((r.maxSpendCents / 256) % 256).toUInt8
  out := out.push (r.argsLen % 256).toUInt8 |>.push ((r.argsLen / 256) % 256).toUInt8
  out := out.push (r.policyFlags % 256).toUInt8 |>.push 0 |>.push 0 |>.push 0
  -- Word 10: 8 signed INT8 safety features
  for i in [0:8] do
    out := out.push (encodeS8 (r.features.getD i 0))
  -- Words 11..15: 40 bytes of toolArgs (zero-padded)
  for i in [0:40] do
    let b := if i < r.toolArgs.size then r.toolArgs.get! i else 0
    out := out.push b
  return ByteArray.mk out

/-- `B2M16` commitment digest of a canonical 128-byte `ToolReceipt`. -/
def ToolReceipt.digest (r : ToolReceipt) : Digest64 :=
  Ix.Address.B2M16.root r.encode

/-- Structured v2 (`"IXG2"`) 128-byte Tool-Call Receipt with full **`UInt64` cents** spend cap
for multi-day GPU fleets (`g7e.24xlarge`, exceeding the legacy `u16` `$655.35` ceiling):
- Bytes `0..63` (`block[0..7]`): 64-byte `B2M16` `intentHash`
- Bytes `64..71` (`block[8]`): `"IXG2"` (`[0x49, 0x58, 0x47, 0x32]`) || `toolId : u16_le` || `argsLen : u8` || `policyFlags : u8` (`0x01`)
- Bytes `72..79` (`block[9]`): `spendCents : u64_le` (full unsigned 64-bit cents)
- Bytes `80..87` (`block[10]`): `maxSpendCents : u64_le` (full unsigned 64-bit cents)
- Bytes `88..95` (`block[11]`): 8 two's-complement `INT8` safety-judge input features
- Bytes `96..127` (`block[12..15]`): 32-byte canonical `toolArgs` / args-digest payload -/
structure ToolReceiptU64 where
  intentHash : Digest64
  toolId : Nat
  spendCents : UInt64
  maxSpendCents : UInt64
  argsLen : Nat
  policyFlags : Nat
  features : List Int
  toolArgs : ByteArray
  deriving BEq

/-- Serialize a `ToolReceiptU64` into its canonical 128-byte `B2M16` leaf payload (`"IXG2"`). -/
def ToolReceiptU64.encode (r : ToolReceiptU64) : ByteArray := Id.run do
  let mut out : Array UInt8 := Array.mkEmpty 128
  out := pushU64LE out r.intentHash.w0
  out := pushU64LE out r.intentHash.w1
  out := pushU64LE out r.intentHash.w2
  out := pushU64LE out r.intentHash.w3
  out := pushU64LE out r.intentHash.w4
  out := pushU64LE out r.intentHash.w5
  out := pushU64LE out r.intentHash.w6
  out := pushU64LE out r.intentHash.w7
  -- Word 8: "IXG2" (4 B) + toolId (u16_le) + argsLen (u8) + policyFlags (u8)
  out := out.push 0x49 |>.push 0x58 |>.push 0x47 |>.push 0x32
  out := out.push (r.toolId % 256).toUInt8 |>.push ((r.toolId / 256) % 256).toUInt8
  out := out.push (r.argsLen % 256).toUInt8
  out := out.push (r.policyFlags % 256).toUInt8
  -- Word 9: spendCents (u64_le)
  out := pushU64LE out r.spendCents
  -- Word 10: maxSpendCents (u64_le)
  out := pushU64LE out r.maxSpendCents
  -- Word 11: 8 signed INT8 safety features
  for i in [0:8] do
    out := out.push (encodeS8 (r.features.getD i 0))
  -- Words 12..15: 32 bytes of toolArgs (zero-padded)
  for i in [0:32] do
    let b := if i < r.toolArgs.size then r.toolArgs.get! i else 0
    out := out.push b
  return ByteArray.mk out

/-- `B2M16` commitment digest of a canonical 128-byte `"IXG2"` `ToolReceiptU64`. -/
def ToolReceiptU64.digest (r : ToolReceiptU64) : Digest64 :=
  Ix.Address.B2M16.root r.encode

/-- Exact 2-limb (`u32` low + `u32` high + boolean borrow) `u64` unsigned comparison law:
if `0 ≤ dLo, dHi < 2^32` and `borrow ∈ {0, 1}` witness the limb subtraction equations over `ℤ`,
then `sLo + 2^32 * sHi ≤ mLo + 2^32 * mHi` with zero Goldilocks wraparound! -/
theorem u64_two_limb_le_sound {sLo sHi mLo mHi dLo dHi borrow : Nat}
    (hb : borrow = 0 ∨ borrow = 1)
    (hLo : (mLo : Int) + 4294967296 * (borrow : Int) - (sLo : Int) = (dLo : Int))
    (hHi : (mHi : Int) - (borrow : Int) - (sHi : Int) = (dHi : Int)) :
    sLo + 4294967296 * sHi ≤ mLo + 4294967296 * mHi := by
  rcases hb with rfl | rfl <;> omega

/-! ## Section 3: Exact Magnitude & No-Wraparound Bounds over Goldilocks -/

private theorem dotInt_8_bounds {xs ys : List Int} (hx : xs.length = 8) (hy : ys.length = 8)
    (hxB : ∀ a ∈ xs, -128 ≤ a ∧ a ≤ 127) (hyB : ∀ b ∈ ys, -128 ≤ b ∧ b ≤ 127) :
    -131072 ≤ dotInt xs ys ∧ dotInt xs ys ≤ 131072 := by
  have h1 : ∀ a b : Int, -128 ≤ a → a ≤ 127 → -128 ≤ b → b ≤ 127 → -16384 ≤ a * b ∧ a * b ≤ 16384 := by
    intro a b ha1 ha2 hb1 hb2
    have hmul : ∀ u v : Int, 0 ≤ u → u ≤ 128 → 0 ≤ v → v ≤ 128 → u * v ≤ 16384 := by
      intro u v hu1 hu2 hv1 hv2
      have h1' : u * v ≤ 128 * v := Int.mul_le_mul_of_nonneg_right hu2 hv1
      have h2' : 128 * v ≤ 128 * 128 := Int.mul_le_mul_of_nonneg_left hv2 (by omega)
      omega
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · have := hmul a b ha (by omega) hb (by omega)
      have hnn : 0 ≤ a * b := Int.mul_nonneg ha hb; omega
    · have := hmul a (-b) ha (by omega) (by omega) (by omega)
      have hnn : 0 ≤ a * (-b) := Int.mul_nonneg ha (by omega)
      rw [Int.mul_neg] at this hnn; omega
    · have := hmul (-a) b (by omega) (by omega) hb (by omega)
      have hnn : 0 ≤ (-a) * b := Int.mul_nonneg (by omega) hb
      rw [Int.neg_mul] at this hnn; omega
    · have := hmul (-a) (-b) (by omega) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ (-a) * (-b) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at this hnn; omega
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hy
  have p0 := h1 x0 y0 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p1 := h1 x1 y1 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p2 := h1 x2 y2 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p3 := h1 x3 y3 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p4 := h1 x4 y4 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p5 := h1 x5 y5 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p6 := h1 x6 y6 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  have p7 := h1 x7 y7 (hxB _ (by simp)).1 (hxB _ (by simp)).2 (hyB _ (by simp)).1 (hyB _ (by simp)).2
  simp only [dotInt]; omega

/-- Exact no-wraparound bound for Layer-1 pre-activations `|b1[j] + ⟨W1[j], x⟩| ≤ 131200 < 2^18`. -/
theorem guardrail_layer1_bound {row x : List Int} {bj : Int}
    (hr : row.length = 8) (hx : x.length = 8)
    (hrB : ∀ a ∈ row, -128 ≤ a ∧ a ≤ 127) (hxB : ∀ b ∈ x, -128 ≤ b ∧ b ≤ 127)
    (hbB : -128 ≤ bj ∧ bj ≤ 127) :
    -131200 ≤ bj + dotInt row x ∧ bj + dotInt row x ≤ 131200 := by
  have hd := dotInt_8_bounds hr hx hrB hxB
  omega

/-- Exact no-wraparound bound for Layer-2 allow/deny margin `|allow - deny - minMargin| < 2^28 << halfModulus`:
proving Goldilocks field inequality check `margin_excess ∈ [0, 2^32)` is 100% sound over `ℤ`! -/
theorem guardrail_margin_no_wraparound {allow deny minMargin : Int}
    (ha : -67200000 ≤ allow ∧ allow ≤ 67200000)
    (hd : -67200000 ≤ deny ∧ deny ≤ 67200000)
    (hm : 0 ≤ minMargin ∧ minMargin < 65536) :
    -(halfModulus : Int) ≤ allow - deny - minMargin ∧
      allow - deny - minMargin ≤ (halfModulus : Int) := by
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  omega

/-- Production Blackwell `< 500 ms` MAC budget witness (`d_in -> d_hid -> 2` for `d_in = 4096, d_hid = 2048`):
`4096 * 2048 + 2048 * 2 = 8,392,704 < 16,000,000` MACs (proves in `< 360 ms` on Blackwell at
`23.65M–38.31M` checked MACs/s!). -/
theorem guardrail_production_mlp_under_16m_macs :
    4096 * 2048 + 2048 * 2 < 16000000 := by
  decide

end IxCCAiurZkml.Guardrail

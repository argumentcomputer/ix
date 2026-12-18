import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterTiling2CompiledPinned

/-! # Claim-Binding Key-Pinning Endpoint 1 Verifiers for 4-Hop `lean-tiling2-v1` Frames (`Ix.Cert.MultiStark.OuterClaimTiling2Pinned`)

Claim-binding counterparts of `verifyEp1Tiling2CompactPinned` and `verifyEp1Tiling2BalancedPinned`
(`Ix.Cert.MultiStark.OuterTiling2CompiledPinned`) for the shipped transparent 4-hop
`lean-tiling2-v1` Endpoint 1 profiles at `logBlowup = 5` (blowup `32`):
- `"compact-lb5"` (`ULTRA_COMPACT_400KB_ZK_LB5`: `lb=5` / blowup `32`, `q=44`, `qpow=30`, `mla=3`, `lfp=8`);
- `"balanced-lb5"` (`COMPACT_400KB_BALANCED_LB5`: `lb=5` / blowup `32`, `q=45`, `qpow=28`, `mla=3`, `lfp=8`).

## Frame layout and claim computation
Both entry points reuse `OuterCompiled.decodeEp1Frame` unchanged:
`[u32 LE vkLen][vkBytes][u32 LE claimLen][claimBytes][u32 LE compactLen][compactBytes]` with exact EOF.
Unlike `verifyEp1Tiling2{Compact,Balanced}Pinned` (which accept prover-supplied outer claims in the
middle field), these verifiers take the raw `Ix.Claim.ser` bytes in `claimBytes`, never read outer
claims from the input frame, and deterministically recompute the 176-byte terminal `FixedHop::verify_root`
claim bytes inside the verified function:
1. Build the 160-byte inner `ix_aggr` statement `ep1Statement32 claimBytes` binding the pinned
   `ixvm-c` and `aggregation-c` verifying-key digests and entry indices (`Ix.Cert.MultiStark.Ep1Claim`),
   and hash it to `d0`.
2. Chain `(pinnedAggrCVkDigest, d0)` through the three compiled-in predecessor hop pins from
   `tools/ep1-tiling2/outer-meta.json` under `CompressWrap` / `FixedHop` domain separation
   `"ix/compress-wrap/v1\x00"`:
   - Hop 1 (wide, 18-word claim, channel `1`, entry `0`): `160` serialized bytes;
   - Hop 2 (`shardWidth = 12`, 2 chunked rows of 12 words, channels `2^34 + 1 = 17179869185` and
     `2^35 + 1 = 34359738369`, `root_key = 0`): `216` serialized bytes;
   - Hop 3 (`shardWidth = 12`, same 2-chunk layout): `216` serialized bytes.
3. Encode the terminal hop 4 claim under `ep1Tiling2TerminalSpec` (`shardWidth = 20`, single row
   `[1] ++ args ++ [0, 0, 0]`): `176` serialized bytes.
4. Check `blake3KeyDigest32 vkBytes` against the pinned `compact-lb5` / `balanced-lb5` terminal
   outer VK digest (`tools/ep1-tiling2/outer-stark-{compact,balanced}-lb5.vk`) and run
   `verifyCompactCompactLb532Strict` / `verifyCompactBalancedLb532Strict` (`rejectInactivePreprocessed := true`).

## Grounded-compile discipline
This module stays Mathlib-free (importing only `Ix.Cert.MultiStark.Ep1Claim` and
`Ix.Cert.MultiStark.OuterTiling2CompiledPinned`). The 20-byte domain prefix `compressWrapDomain32`
is stored as a literal `ByteArray` (avoiding `String.toUTF8` / `rt.string`), and all executable
`*32` / `*Pinned` functions use straight-line `OuterCompiled` and `Ep1Claim` byte-assembly
primitives — zero `String` literals, zero closures, zero `List.map`, zero typeclass dictionaries
in the hashing/encoding path, zero `WellFounded.fix`, zero `Id.run do`, and zero `Nat ≥ 2^63`
(`1`, `17179869185`, and `34359738369` are all strictly below `2^63`). Exact equivalence against
`OuterCompact.tiling2ExpectedArgs`, `OuterCompact.tiling2EncodeClaims`, and
`OuterCompact.serializeMultiClaimWords` is proved in `ep1Tiling2OuterClaims?_eq_some`.

124-bit soundness theorems live in `Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ## Section 1: Compiled-In 4-Hop `lean-tiling2-v1` Metadata (`tools/ep1-tiling2/outer-meta.json`) -/

/-- Pinned plain BLAKE3 verifying-key digest of `hop_pins[0]` (hop 1, wide `CompressWrap`) from
`tools/ep1-tiling2/outer-meta.json`.
Hex: `836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1`. -/
def ep1Tiling2Hop1VkDigest : Digest :=
  ⟨0xcf276783, 0x49d5aee1, 0x937e92aa, 0x5630c54c,
   0x447a1ed4, 0x92be378a, 0xa53388ca, 0xf1d8effa⟩

/-- Pinned plain BLAKE3 verifying-key digest of `hop_pins[1]` (hop 2, `shard_width = 12` `FixedHop`)
from `tools/ep1-tiling2/outer-meta.json`.
Hex: `dc10d7b3bbd221a03d23dc63a9c31baf2d8174e038f6ce6facd6a7bc4a0da9e9`. -/
def ep1Tiling2Hop2VkDigest : Digest :=
  ⟨0xb3d710dc, 0xa021d2bb, 0x63dc233d, 0xaf1bc3a9,
   0xe074812d, 0x6fcef638, 0xbca7d6ac, 0xe9a90d4a⟩

/-- Pinned plain BLAKE3 verifying-key digest of `hop_pins[2]` (hop 3, `shard_width = 12` `FixedHop`)
from `tools/ep1-tiling2/outer-meta.json`.
Hex: `7e092b272b9838cdccd149047859534b0b76714d570d735ee8b4b0f7e57787fe`. -/
def ep1Tiling2Hop3VkDigest : Digest :=
  ⟨0x272b097e, 0xcd38982b, 0x0449d1cc, 0x4b535978,
   0x4d71760b, 0x5e730d57, 0xf7b0b4e8, 0xfe8777e5⟩

/-- Entry call channel for chunk 0 of intermediate `shard_width = 12` hops (`2^34 + 1 < 2^63`). -/
def ep1Tiling2Chunk0Channel : Nat := 17179869185

/-- Entry call channel for chunk 1 of intermediate `shard_width = 12` hops (`2^35 + 1 < 2^63`). -/
def ep1Tiling2Chunk1Channel : Nat := 34359738369

/-- Shared narrow claim template for intermediate hops 2 and 3 (`hop_pins[1]` and `hop_pins[2]`,
`shard_width = 12`) from `tools/ep1-tiling2/outer-meta.json`. -/
def ep1Tiling2IntermediateSpec : Tiling2ClaimSpec where
  shardWidth := 12
  requestTemplate := #[
    #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[ep1Tiling2Chunk1Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Pinned predecessor hop list (`hop_pins[0..2]`) from `tools/ep1-tiling2/outer-meta.json`. -/
def ep1Tiling2HopPins : List OuterHopPin := [
  { vkDigest := digestBytes ep1Tiling2Hop1VkDigest
    entryCallChannel := 1
    entryFnIndex := 0
    tiling2Spec? := none },
  { vkDigest := digestBytes ep1Tiling2Hop2VkDigest
    entryCallChannel := ep1Tiling2Chunk0Channel
    entryFnIndex := 0
    tiling2Spec? := some ep1Tiling2IntermediateSpec },
  { vkDigest := digestBytes ep1Tiling2Hop3VkDigest
    entryCallChannel := ep1Tiling2Chunk0Channel
    entryFnIndex := 0
    tiling2Spec? := some ep1Tiling2IntermediateSpec }]

/-- Pinned terminal hop 4 claim template (`shard_width = 20`, single row `[1, 0×19]`) from
`tools/ep1-tiling2/outer-meta.json` (`entrypoint = "FixedHop::verify_root"`). -/
def ep1Tiling2TerminalSpec : Tiling2ClaimSpec where
  shardWidth := 20
  requestTemplate := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-! ## Section 2: Reference Specification Functions -/

/-- Reference specification of the 4-hop `lean-tiling2-v1` terminal outer claim bytes (`176` bytes),
chaining `(digestBytes pinnedAggrCVkDigest, CertiFri.P3.blake3 (ep1Statement claimBytes))` through
`ep1Tiling2HopPins` under `statementRoot = true`, encoding with `ep1Tiling2TerminalSpec`, and
serializing via `OuterCompact.serializeMultiClaimWords`. Always returns `some`
(`ep1Tiling2OuterClaims?_eq_some`). -/
def ep1Tiling2OuterClaims? (claimBytes : ByteArray) : Option ByteArray := do
  let args ← tiling2ExpectedArgs true ep1Tiling2HopPins
    (digestBytes pinnedAggrCVkDigest)
    (CertiFri.P3.blake3 (ep1Statement claimBytes))
  let rows ← tiling2EncodeClaims ep1Tiling2TerminalSpec args
  pure (serializeMultiClaimWords rows)

/-- Total reference 4-hop `lean-tiling2-v1` terminal outer claim bytes (`176` bytes) for
`claimBytes`. Equals the unique payload of `ep1Tiling2OuterClaims? claimBytes`
(`ep1Tiling2OuterClaims?_eq_some_claims`). -/
def ep1Tiling2OuterClaims (claimBytes : ByteArray) : ByteArray :=
  (ep1Tiling2OuterClaims? claimBytes).getD ByteArray.empty

/-! ## Section 3: Grounded-Compile Executable Twins (`*32`) -/

/-- ASCII bytes of `"ix/compress-wrap/v1\x00"` (20 bytes), stored as a literal `ByteArray` to avoid
`String.toUTF8` / `rt.string` in grounded IxCC compilation. -/
def compressWrapDomain32 : ByteArray :=
  ByteArray.mk #[
    0x69, 0x78, 0x2f, 0x63, 0x6f, 0x6d, 0x70, 0x72, 0x65, 0x73,
    0x73, 0x2d, 0x77, 0x72, 0x61, 0x70, 0x2f, 0x76, 0x31, 0x00]

/-- Grounded-compile plain BLAKE3 statement-root digest
`BLAKE3("ix/compress-wrap/v1\x00" ‖ vkDigest ‖ claimsDigest)`. -/
def compressWrapDigest32 (vkDigest claimsDigest : Digest) : Digest :=
  let b := pushDigest compressWrapDomain32 vkDigest
  let b := pushDigest b claimsDigest
  blake3KeyDigest32 b

/-- Grounded-compile serializer for a hop 1 wide 18-word `CompressWrap` claim (`160` bytes):
single row `[1, 0] ++ 0^8 ++ root[0..7]`. -/
def encodeTiling2WideClaim32 (root : Digest) : ByteArray :=
  encodeDigestPairClaim32 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ root

/-- Grounded-compile serializer for an intermediate hop 2 / hop 3 chunked `shard_width = 12` claim
(`216` bytes):
- row 0 (12 words): `[2^34 + 1, 0, 0×8, root.w0, root.w1]`;
- row 1 (12 words): `[2^35 + 1, 0, root.w2..root.w7, 0×4]`. -/
def encodeTiling2ChunkedClaim32 (root : Digest) : ByteArray :=
  let b := pushU64Nat (ByteArray.emptyWithCapacity 216) 2
  let b := pushU64Nat b 12
  let b := pushU64Nat b ep1Tiling2Chunk0Channel
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b root.w0
  let b := pushU32AsU64 b root.w1
  let b := pushU64Nat b 12
  let b := pushU64Nat b ep1Tiling2Chunk1Channel
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b root.w2
  let b := pushU32AsU64 b root.w3
  let b := pushU32AsU64 b root.w4
  let b := pushU32AsU64 b root.w5
  let b := pushU32AsU64 b root.w6
  let b := pushU32AsU64 b root.w7
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  pushU32AsU64 b 0

/-- Grounded-compile serializer for the terminal hop 4 `shard_width = 20` claim (`176` bytes):
single row `[1, 0×8, root.w0..root.w7, 0×3]`. -/
def encodeTiling2TerminalClaim32 (root : Digest) : ByteArray :=
  let b := pushU64Nat (ByteArray.emptyWithCapacity 176) 1
  let b := pushU64Nat b 20
  let b := pushU64Nat b 1
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  let b := pushDigestWordsU64 b root
  let b := pushU32AsU64 b 0
  let b := pushU32AsU64 b 0
  pushU32AsU64 b 0

/-- Straight-line, closure-free grounded-compile twin of `ep1Tiling2OuterClaims` (`176` bytes). -/
def ep1Tiling2OuterClaims32 (claimBytes : ByteArray) : ByteArray :=
  let d0 := blake3KeyDigest32 (ep1Statement32 claimBytes)
  let r1 := compressWrapDigest32 pinnedAggrCVkDigest d0
  let d1 := blake3KeyDigest32 (encodeTiling2WideClaim32 r1)
  let r2 := compressWrapDigest32 ep1Tiling2Hop1VkDigest d1
  let d2 := blake3KeyDigest32 (encodeTiling2ChunkedClaim32 r2)
  let r3 := compressWrapDigest32 ep1Tiling2Hop2VkDigest d2
  let d3 := blake3KeyDigest32 (encodeTiling2ChunkedClaim32 r3)
  let r4 := compressWrapDigest32 ep1Tiling2Hop3VkDigest d3
  encodeTiling2TerminalClaim32 r4

/-! ## Section 4: Claim-Binding Key-Pinning Entry Points & Reference Specs -/

/-- **Claim-binding, key-pinning compiled Endpoint 1 transparent `"compact-lb5"` verifier for 4-hop
`lean-tiling2-v1` frames** (`logBlowup = 5`, blowup `32`): decodes `(vkBytes, claimBytes, compactBytes)`,
requires `blake3KeyDigest32 vkBytes == pinnedTiling2CompactVkDigest`
(`tools/ep1-tiling2/outer-stark-compact-lb5.vk`), computes `ep1Tiling2OuterClaims32 claimBytes`,
and runs `verifyCompactCompactLb532Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1ClaimTiling2CompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2CompactVkDigest then false
    else verifyCompactCompactLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- **Claim-binding, key-pinning compiled Endpoint 1 transparent `"balanced-lb5"` verifier for 4-hop
`lean-tiling2-v1` frames** (`logBlowup = 5`, blowup `32`): decodes `(vkBytes, claimBytes, compactBytes)`,
requires `blake3KeyDigest32 vkBytes == pinnedTiling2BalancedVkDigest`
(`tools/ep1-tiling2/outer-stark-balanced-lb5.vk`), computes `ep1Tiling2OuterClaims32 claimBytes`,
and runs `verifyCompactBalancedLb532Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1ClaimTiling2BalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2BalancedVkDigest then false
    else verifyCompactBalancedLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimTiling2CompactPinned` (`compact-lb5`, blowup `32`). -/
def verifyEp1ClaimTiling2CompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) &&
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimTiling2BalancedPinned` (`balanced-lb5`, blowup `32`). -/
def verifyEp1ClaimTiling2BalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) &&
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes

/-! ## Section 5: Structural & Semantic Equality Proofs -/

section Proofs

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private theorem pushU32W_toList (buf : ByteArray) (w : UInt32) :
    (pushU32W buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [pushU32W, ByteArray.push, List.append_assoc]

private theorem uint8_ofNat_toNat_eq (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat_ofNat]

private theorem uint32_ofNat_toNat_eq (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  simp [UInt32.ofNat, UInt32.toNat_ofNat]

private theorem u32_shift_toUInt8_toNat (w : UInt32) (k : Nat) (hk : k < 32) :
    (w >>> UInt32.ofNat k).toUInt8.toNat = (w.toNat / 2 ^ k) % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, uint32_ofNat_toNat_eq,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u32_ofNat_shift_toUInt8 (n k : Nat) (hk : k + 8 ≤ 32) :
    (UInt32.ofNat n >>> UInt32.ofNat k).toUInt8 = UInt8.ofNat ((n >>> k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [u32_shift_toUInt8_toNat _ k (by omega), uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem u32_ofNat_toUInt8 (n : Nat) :
    (UInt32.ofNat n).toUInt8 = UInt8.ofNat ((n >>> 0) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq, Nat.shiftRight_zero,
    Nat.mod_mod]
  have : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
  change n % 2 ^ 32 % 256 = n % 256
  rw [this, Nat.mod_mul_right_mod]

private theorem shiftRight_add_eq (n a b : Nat) : (n >>> a) >>> b = n >>> (a + b) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem u64leBytes_toList (n : Nat) :
    (u64leBytes n).data.toList =
      [UInt8.ofNat ((n >>> 0) % 256), UInt8.ofNat ((n >>> 8) % 256),
       UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256),
       UInt8.ofNat ((n >>> 32) % 256), UInt8.ofNat ((n >>> 40) % 256),
       UInt8.ofNat ((n >>> 48) % 256), UInt8.ofNat ((n >>> 56) % 256)] := by
  simp [u64leBytes, List.range_succ]

private theorem emptyWithCapacity_append (c : Nat) (b : ByteArray) :
    ByteArray.emptyWithCapacity c ++ b = b := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append]
  rfl

private theorem pushU64Nat_eq_append (buf : ByteArray) (n : Nat) :
    pushU64Nat buf n = buf ++ u64leBytes n := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append, u64leBytes_toList]
  unfold pushU64Nat
  rw [pushU32W_toList, pushU32W_toList, List.append_assoc]
  rw [u32_ofNat_toUInt8 n, u32_ofNat_toUInt8 (n >>> 32)]
  change buf.data.toList ++
    ([UInt8.ofNat ((n >>> 0) % 256),
      (UInt32.ofNat n >>> UInt32.ofNat 8).toUInt8,
      (UInt32.ofNat n >>> UInt32.ofNat 16).toUInt8,
      (UInt32.ofNat n >>> UInt32.ofNat 24).toUInt8] ++
     [UInt8.ofNat (((n >>> 32) >>> 0) % 256),
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 8).toUInt8,
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 16).toUInt8,
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 24).toUInt8]) = _
  rw [u32_ofNat_shift_toUInt8 n 8 (by omega),
      u32_ofNat_shift_toUInt8 n 16 (by omega),
      u32_ofNat_shift_toUInt8 n 24 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 8 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 16 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 24 (by omega)]
  simp only [shiftRight_add_eq, List.cons_append, List.nil_append]

private theorem pushU32AsU64_eq_append (buf : ByteArray) (w : UInt32) :
    pushU32AsU64 buf w = buf ++ u64leBytes w.toNat := by
  have h : pushU32AsU64 buf w = pushU64Nat buf w.toNat := by
    unfold pushU32AsU64 pushU64Nat
    have hhi : w.toNat >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt w.toNat_lt
    rw [UInt32.ofNat_toNat, hhi]
    rfl
  rw [h, pushU64Nat_eq_append]

private theorem pushWord32_toList (buf : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [LittleEndian.pushWord32, ByteArray.push, List.append_assoc]

private theorem digestBytes_toList (d : Digest) :
    (digestBytes d).data.toList =
      [d.w0.toUInt8, (d.w0 >>> 8).toUInt8, (d.w0 >>> 16).toUInt8, (d.w0 >>> 24).toUInt8,
       d.w1.toUInt8, (d.w1 >>> 8).toUInt8, (d.w1 >>> 16).toUInt8, (d.w1 >>> 24).toUInt8,
       d.w2.toUInt8, (d.w2 >>> 8).toUInt8, (d.w2 >>> 16).toUInt8, (d.w2 >>> 24).toUInt8,
       d.w3.toUInt8, (d.w3 >>> 8).toUInt8, (d.w3 >>> 16).toUInt8, (d.w3 >>> 24).toUInt8,
       d.w4.toUInt8, (d.w4 >>> 8).toUInt8, (d.w4 >>> 16).toUInt8, (d.w4 >>> 24).toUInt8,
       d.w5.toUInt8, (d.w5 >>> 8).toUInt8, (d.w5 >>> 16).toUInt8, (d.w5 >>> 24).toUInt8,
       d.w6.toUInt8, (d.w6 >>> 8).toUInt8, (d.w6 >>> 16).toUInt8, (d.w6 >>> 24).toUInt8,
       d.w7.toUInt8, (d.w7 >>> 8).toUInt8, (d.w7 >>> 16).toUInt8, (d.w7 >>> 24).toUInt8] := by
  unfold digestBytes Digest.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord32_toList, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

private theorem pushDigest_eq_append (buf : ByteArray) (d : Digest) :
    pushDigest buf d = buf ++ digestBytes d := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append, digestBytes_toList]
  unfold pushDigest
  simp only [pushU32W_toList, List.append_assoc, List.cons_append, List.nil_append]

private theorem serializeMultiClaimWords_eq_u64le (rows : Array (Array Nat)) :
    serializeMultiClaimWords rows =
      rows.foldl (fun acc row =>
        row.foldl (fun a w => a ++ u64leBytes w) (acc ++ u64leBytes row.size))
        (u64leBytes rows.size) := rfl

private theorem blake3KeyDigest32_digestBytes (bs : ByteArray) :
    digestBytes (blake3KeyDigest32 bs) = CertiFri.P3.blake3 bs := by
  rw [← digestToBytes_eq_digestBytes]
  exact blake3KeyDigest32_toBytes_eq bs

private theorem intermediateSpec_words_canonical :
    ∀ row ∈ ep1Tiling2IntermediateSpec.requestTemplate.toList,
      ∀ w ∈ row.toList, w < Goldilocks.order := by
  decide

private theorem hop1_headers_canonical :
    1 < Goldilocks.order ∧ 0 < Goldilocks.order := by
  decide

private theorem zeroDigest_words :
    digestWords (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Digest).toBytes = [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [digestWords_toBytes]
  rfl

private theorem compressWrapDigest32_eq (vkDigest claimsDigest : Digest) :
    compressWrapDigest32 vkDigest claimsDigest =
      Blake3.hash (compressWrapStatementDomain ++ digestBytes vkDigest ++ digestBytes claimsDigest) := by
  have hdom : compressWrapDomain32 = compressWrapStatementDomain := by
    apply ByteArray.ext
    decide
  unfold compressWrapDigest32
  dsimp +zetaHave only
  rw [pushDigest_eq_append, pushDigest_eq_append, hdom, blake3KeyDigest32_eq]

private theorem compressWrapStatementArgs_digests (vkDigest claimsDigest : Digest) :
    compressWrapStatementArgs (digestBytes vkDigest) (digestBytes claimsDigest) =
      let r := compressWrapDigest32 vkDigest claimsDigest
      [0, 0, 0, 0, 0, 0, 0, 0,
       r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
       r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat] := by
  unfold compressWrapStatementArgs CertiFri.P3.blake3
  dsimp +zetaHave only
  rw [← compressWrapDigest32_eq vkDigest claimsDigest, digestWords_toBytes]
  rfl

private theorem encodeTiling2WideClaim32_eq (r : Digest) :
    encodeTiling2WideClaim32 r =
      serializeSingleClaimWords
        ([1, 0] ++
          [0, 0, 0, 0, 0, 0, 0, 0,
           r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
           r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat]) := by
  unfold encodeTiling2WideClaim32
  rw [encodeDigestPairClaim32_eq, zeroDigest_words, digestWords_toBytes]
  rfl

private theorem tiling2EncodeClaims_intermediate_aux (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2IntermediateSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[
        #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1],
        #[ep1Tiling2Chunk1Channel, 0, w2, w3, w4, w5, w6, w7, 0, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2IntermediateSpec ep1Tiling2Chunk0Channel
    ep1Tiling2Chunk1Channel outerBounds
  simp [splitChunksAux]
  decide

private theorem tiling2EncodeClaims_intermediate (r : Digest) :
    tiling2EncodeClaims ep1Tiling2IntermediateSpec
      [0, 0, 0, 0, 0, 0, 0, 0,
       r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
       r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat] =
      some #[
        #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, r.w0.toNat, r.w1.toNat],
        #[ep1Tiling2Chunk1Channel, 0, r.w2.toNat, r.w3.toNat, r.w4.toNat, r.w5.toNat,
          r.w6.toNat, r.w7.toNat, 0, 0, 0, 0]] :=
  tiling2EncodeClaims_intermediate_aux ..

private theorem encodeTiling2ChunkedClaim32_eq (r : Digest) :
    encodeTiling2ChunkedClaim32 r =
      serializeMultiClaimWords #[
        #[ep1Tiling2Chunk0Channel, 0, 0, 0, 0, 0, 0, 0, 0, 0, r.w0.toNat, r.w1.toNat],
        #[ep1Tiling2Chunk1Channel, 0, r.w2.toNat, r.w3.toNat, r.w4.toNat, r.w5.toNat,
          r.w6.toNat, r.w7.toNat, 0, 0, 0, 0]] := by
  rw [serializeMultiClaimWords_eq_u64le]
  unfold encodeTiling2ChunkedClaim32
  simp only [pushU32AsU64_eq_append, pushU64Nat_eq_append, emptyWithCapacity_append]
  rfl

private theorem tiling2EncodeClaims_terminal_aux (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2TerminalSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2TerminalSpec
  simp

private theorem tiling2EncodeClaims_terminal (r : Digest) :
    tiling2EncodeClaims ep1Tiling2TerminalSpec
      [0, 0, 0, 0, 0, 0, 0, 0,
       r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
       r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat] =
      some #[
        #[1, 0, 0, 0, 0, 0, 0, 0, 0,
          r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
          r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat, 0, 0, 0]] :=
  tiling2EncodeClaims_terminal_aux ..

private theorem encodeTiling2TerminalClaim32_eq (r : Digest) :
    encodeTiling2TerminalClaim32 r =
      serializeMultiClaimWords #[
        #[1, 0, 0, 0, 0, 0, 0, 0, 0,
          r.w0.toNat, r.w1.toNat, r.w2.toNat, r.w3.toNat,
          r.w4.toNat, r.w5.toNat, r.w6.toNat, r.w7.toNat, 0, 0, 0]] := by
  rw [serializeMultiClaimWords_eq_u64le]
  unfold encodeTiling2TerminalClaim32 pushDigestWordsU64
  simp only [pushU32AsU64_eq_append, pushU64Nat_eq_append, emptyWithCapacity_append]
  rfl

private theorem intermediate_hopStepValid (pinVk curVk curClaims : Digest) :
    let r := compressWrapDigest32 curVk curClaims
    let nextClaims := blake3KeyDigest32 (encodeTiling2ChunkedClaim32 r)
    HopStepValid
      { vkDigest := digestBytes pinVk
        entryCallChannel := ep1Tiling2Chunk0Channel
        entryFnIndex := 0
        tiling2Spec? := some ep1Tiling2IntermediateSpec }
      (digestBytes curVk) (digestBytes curClaims)
      (digestBytes pinVk) (digestBytes nextClaims) := by
  dsimp only
  unfold HopStepValid
  dsimp only
  rw [compressWrapStatementArgs_digests curVk curClaims]
  refine ⟨rfl, by decide, intermediateSpec_words_canonical, rfl, rfl, _,
    tiling2EncodeClaims_intermediate _, ?_⟩
  rw [blake3KeyDigest32_digestBytes, encodeTiling2ChunkedClaim32_eq]

private theorem ep1Tiling2_chain_and_encode (claimBytes : ByteArray) :
    let d0 := blake3KeyDigest32 (ep1Statement32 claimBytes)
    let r1 := compressWrapDigest32 pinnedAggrCVkDigest d0
    let d1 := blake3KeyDigest32 (encodeTiling2WideClaim32 r1)
    let r2 := compressWrapDigest32 ep1Tiling2Hop1VkDigest d1
    let d2 := blake3KeyDigest32 (encodeTiling2ChunkedClaim32 r2)
    let r3 := compressWrapDigest32 ep1Tiling2Hop2VkDigest d2
    let d3 := blake3KeyDigest32 (encodeTiling2ChunkedClaim32 r3)
    let r4 := compressWrapDigest32 ep1Tiling2Hop3VkDigest d3
    let args :=
      [0, 0, 0, 0, 0, 0, 0, 0,
       r4.w0.toNat, r4.w1.toNat, r4.w2.toNat, r4.w3.toNat,
       r4.w4.toNat, r4.w5.toNat, r4.w6.toNat, r4.w7.toNat]
    let rows := #[
      #[1, 0, 0, 0, 0, 0, 0, 0, 0,
        r4.w0.toNat, r4.w1.toNat, r4.w2.toNat, r4.w3.toNat,
        r4.w4.toNat, r4.w5.toNat, r4.w6.toNat, r4.w7.toNat, 0, 0, 0]]
    tiling2ExpectedArgs true ep1Tiling2HopPins
      (digestBytes pinnedAggrCVkDigest)
      (CertiFri.P3.blake3 (ep1Statement claimBytes)) = some args ∧
    tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows ∧
    ep1Tiling2OuterClaims32 claimBytes = serializeMultiClaimWords rows := by
  intro d0 r1 d1 r2 d2 r3 d3 r4 args rows
  have hd0 : CertiFri.P3.blake3 (ep1Statement claimBytes) = digestBytes d0 := by
    rw [← ep1Statement32_eq claimBytes, blake3KeyDigest32_digestBytes]
  have hstep1 : HopStepValid
      { vkDigest := digestBytes ep1Tiling2Hop1VkDigest
        entryCallChannel := 1
        entryFnIndex := 0
        tiling2Spec? := none }
      (digestBytes pinnedAggrCVkDigest) (digestBytes d0)
      (digestBytes ep1Tiling2Hop1VkDigest) (digestBytes d1) := by
    unfold HopStepValid
    dsimp only
    rw [compressWrapStatementArgs_digests pinnedAggrCVkDigest d0]
    refine ⟨rfl, hop1_headers_canonical.1, hop1_headers_canonical.2, ?_⟩
    change digestBytes (blake3KeyDigest32 (encodeTiling2WideClaim32 r1)) = _
    rw [blake3KeyDigest32_digestBytes, encodeTiling2WideClaim32_eq]
  have hstep2 := intermediate_hopStepValid ep1Tiling2Hop2VkDigest ep1Tiling2Hop1VkDigest d1
  have hstep3 := intermediate_hopStepValid ep1Tiling2Hop3VkDigest ep1Tiling2Hop2VkDigest d2
  have hchainValid : HopChainValid ep1Tiling2HopPins
      (digestBytes pinnedAggrCVkDigest) (digestBytes d0)
      (digestBytes ep1Tiling2Hop3VkDigest) (digestBytes d3) :=
    HopChainValid.cons hstep1 (HopChainValid.cons hstep2 (HopChainValid.cons hstep3 (.nil _ _)))
  have hchain : chainHopStatementsChecked ep1Tiling2HopPins
      (digestBytes pinnedAggrCVkDigest) (digestBytes d0) =
      some (digestBytes ep1Tiling2Hop3VkDigest, digestBytes d3) :=
    (chainHopStatementsChecked_eq_some_iff ..).mpr hchainValid
  have hargs : tiling2ExpectedArgs true ep1Tiling2HopPins
      (digestBytes pinnedAggrCVkDigest)
      (CertiFri.P3.blake3 (ep1Statement claimBytes)) = some args := by
    rw [hd0]
    unfold tiling2ExpectedArgs
    have hsz0 : (digestBytes pinnedAggrCVkDigest).size = 32 := digestBytes_size _
    have hsz1 : (digestBytes d0).size = 32 := digestBytes_size _
    have hpins : ep1Tiling2HopPins.all (fun p => p.vkDigest.size == 32) = true := by
      simp only [ep1Tiling2HopPins, List.all_cons, List.all_nil, digestBytes_size, beq_self_eq_true,
        Bool.and_self]
    simp only [hsz0, hsz1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hpins, Bool.not_true, Bool.and_false, hchain, Option.map_some]
    exact congrArg some (compressWrapStatementArgs_digests ep1Tiling2Hop3VkDigest d3)
  refine ⟨hargs, tiling2EncodeClaims_terminal r4, ?_⟩
  unfold ep1Tiling2OuterClaims32
  exact encodeTiling2TerminalClaim32_eq r4

end Proofs

/-- Exact equality of the literal 20-byte `compressWrapDomain32` against
`"ix/compress-wrap/v1\x00".toUTF8`. -/
theorem compressWrapDomain32_eq :
    compressWrapDomain32 = "ix/compress-wrap/v1\x00".toUTF8 := by
  apply ByteArray.ext
  decide

/-- `compressWrapDomain32` equals `OuterCompact.compressWrapStatementDomain`. -/
theorem compressWrapDomain32_eq_statementDomain :
    compressWrapDomain32 = compressWrapStatementDomain :=
  compressWrapDomain32_eq

/-- `compressWrapDomain32` has exact length 20 bytes. -/
theorem compressWrapDomain32_size : compressWrapDomain32.size = 20 := by
  decide

/-- Hex check of `ep1Tiling2Hop1VkDigest` against `tools/ep1-tiling2/outer-meta.json`. -/
theorem ep1Tiling2Hop1VkDigest_ofHex :
    Digest.ofHex?
      "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1" =
      some ep1Tiling2Hop1VkDigest := by
  decide

/-- Hex check of `ep1Tiling2Hop2VkDigest` against `tools/ep1-tiling2/outer-meta.json`. -/
theorem ep1Tiling2Hop2VkDigest_ofHex :
    Digest.ofHex?
      "dc10d7b3bbd221a03d23dc63a9c31baf2d8174e038f6ce6facd6a7bc4a0da9e9" =
      some ep1Tiling2Hop2VkDigest := by
  decide

/-- Hex check of `ep1Tiling2Hop3VkDigest` against `tools/ep1-tiling2/outer-meta.json`. -/
theorem ep1Tiling2Hop3VkDigest_ofHex :
    Digest.ofHex?
      "7e092b272b9838cdccd149047859534b0b76714d570d735ee8b4b0f7e57787fe" =
      some ep1Tiling2Hop3VkDigest := by
  decide

/-- The three pinned intermediate hop digests are pairwise distinct and distinct from
`pinnedIxvmCVkDigest`, `pinnedAggrCVkDigest`, `pinnedTiling2CompactVkDigest`, and
`pinnedTiling2BalancedVkDigest`. -/
theorem ep1Tiling2HopVkDigests_distinct :
    ep1Tiling2Hop1VkDigest ≠ ep1Tiling2Hop2VkDigest ∧
    ep1Tiling2Hop1VkDigest ≠ ep1Tiling2Hop3VkDigest ∧
    ep1Tiling2Hop2VkDigest ≠ ep1Tiling2Hop3VkDigest ∧
    ep1Tiling2Hop1VkDigest ≠ pinnedAggrCVkDigest ∧
    ep1Tiling2Hop2VkDigest ≠ pinnedAggrCVkDigest ∧
    ep1Tiling2Hop3VkDigest ≠ pinnedAggrCVkDigest ∧
    ep1Tiling2Hop1VkDigest ≠ pinnedIxvmCVkDigest ∧
    ep1Tiling2Hop2VkDigest ≠ pinnedIxvmCVkDigest ∧
    ep1Tiling2Hop3VkDigest ≠ pinnedIxvmCVkDigest ∧
    ep1Tiling2Hop1VkDigest ≠ pinnedTiling2CompactVkDigest ∧
    ep1Tiling2Hop2VkDigest ≠ pinnedTiling2CompactVkDigest ∧
    ep1Tiling2Hop3VkDigest ≠ pinnedTiling2CompactVkDigest ∧
    ep1Tiling2Hop1VkDigest ≠ pinnedTiling2BalancedVkDigest ∧
    ep1Tiling2Hop2VkDigest ≠ pinnedTiling2BalancedVkDigest ∧
    ep1Tiling2Hop3VkDigest ≠ pinnedTiling2BalancedVkDigest := by
  decide

/-- **Exact semantic equality (Option form)**: `ep1Tiling2OuterClaims? claimBytes` always succeeds
and equals `some (ep1Tiling2OuterClaims32 claimBytes)`. -/
theorem ep1Tiling2OuterClaims?_eq_some (claimBytes : ByteArray) :
    some (ep1Tiling2OuterClaims32 claimBytes) = ep1Tiling2OuterClaims? claimBytes := by
  obtain ⟨hargs, henc, hser⟩ := ep1Tiling2_chain_and_encode claimBytes
  unfold ep1Tiling2OuterClaims?
  simp only [bind, Option.bind, pure, hargs, henc, hser]

/-- **Exact semantic equality (total form)**: `ep1Tiling2OuterClaims32 claimBytes` equals
`ep1Tiling2OuterClaims claimBytes` for every `claimBytes`. -/
theorem ep1Tiling2OuterClaims32_eq (claimBytes : ByteArray) :
    ep1Tiling2OuterClaims32 claimBytes = ep1Tiling2OuterClaims claimBytes := by
  unfold ep1Tiling2OuterClaims
  rw [← ep1Tiling2OuterClaims?_eq_some claimBytes]
  simp only [Option.getD_some]

/-- `ep1Tiling2OuterClaims? claimBytes` always returns `some (ep1Tiling2OuterClaims claimBytes)`. -/
theorem ep1Tiling2OuterClaims?_eq_some_claims (claimBytes : ByteArray) :
    ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) := by
  rw [← ep1Tiling2OuterClaims32_eq claimBytes]
  exact (ep1Tiling2OuterClaims?_eq_some claimBytes).symm

/-- Explicit witness characterization of `ep1Tiling2OuterClaims claimBytes` through
`OuterCompact.tiling2ExpectedArgs`, `OuterCompact.tiling2EncodeClaims`, and
`OuterCompact.serializeMultiClaimWords`. -/
theorem ep1Tiling2OuterClaims_spec (claimBytes : ByteArray) :
    ∃ args rows,
      tiling2ExpectedArgs true ep1Tiling2HopPins
        (digestBytes pinnedAggrCVkDigest)
        (CertiFri.P3.blake3 (ep1Statement claimBytes)) = some args ∧
      tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows ∧
      ep1Tiling2OuterClaims claimBytes = serializeMultiClaimWords rows := by
  obtain ⟨hargs, henc, hser⟩ := ep1Tiling2_chain_and_encode claimBytes
  rw [← ep1Tiling2OuterClaims32_eq claimBytes]
  exact ⟨_, _, hargs, henc, hser⟩

/-- `ep1Tiling2OuterClaims32` always emits exactly `176` bytes (`22` little-endian `u64` words). -/
theorem ep1Tiling2OuterClaims32_size (claimBytes : ByteArray) :
    (ep1Tiling2OuterClaims32 claimBytes).size = 176 := by
  unfold ep1Tiling2OuterClaims32 encodeTiling2TerminalClaim32 pushDigestWordsU64
  simp only [pushU32AsU64_eq_append, pushU64Nat_eq_append, emptyWithCapacity_append,
    ByteArray.size_append, u64leBytes_size]

/-- `ep1Tiling2OuterClaims` always emits exactly `176` bytes. -/
theorem ep1Tiling2OuterClaims_size (claimBytes : ByteArray) :
    (ep1Tiling2OuterClaims claimBytes).size = 176 := by
  rw [← ep1Tiling2OuterClaims32_eq claimBytes]
  exact ep1Tiling2OuterClaims32_size claimBytes

/-! ## Section 6: Entry-Point Semantic Equality, Acceptance, and Negative Controls -/

/-- **Exact semantic equality (`compact-lb5`, blowup `32`, 4-hop claim-binding & key-pinned)**:
`verifyEp1ClaimTiling2CompactPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.hash vkBytes = pinnedTiling2CompactVkDigest`
and `outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2CompactPinned_eq :
    ∀ bs : ByteArray,
      verifyEp1ClaimTiling2CompactPinned bs = verifyEp1ClaimTiling2CompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimTiling2CompactPinned verifyEp1ClaimTiling2CompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq,
      verifyCompactCompactLb532Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) <;> rfl

/-- **Exact semantic equality (`balanced-lb5`, blowup `32`, 4-hop claim-binding & key-pinned)**:
`verifyEp1ClaimTiling2BalancedPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest`
and `outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_eq :
    ∀ bs : ByteArray,
      verifyEp1ClaimTiling2BalancedPinned bs = verifyEp1ClaimTiling2BalancedPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimTiling2BalancedPinned verifyEp1ClaimTiling2BalancedPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq,
      verifyCompactBalancedLb532Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) <;> rfl

/-- If `verifyEp1ClaimTiling2CompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes to `pinnedTiling2CompactVkDigest`
and whose `compactBytes` is accepted by `outerAcceptsStrict false "compact-lb5"` against
`ep1Tiling2OuterClaims claimBytes`. -/
theorem verifyEp1ClaimTiling2CompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq] at h
  unfold verifyEp1ClaimTiling2CompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl, h.1, h.2⟩

/-- If `verifyEp1ClaimTiling2BalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes to `pinnedTiling2BalancedVkDigest`
and whose `compactBytes` is accepted by `outerAcceptsStrict false "balanced-lb5"` against
`ep1Tiling2OuterClaims claimBytes`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq] at h
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl, h.1, h.2⟩

/-- **Negative control (`compact-lb5`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedTiling2CompactVkDigest` is rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2CompactVkDigest) :
    verifyEp1ClaimTiling2CompactPinned bs = false := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq]
  unfold verifyEp1ClaimTiling2CompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`balanced-lb5`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedTiling2BalancedVkDigest` is rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2BalancedVkDigest) :
    verifyEp1ClaimTiling2BalancedPinned bs = false := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq]
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`compact-lb5`)**: any malformed frame (`decodeEp1Frame bs = none`,
including empty, truncated, or trailing-byte inputs) is rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_malformed_frame
    {bs : ByteArray} (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2CompactPinned bs = false := by
  unfold verifyEp1ClaimTiling2CompactPinned
  rw [hdec]

/-- **Negative control (`balanced-lb5`)**: any malformed frame (`decodeEp1Frame bs = none`,
including empty, truncated, or trailing-byte inputs) is rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_malformed_frame
    {bs : ByteArray} (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2BalancedPinned bs = false := by
  unfold verifyEp1ClaimTiling2BalancedPinned
  rw [hdec]

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.compressWrapDomain32_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapDomain32_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.compressWrapDomain32_eq_statementDomain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapDomain32_eq_statementDomain

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.compressWrapDomain32_size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapDomain32_size

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2Hop1VkDigest_ofHex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Hop1VkDigest_ofHex

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2Hop2VkDigest_ofHex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Hop2VkDigest_ofHex

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2Hop3VkDigest_ofHex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2Hop3VkDigest_ofHex

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2HopVkDigests_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2HopVkDigests_distinct

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims?_eq_some

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims32_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims?_eq_some_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims?_eq_some_claims

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims_spec

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims32_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims32_size

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims_size

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_malformed_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_malformed_frame

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_malformed_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_malformed_frame

end Ix.Cert.MultiStark.OuterCompiled

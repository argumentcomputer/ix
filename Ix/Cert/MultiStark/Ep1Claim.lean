import Ix.Cert.MultiStark.OuterCompiledPinned
import Cryptix.B2M16

/-! # Claim- and Inner-VK-Binding Outer Claim Derivation (`Ix.Cert.MultiStark.Ep1Claim`)

Shared, Mathlib-free, IxCC-compilable specification and monomorphized compiled forms for computing
the exact outer Multi-STARK claim bytes from raw `Ix.Claim.ser` bytes and the four compiled-in
inner key pins (`ixvm-c` and `aggregation-c` verifying-key digests and entry indices from
`tools/formal-aiur.keys`), plus the three pinned predecessor hop digests and claim templates of the
4-hop `lean-tiling2-v1` ladder (`tools/ep1-tiling2/outer-meta.json`).

## Design (W3 / `D2-ep1-binding`)
- **Prover never supplies outer claims.** The claim-binding EP1 verifiers
  (`OuterClaimPinned`, `OuterClaimTiling2Pinned`) take the frame
  `vkBytes ‖ claimBytes ‖ compactBytes` (where `claimBytes` are the exact `Ix.Claim.ser` bytes) and
  compute `ep1OuterClaims32 claimBytes` (1-hop) or `ep1Tiling2OuterClaims32 claimBytes` (4-hop)
  inside the verified Lean function before running the strict outer STARK verifier.
- **No `String`, no closures, no `UInt64` heap objects, no big `Nat`s in `*32`.** Every compiled
  helper uses `OuterCompiled.blake3KeyDigest32`, `OuterCompiled.pushU32W`, and
  `OuterCompiled.pushDigest` in straight-line code so IxCC's grounded `--stdin --rc on --opt`
  pipeline compiles the closure with negligible shape-instance overhead.
- **Exact semantic equality (`ep1Statement32_eq`, `ep1OuterClaims32_eq`,
  `ep1Tiling2OuterClaims32_eq`).** Every compiled function is proved byte-for-byte equal to its
  reference specification over `Cryptix.CertiFRI.P3.blake3` and `OuterCompact.*` with axioms strictly
  within `[propext, Classical.choice, Quot.sound]`.
- **No external/Rust hash assumption.** `ix verify` and the standalone EP1 verifiers share
  `ep1StatementWith Cryptix.CertiFRI.P3.blake3` (`Ep1ClaimParity` equates it to `statementBytesForRaw`
  whenever the hash function agrees with `Blake3.Rust.hash`).
- **Pin gate.** `Ix.Cert.MultiStark.Ep1ClaimKeys` checks at build time that the constants below
  match `tools/formal-aiur.keys` (`FormalAiurKeys`) and `tools/ep1-tiling2/outer-meta.json`;
  `Scripts/CheckEp1ClaimPins.lean` runs the same checks as a standalone gate with negative controls. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1Claim

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled

/-! ## Section 1: Compiled-In Inner Key Pins (`tools/formal-aiur.keys`) & 4-Hop Pins (`outer-meta.json`) -/

/-- Pinned 32-byte plain BLAKE3 digest of the `ixvm-c` verifying key (`tools/formal-aiur.keys`
line `ixvm-c`, 3rd whitespace field).
Hex: `4141089b0e04788441d3176bd26a6b1d265011c473ae51a6876587950e22bd80`. -/
def pinnedIxvmCVkDigest : Digest :=
  ⟨0x9b084141, 0x8478040e, 0x6b17d341, 0x1d6b6ad2,
   0xc4115026, 0xa651ae73, 0x95876587, 0x80bd220e⟩

/-- Pinned entry function index of `ixvm-c` (`tools/formal-aiur.keys` line `ixvm-c`, 4th field). -/
def pinnedIxvmCEntry : Nat := 0

/-- Pinned 32-byte plain BLAKE3 digest of the `aggregation-c` verifying key (`tools/formal-aiur.keys`
line `aggregation-c`, 3rd whitespace field; used by Protocol v6 outer `CompressWrap`).
Hex: `45eda2f45a55c54d898855ee84b37b8d0a3620e721d76bb82a2cbc7507ee8a7c`. -/
def pinnedAggrCVkDigest : Digest :=
  ⟨0xf4a2ed45, 0x4dc5555a, 0xee558889, 0x8d7bb384,
   0xe720360a, 0xb86bd721, 0x75bc2c2a, 0x7c8aee07⟩

/-- Pinned 64-byte `B2M16` digest of the `ixvm-c` verifying key (`tools/formal-aiur.keys`
line `vk-b2m16 ixvm-c`; committed in the 144-byte `MultiStark::ix_aggr` identity blob).
Hex: `1fd145bb03214ad64bc20a0370acda67d972609a793716635a144a4dcfcd3a1b1d7be3701285579223f55c791da1a8dc142763d0d7bd137098233ff6868650cb`. -/
def pinnedIxvmCVkB2m16 : Cryptix.CertiBlake2b.Digest64 :=
  ⟨0xd64a2103bb45d11f, 0x67daac70030ac24b, 0x631637799a6072d9, 0x1b3acdcf4d4a145a,
   0x9257851270e37b1d, 0xdca8a11d795cf523, 0x7013bdd7d0632714, 0xcb508686f63f2398⟩

/-- Pinned 64-byte `B2M16` digest of the `aggregation-c` verifying key (`tools/formal-aiur.keys`
line `vk-b2m16 aggregation-c`; committed in the 144-byte `MultiStark::ix_aggr` identity blob).
Hex: `5112f8558f06616032ff1146b216b05ded2f09983d0839963a4d4c1431e4d6aa4c64f181e5b752731a11889342a2e33768be8e37a916b133da11f00b3a92871f`. -/
def pinnedAggrCVkB2m16 : Cryptix.CertiBlake2b.Digest64 :=
  ⟨0x6061068f55f81251, 0x5db016b24611ff32, 0x9639083d98092fed, 0xaad6e431144c4d3a,
   0x7352b7e581f1644c, 0x37e3a2429388111a, 0x33b116a9378ebe68, 0x1f87923a0bf011da⟩

/-- Pinned entry function index of `aggregation-c` (`tools/formal-aiur.keys` line `aggregation-c`,
4th field). -/
def pinnedAggrCEntry : Nat := 0

/-- Entry function index of the 1-hop `compiled-trace-v1` recursive verifier
(`Ix.Cert.ProgramBridge.recursionEntryIndex`). -/
def pinnedRecursionEntry : Nat := 0

/-- Alias for `pinnedRecursionEntry` (0) used by EP1 wire/extraction bridges. -/
abbrev ep1RecursionEntryIndex : Nat := pinnedRecursionEntry

/-- Canonical 32-byte little-endian serialization of a CertiFRI `Digest`. -/
abbrev digestBytes (d : Digest) : ByteArray := d.toBytes

/-- Canonical 64-byte little-endian serialization of a `B2M16` `Digest64`. -/
abbrev digest64Bytes (d : Cryptix.CertiBlake2b.Digest64) : ByteArray := d.toBytes

/-- First 32 bytes of a 64-byte `B2M16` `Digest64` unpacked as 8 little-endian `UInt32` words
(`B2M16::pack_digest` / `MultiStark.digestGs` / `aggregate_controller::protocol::packed_digest`). -/
def digest64First32 (d : Cryptix.CertiBlake2b.Digest64) : Digest :=
  ⟨d.w0.toUInt32, (d.w0 >>> 32).toUInt32,
   d.w1.toUInt32, (d.w1 >>> 32).toUInt32,
   d.w2.toUInt32, (d.w2 >>> 32).toUInt32,
   d.w3.toUInt32, (d.w3 >>> 32).toUInt32⟩

/-- Pinned 32-byte plain BLAKE3 digest of hop 1 (`hop_pins[0].vk_digest` in
`tools/ep1-tiling2/outer-meta.json`: wide segmented `CompressWrap::verify_root`, 562,219 bytes).
Hex: `836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1`. -/
def pinnedTiling2Hop1VkDigest : Digest :=
  ⟨0xcf276783, 0x49d5aee1, 0x937e92aa, 0x5630c54c,
   0x447a1ed4, 0x92be378a, 0xa53388ca, 0xf1d8effa⟩

/-- Pinned 32-byte plain BLAKE3 digest of hop 2 (`hop_pins[1].vk_digest` in
`tools/ep1-tiling2/outer-meta.json`: tiling2 `FixedHop::verify_root`, 110,741 bytes).
Hex: `1476274568a7c61824ea1d936dfc990783ee443283e0be9f88e53f8fd333c2be`. -/
def pinnedTiling2Hop2VkDigest : Digest :=
  ⟨0x45277614, 0x18c6a768, 0x931dea24, 0x0799fc6d,
   0x3244ee83, 0x9fbee083, 0x8f3fe588, 0xbec233d3⟩

/-- Pinned 32-byte plain BLAKE3 digest of hop 3 (`hop_pins[2].vk_digest` in
`tools/ep1-tiling2/outer-meta.json`: tiling2 `FixedHop::verify_root`, 11,703 bytes).
Hex: `a08cb2a4cbc97d564d094d0e2d4fb13b9d18ccbb1bb5fd720ad65e258ffcac76`. -/
def pinnedTiling2Hop3VkDigest : Digest :=
  ⟨0xa4b28ca0, 0x567dc9cb, 0x0e4d094d, 0x3bb14f2d,
   0xbbcc189d, 0x72fdb51b, 0x255ed60a, 0x76acfc8f⟩

/-- Compatibility aliases for 4-hop `lean-tiling2-v1` hop VK digests and channel constants. -/
abbrev ep1Tiling2Hop1VkDigest : Digest := pinnedTiling2Hop1VkDigest
abbrev ep1Tiling2Hop2VkDigest : Digest := pinnedTiling2Hop2VkDigest
abbrev ep1Tiling2Hop3VkDigest : Digest := pinnedTiling2Hop3VkDigest
def ep1Tiling2Chunk0Channel : Nat := 17179869185
def ep1Tiling2Chunk1Channel : Nat := 34359738369

#guard pinnedIxvmCVkDigest.toHex == "4141089b0e04788441d3176bd26a6b1d265011c473ae51a6876587950e22bd80"
#guard pinnedAggrCVkDigest.toHex == "45eda2f45a55c54d898855ee84b37b8d0a3620e721d76bb82a2cbc7507ee8a7c"
#guard pinnedIxvmCVkB2m16.toHex == "1fd145bb03214ad64bc20a0370acda67d972609a793716635a144a4dcfcd3a1b1d7be3701285579223f55c791da1a8dc142763d0d7bd137098233ff6868650cb"
#guard pinnedAggrCVkB2m16.toHex == "5112f8558f06616032ff1146b216b05ded2f09983d0839963a4d4c1431e4d6aa4c64f181e5b752731a11889342a2e33768be8e37a916b133da11f00b3a92871f"
#guard pinnedTiling2Hop1VkDigest.toHex == "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1"
#guard pinnedTiling2Hop2VkDigest.toHex == "1476274568a7c61824ea1d936dfc990783ee443283e0be9f88e53f8fd333c2be"
#guard pinnedTiling2Hop3VkDigest.toHex == "a08cb2a4cbc97d564d094d0e2d4fb13b9d18ccbb1bb5fd720ad65e258ffcac76"

/-! ## Section 2: Reference Specifications (1-Hop and 4-Hop) -/

/-- Little-endian 8-byte encoding of a `u64` word. -/
def u64leBytes (n : Nat) : ByteArray :=
  ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩

/-- The 144-byte aggregation identity blob `Aggr.allowedOfDigests` built from 64-byte `B2M16`
VK digests and entry indices: `ixvmVk (64B) ‖ u64le(ixvmEntry) ‖ aggrVk (64B) ‖ u64le(aggrEntry)`. -/
def ep1AllowedOf (ixvmVk : Cryptix.CertiBlake2b.Digest64) (ixvmEntry : Nat)
    (aggrVk : Cryptix.CertiBlake2b.Digest64) (aggrEntry : Nat) : ByteArray :=
  ixvmVk.toBytes ++ u64leBytes ixvmEntry ++ aggrVk.toBytes ++ u64leBytes aggrEntry

/-- The 144-byte `Aggr.allowedOfDigests` identity blob for the pinned `ixvm-c` + `aggregation-c`
pair (native 64-byte `B2M16` VK digests). -/
def ep1Allowed : ByteArray :=
  ep1AllowedOf pinnedIxvmCVkB2m16 pinnedIxvmCEntry pinnedAggrCVkB2m16 pinnedAggrCEntry

/-- Inner `ix_aggr` statement bytes for an output `Ix.Claim.ser` byte string, parametric in the
hash function `h` (whose first 32 bytes are packed into 8 LE `u32` words), the 144-byte `allowed`
blob, and the aggregation entry index `aggrIdx`. -/
def ep1StatementWith (h : ByteArray → ByteArray) (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords
    ([1, aggrIdx] ++ digestWords (h allowed) ++ digestWords (h claimBytes))

/-- Pure-Lean inner `ix_aggr` statement bytes for `claimBytes` under the pinned 144-byte `ixvm-c`
+ `aggregation-c` identity blob (`ep1Allowed`) and native 64-byte `Cryptix.B2M16.root`. -/
def ep1Statement (claimBytes : ByteArray) : ByteArray :=
  ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes)
    ep1Allowed pinnedAggrCEntry claimBytes

/-- Canonical 1-hop `compiled-trace-v1` outer claims bytes for `claimBytes` under the pinned
`aggregation-c` inner verifying key (`pinnedAggrCVkDigest`) and entry `pinnedRecursionEntry = 0`. -/
def ep1OuterClaims (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords
    ([1, pinnedRecursionEntry] ++ digestWords pinnedAggrCVkDigest.toBytes ++
      digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)))

/-- Chunked narrow claim template of intermediate tiling2 hops 2 and 3 in
`tools/ep1-tiling2/outer-meta.json` (`shard_width = 12`, bus codes `2^34 + 1` and `2^35 + 1`,
`root_key = 0`). -/
def ep1Tiling2ChunkedSpec : Tiling2ClaimSpec where
  shardWidth := 12
  requestTemplate := #[
    #[17179869185, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[34359738369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Compatibility alias for `ep1Tiling2ChunkedSpec`. -/
abbrev ep1Tiling2IntermediateSpec : Tiling2ClaimSpec := ep1Tiling2ChunkedSpec

/-- The three predecessor hop pins of `tools/ep1-tiling2/outer-meta.json`. -/
def ep1Tiling2HopPins : List OuterHopPin :=
  [ { vkDigest := pinnedTiling2Hop1VkDigest.toBytes
      entryCallChannel := 1
      entryFnIndex := 0
      tiling2Spec? := none },
    { vkDigest := pinnedTiling2Hop2VkDigest.toBytes
      entryCallChannel := 17179869185
      entryFnIndex := 0
      tiling2Spec? := some ep1Tiling2ChunkedSpec },
    { vkDigest := pinnedTiling2Hop3VkDigest.toBytes
      entryCallChannel := 17179869185
      entryFnIndex := 0
      tiling2Spec? := some ep1Tiling2ChunkedSpec } ]

/-- Terminal narrow claim template of hop 4 in `tools/ep1-tiling2/outer-meta.json`
(`shard_width = 20`, single row `[1, 0, ..., 0]`). -/
def ep1Tiling2TerminalSpec : Tiling2ClaimSpec where
  shardWidth := 20
  requestTemplate := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Specification of the 4-hop `lean-tiling2-v1` terminal outer claims for `claimBytes`, chaining
`(pinnedAggrCVkDigest, blake3 (ep1Statement claimBytes))` through `ep1Tiling2HopPins` and encoding
with `ep1Tiling2TerminalSpec`. Always returns `some` (`ep1Tiling2OuterClaims?_eq_some`). -/
def ep1Tiling2OuterClaims? (claimBytes : ByteArray) : Option ByteArray := do
  let args ← tiling2ExpectedArgs true ep1Tiling2HopPins
    pinnedAggrCVkDigest.toBytes (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))
  let rows ← tiling2EncodeClaims ep1Tiling2TerminalSpec args
  pure (serializeMultiClaimWords rows)

/-- Total reference specification of the 4-hop `lean-tiling2-v1` terminal outer claims for
`claimBytes`. -/
def ep1Tiling2OuterClaims (claimBytes : ByteArray) : ByteArray :=
  (ep1Tiling2OuterClaims? claimBytes).getD ByteArray.empty

/-! ## Section 3: Grounded IxCC-Compilable Straight-Line Forms (`*32`) -/

/-- Append a 64-bit little-endian integer split into two `UInt32` halves `(lo, hi)`. -/
@[inline] def pushU64W32 (buf : ByteArray) (lo hi : UInt32) : ByteArray :=
  pushU32W (pushU32W buf lo) hi

/-- Append a `UInt32` limb as a little-endian `u64` (`hi = 0`). -/
@[inline] def pushU32AsU64 (buf : ByteArray) (w : UInt32) : ByteArray :=
  pushU64W32 buf w 0

/-- Append the 8 `UInt32` limbs of a `Digest` as 8 little-endian `u64` Goldilocks words (64 B). -/
def pushDigestAsU64Words (buf : ByteArray) (d : Digest) : ByteArray :=
  let b := pushU32AsU64 buf d.w0
  let b := pushU32AsU64 b d.w1
  let b := pushU32AsU64 b d.w2
  let b := pushU32AsU64 b d.w3
  let b := pushU32AsU64 b d.w4
  let b := pushU32AsU64 b d.w5
  let b := pushU32AsU64 b d.w6
  pushU32AsU64 b d.w7

/-- Append 8 zero `u64` words (64 bytes). -/
def pushZeroU64x8 (buf : ByteArray) : ByteArray :=
  let b := pushU64W32 buf 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  pushU64W32 b 0 0

/-- Build the 160-byte single-claim wire encoding for `[w0, w1] ++ digestWords d0 ++ digestWords d1`
with zero closures, zero `UInt64` heap objects, and zero loops. -/
def pushSingleClaim18 (w0 w1 : UInt32) (d0 d1 : Digest) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 160
  let b := pushU32AsU64 b 1
  let b := pushU32AsU64 b 18
  let b := pushU32AsU64 b w0
  let b := pushU32AsU64 b w1
  let b := pushDigestAsU64Words b d0
  pushDigestAsU64Words b d1

/-- Append a 64-byte `Digest64` as 16 little-endian `UInt32` halves in straight-line code. -/
def pushDigest64W32 (buf : ByteArray) (d : Cryptix.CertiBlake2b.Digest64) : ByteArray :=
  let b := pushU64W32 buf d.w0.toUInt32 (d.w0 >>> 32).toUInt32
  let b := pushU64W32 b   d.w1.toUInt32 (d.w1 >>> 32).toUInt32
  let b := pushU64W32 b   d.w2.toUInt32 (d.w2 >>> 32).toUInt32
  let b := pushU64W32 b   d.w3.toUInt32 (d.w3 >>> 32).toUInt32
  let b := pushU64W32 b   d.w4.toUInt32 (d.w4 >>> 32).toUInt32
  let b := pushU64W32 b   d.w5.toUInt32 (d.w5 >>> 32).toUInt32
  let b := pushU64W32 b   d.w6.toUInt32 (d.w6 >>> 32).toUInt32
  pushU64W32 b d.w7.toUInt32 (d.w7 >>> 32).toUInt32

/-- Build the 144-byte `ep1Allowed` blob in straight-line grounded code. -/
def ep1Allowed32 : ByteArray :=
  let b := ByteArray.emptyWithCapacity 144
  let b := pushDigest64W32 b pinnedIxvmCVkB2m16
  let b := pushU64W32 b 0 0
  let b := pushDigest64W32 b pinnedAggrCVkB2m16
  pushU64W32 b 0 0

/-- Monomorphized grounded inner `ix_aggr` statement bytes for `claimBytes` (native `B2M16`). -/
def ep1Statement32 (claimBytes : ByteArray) : ByteArray :=
  let allowedDig := digest64First32 (Cryptix.B2M16.root ep1Allowed32)
  let claimDig := digest64First32 (Cryptix.B2M16.root claimBytes)
  pushSingleClaim18 1 0 allowedDig claimDig

/-- **Monomorphized grounded 1-hop outer claims bytes for `claimBytes`**: computes
`ep1OuterClaims claimBytes` inside the IxCC-compiled EP1 verifier with zero closures and zero
externs. -/
def ep1OuterClaims32 (claimBytes : ByteArray) : ByteArray :=
  let stmtDig := blake3KeyDigest32 (ep1Statement32 claimBytes)
  pushSingleClaim18 1 0 pinnedAggrCVkDigest stmtDig

/-- Append the 20-byte ASCII domain prefix `"ix/compress-wrap/v1\x00"` as five `UInt32` words
(zero `String` / UTF-8 dependency in the compiled closure). -/
def pushCompressWrapDomain32 (buf : ByteArray) : ByteArray :=
  let b := pushU32W buf 0x632f7869  -- "ix/c"
  let b := pushU32W b   0x72706d6f  -- "ompr"
  let b := pushU32W b   0x2d737365  -- "ess-"
  let b := pushU32W b   0x70617277  -- "wrap"
  pushU32W b            0x0031762f  -- "/v1\0"

/-- Compute `BLAKE3("ix/compress-wrap/v1\0" ‖ vkDig ‖ stmtDig)` in grounded straight-line code
(84-byte preimage). -/
def cwDigest32 (vkDig stmtDig : Digest) : Digest :=
  let b := ByteArray.emptyWithCapacity 84
  let b := pushCompressWrapDomain32 b
  let b := pushDigest b vkDig
  let b := pushDigest b stmtDig
  blake3KeyDigest32 b

/-- Build the 160-byte wide hop-1 claim bytes for `[1, 0] ++ 0^8 ++ digestWords cw1`. -/
def pushTiling2Hop1Claims32 (cw1 : Digest) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 160
  let b := pushU32AsU64 b 1
  let b := pushU32AsU64 b 18
  let b := pushU32AsU64 b 1
  let b := pushU32AsU64 b 0
  let b := pushZeroU64x8 b
  pushDigestAsU64Words b cw1

/-- Build the 216-byte 2-row chunked narrow claim bytes for `ep1Tiling2ChunkedSpec` (`shardWidth = 12`)
on `0^8 ++ digestWords cw`:
- Row 0: `[2^34 + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, cw.w0, cw.w1]` (`2^34 + 1 = lo:1, hi:4`);
- Row 1: `[2^35 + 1, 0, cw.w2, cw.w3, cw.w4, cw.w5, cw.w6, cw.w7, 0, 0, 0, 0]` (`2^35 + 1 = lo:1, hi:8`). -/
def pushTiling2ChunkedClaims32 (cw : Digest) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 216
  let b := pushU32AsU64 b 2         -- 2 rows
  -- Row 0 (12 words)
  let b := pushU32AsU64 b 12
  let b := pushU64W32 b 1 4         -- 17179869185 = 2^34 + 1
  let b := pushU64W32 b 0 0         -- root_key = 0
  let b := pushZeroU64x8 b          -- 8 zero prefix words of compressWrapStatementArgs
  let b := pushU32AsU64 b cw.w0
  let b := pushU32AsU64 b cw.w1
  -- Row 1 (12 words)
  let b := pushU32AsU64 b 12
  let b := pushU64W32 b 1 8         -- 34359738369 = 2^35 + 1
  let b := pushU64W32 b 0 0         -- root_key = 0
  let b := pushU32AsU64 b cw.w2
  let b := pushU32AsU64 b cw.w3
  let b := pushU32AsU64 b cw.w4
  let b := pushU32AsU64 b cw.w5
  let b := pushU32AsU64 b cw.w6
  let b := pushU32AsU64 b cw.w7
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  pushU64W32 b 0 0

/-- Build the 176-byte 1-row terminal narrow claim bytes for `ep1Tiling2TerminalSpec` (`shardWidth = 20`)
on `0^8 ++ digestWords cw4`: `[1, 0^8, cw4.w0..cw4.w7, 0, 0, 0]`. -/
def pushTiling2TerminalClaims32 (cw4 : Digest) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 176
  let b := pushU32AsU64 b 1         -- 1 row
  let b := pushU32AsU64 b 20        -- 20 words
  let b := pushU32AsU64 b 1         -- bus_code = 1
  let b := pushZeroU64x8 b          -- 8 zero prefix words
  let b := pushDigestAsU64Words b cw4
  let b := pushU64W32 b 0 0
  let b := pushU64W32 b 0 0
  pushU64W32 b 0 0

/-- **Monomorphized grounded 4-hop `lean-tiling2-v1` terminal outer claims bytes for `claimBytes`**:
straight-line evaluation of the 4-hop chain `(pinnedAggrCVkDigest, blake3 (ep1Statement claimBytes))`
through `hop_pins[0..2]` (`836727cf... -> dc10d7b3... -> 7e092b27...`) to the width-20 terminal claim
row, with zero closures, zero `UInt64` heap objects, and zero externs. -/
def ep1Tiling2OuterClaims32 (claimBytes : ByteArray) : ByteArray :=
  let stmtDig := blake3KeyDigest32 (ep1Statement32 claimBytes)
  let cw1 := cwDigest32 pinnedAggrCVkDigest stmtDig
  let d1 := blake3KeyDigest32 (pushTiling2Hop1Claims32 cw1)
  let cw2 := cwDigest32 pinnedTiling2Hop1VkDigest d1
  let d2 := blake3KeyDigest32 (pushTiling2ChunkedClaims32 cw2)
  let cw3 := cwDigest32 pinnedTiling2Hop2VkDigest d2
  let d3 := blake3KeyDigest32 (pushTiling2ChunkedClaims32 cw3)
  let cw4 := cwDigest32 pinnedTiling2Hop3VkDigest d3
  pushTiling2TerminalClaims32 cw4

/-! ## Section 4: Exact Semantic Equality Proofs -/

section Proofs

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext' h

private theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

private theorem byteArray_push_toList (a : ByteArray) (x : UInt8) :
    (a.push x).data.toList = a.data.toList ++ [x] := by
  change (a.data.push x).toList = a.data.toList ++ [x]
  exact Array.toList_push ..

private theorem pushU32W_bytes (buf : ByteArray) (w : UInt32) :
    (pushU32W buf w).data.toList = buf.data.toList ++
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp only [pushU32W, byteArray_push_toList, List.append_assoc, List.cons_append, List.nil_append]

private theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 :=
  UInt8.toNat_ofNat'

private theorem u32_byte0 (w : UInt32) : w.toUInt8 = UInt8.ofNat (w.toNat % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, u8_ofNat_toNat]
  omega

private theorem u32_byte1 (w : UInt32) : (w >>> 8).toUInt8 = UInt8.ofNat ((w.toNat >>> 8) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, u8_ofNat_toNat]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h8]
  omega

private theorem u32_byte2 (w : UInt32) : (w >>> 16).toUInt8 = UInt8.ofNat ((w.toNat >>> 16) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, u8_ofNat_toNat]
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  rw [h16]
  omega

private theorem u32_byte3 (w : UInt32) : (w >>> 24).toUInt8 = UInt8.ofNat ((w.toNat >>> 24) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, u8_ofNat_toNat]
  have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
  rw [h24]
  omega

private theorem pushU64W32_eq_append (buf : ByteArray) (lo hi : UInt32) :
    pushU64W32 buf lo hi = buf ++ u64leBytes (lo.toNat + hi.toNat * 2 ^ 32) := by
  apply byteArray_ext_toList
  rw [byteArray_append_toList]
  unfold pushU64W32
  rw [pushU32W_bytes, pushU32W_bytes, List.append_assoc]
  congr 1
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  unfold u64leBytes
  rw [u32_byte0 lo, u32_byte1 lo, u32_byte2 lo, u32_byte3 lo,
      u32_byte0 hi, u32_byte1 hi, u32_byte2 hi, u32_byte3 hi]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Array.toList_map, List.map_cons, List.map_nil, Nat.shiftRight_eq_div_pow]
  have e0 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 0 % 256 = lo.toNat % 256 := by omega
  have e1 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 8 % 256 = lo.toNat / 2 ^ 8 % 256 := by omega
  have e2 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 16 % 256 = lo.toNat / 2 ^ 16 % 256 := by omega
  have e3 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 24 % 256 = lo.toNat / 2 ^ 24 % 256 := by omega
  have e4 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 32 % 256 = hi.toNat % 256 := by omega
  have e5 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 40 % 256 = hi.toNat / 2 ^ 8 % 256 := by omega
  have e6 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 48 % 256 = hi.toNat / 2 ^ 16 % 256 := by omega
  have e7 : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 56 % 256 = hi.toNat / 2 ^ 24 % 256 := by omega
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem pushU32AsU64_eq_append (buf : ByteArray) (w : UInt32) :
    pushU32AsU64 buf w = buf ++ u64leBytes w.toNat := by
  simpa [pushU32AsU64] using pushU64W32_eq_append buf w 0

private theorem serializeSingleClaimWords_eq_foldl (ws : List Nat) :
    serializeSingleClaimWords ws =
      ws.foldl (fun a w => a ++ u64leBytes w) (u64leBytes 1 ++ u64leBytes ws.length) := rfl

private theorem serializeMultiClaimWords_eq_foldl (rows : Array (Array Nat)) :
    serializeMultiClaimWords rows =
      rows.foldl (fun acc row =>
        row.foldl (fun a w => a ++ u64leBytes w) (acc ++ u64leBytes row.size))
        (u64leBytes rows.size) := rfl

private theorem byteArray_empty_append (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply byteArray_ext_toList
  rw [byteArray_append_toList]
  rfl

private theorem u32_littleEndian_reconstruct (w : UInt32) :
    (((0 * 256 + (w >>> 24).toUInt8.toNat) * 256 + (w >>> 16).toUInt8.toNat) * 256 +
      (w >>> 8).toUInt8.toNat) * 256 + w.toUInt8.toNat = w.toNat := by
  rw [u32_byte3, u32_byte2, u32_byte1, u32_byte0]
  simp only [u8_ofNat_toNat, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat < 2 ^ 32 := w.toNat_lt
  omega

private theorem digest_toBytes_toList (d : Digest) :
    d.toBytes.data.toList =
      [d.w0.toUInt8, (d.w0 >>> 8).toUInt8, (d.w0 >>> 16).toUInt8, (d.w0 >>> 24).toUInt8,
       d.w1.toUInt8, (d.w1 >>> 8).toUInt8, (d.w1 >>> 16).toUInt8, (d.w1 >>> 24).toUInt8,
       d.w2.toUInt8, (d.w2 >>> 8).toUInt8, (d.w2 >>> 16).toUInt8, (d.w2 >>> 24).toUInt8,
       d.w3.toUInt8, (d.w3 >>> 8).toUInt8, (d.w3 >>> 16).toUInt8, (d.w3 >>> 24).toUInt8,
       d.w4.toUInt8, (d.w4 >>> 8).toUInt8, (d.w4 >>> 16).toUInt8, (d.w4 >>> 24).toUInt8,
       d.w5.toUInt8, (d.w5 >>> 8).toUInt8, (d.w5 >>> 16).toUInt8, (d.w5 >>> 24).toUInt8,
       d.w6.toUInt8, (d.w6 >>> 8).toUInt8, (d.w6 >>> 16).toUInt8, (d.w6 >>> 24).toUInt8,
       d.w7.toUInt8, (d.w7 >>> 8).toUInt8, (d.w7 >>> 16).toUInt8, (d.w7 >>> 24).toUInt8] := by
  rw [← digestToBytes_eq]
  unfold digestToBytes pushDigest
  simp only [pushU32W_bytes, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem byteArray_getBang_of_toList (b : ByteArray) (i : Nat) (x : UInt8)
    (h : b.data.toList[i]? = some x) : b.get! i = x := by
  have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < b.data.size := by simpa using hlt
  change b.data[i]! = x
  rw [getElem!_pos b.data i hi]
  exact heq

/-- `OuterCompact.digestWords` on `d.toBytes` extracts the exact eight `UInt32` limbs of `d`. -/
theorem digestWords_toBytes (d : Digest) :
    digestWords d.toBytes =
      [d.w0.toNat, d.w1.toNat, d.w2.toNat, d.w3.toNat,
       d.w4.toNat, d.w5.toNat, d.w6.toNat, d.w7.toNat] := by
  have htl := digest_toBytes_toList d
  have gb : ∀ (i : Nat) (x : UInt8),
      ([d.w0.toUInt8, (d.w0 >>> 8).toUInt8, (d.w0 >>> 16).toUInt8, (d.w0 >>> 24).toUInt8,
        d.w1.toUInt8, (d.w1 >>> 8).toUInt8, (d.w1 >>> 16).toUInt8, (d.w1 >>> 24).toUInt8,
        d.w2.toUInt8, (d.w2 >>> 8).toUInt8, (d.w2 >>> 16).toUInt8, (d.w2 >>> 24).toUInt8,
        d.w3.toUInt8, (d.w3 >>> 8).toUInt8, (d.w3 >>> 16).toUInt8, (d.w3 >>> 24).toUInt8,
        d.w4.toUInt8, (d.w4 >>> 8).toUInt8, (d.w4 >>> 16).toUInt8, (d.w4 >>> 24).toUInt8,
        d.w5.toUInt8, (d.w5 >>> 8).toUInt8, (d.w5 >>> 16).toUInt8, (d.w5 >>> 24).toUInt8,
        d.w6.toUInt8, (d.w6 >>> 8).toUInt8, (d.w6 >>> 16).toUInt8, (d.w6 >>> 24).toUInt8,
        d.w7.toUInt8, (d.w7 >>> 8).toUInt8, (d.w7 >>> 16).toUInt8, (d.w7 >>> 24).toUInt8][i]? = some x) →
      d.toBytes.get! i = x := fun i x hx => byteArray_getBang_of_toList d.toBytes i x (htl.symm ▸ hx)
  unfold digestWords
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  simp only [gb 0 _ rfl, gb 1 _ rfl, gb 2 _ rfl, gb 3 _ rfl,
    gb 4 _ rfl, gb 5 _ rfl, gb 6 _ rfl, gb 7 _ rfl,
    gb 8 _ rfl, gb 9 _ rfl, gb 10 _ rfl, gb 11 _ rfl,
    gb 12 _ rfl, gb 13 _ rfl, gb 14 _ rfl, gb 15 _ rfl,
    gb 16 _ rfl, gb 17 _ rfl, gb 18 _ rfl, gb 19 _ rfl,
    gb 20 _ rfl, gb 21 _ rfl, gb 22 _ rfl, gb 23 _ rfl,
    gb 24 _ rfl, gb 25 _ rfl, gb 26 _ rfl, gb 27 _ rfl,
    gb 28 _ rfl, gb 29 _ rfl, gb 30 _ rfl, gb 31 _ rfl]
  simp only [u32_littleEndian_reconstruct]

private theorem pushDigest_eq_append (buf : ByteArray) (d : Digest) :
    pushDigest buf d = buf ++ d.toBytes := by
  apply byteArray_ext_toList
  rw [byteArray_append_toList, digest_toBytes_toList]
  unfold pushDigest
  simp only [pushU32W_bytes, List.append_assoc, List.cons_append, List.nil_append]

private theorem emptyWithCapacity_eq_empty (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

private theorem pushSingleClaim18_eq (w0 w1 : UInt32) (d0 d1 : Digest) :
    pushSingleClaim18 w0 w1 d0 d1 =
      serializeSingleClaimWords ([w0.toNat, w1.toNat] ++ digestWords d0.toBytes ++ digestWords d1.toBytes) := by
  rw [digestWords_toBytes, digestWords_toBytes, serializeSingleClaimWords_eq_foldl]
  unfold pushSingleClaim18 pushDigestAsU64Words
  dsimp only
  simp only [emptyWithCapacity_eq_empty, pushU32AsU64_eq_append, byteArray_empty_append,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.foldl_cons, List.foldl_nil]
  rfl

private theorem pushU64W32_of_u64 (buf : ByteArray) (w : UInt64) :
    pushU64W32 buf w.toUInt32 (w >>> 32).toUInt32 = Cryptix.CertiBlake2b.pushWord64 buf w := by
  apply byteArray_ext_toList
  unfold pushU64W32 Cryptix.CertiBlake2b.pushWord64
  simp only [pushU32W_bytes, byteArray_push_toList, List.append_assoc, List.cons_append,
    List.nil_append]
  have hlt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hlo : w.toUInt32.toNat = w.toNat % 2 ^ 32 := by simp [UInt64.toNat_toUInt32]
  have hhi : (w >>> 32).toUInt32.toNat = w.toNat / 2 ^ 32 := by
    simp [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have b0 : w.toUInt32.toUInt8 = w.toUInt8 := by
    apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, hlo]; omega
  have b1 : (w.toUInt32 >>> 8).toUInt8 = (w >>> 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte1, hlo, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have b2 : (w.toUInt32 >>> 16).toUInt8 = (w >>> 16).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte2, hlo, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have b3 : (w.toUInt32 >>> 24).toUInt8 = (w >>> 24).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte3, hlo, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have b4 : (w >>> 32).toUInt32.toUInt8 = (w >>> 32).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have b5 : ((w >>> 32).toUInt32 >>> 8).toUInt8 = (w >>> 40).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte1, hhi, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have b6 : ((w >>> 32).toUInt32 >>> 16).toUInt8 = (w >>> 48).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte2, hhi, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have b7 : ((w >>> 32).toUInt32 >>> 24).toUInt8 = (w >>> 56).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [u32_byte3, hhi, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  simp only [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem pushWord64_eq_append (buf : ByteArray) (w : UInt64) :
    Cryptix.CertiBlake2b.pushWord64 buf w =
      buf ++ Cryptix.CertiBlake2b.pushWord64 ByteArray.empty w := by
  apply byteArray_ext_toList
  rw [byteArray_append_toList]
  unfold Cryptix.CertiBlake2b.pushWord64
  simp only [byteArray_push_toList, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem pushDigest64W32_eq_append (buf : ByteArray) (d : Cryptix.CertiBlake2b.Digest64) :
    pushDigest64W32 buf d = buf ++ d.toBytes := by
  unfold pushDigest64W32 Cryptix.CertiBlake2b.Digest64.toBytes
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil, emptyWithCapacity_eq_empty, pushU64W32_of_u64]
  apply byteArray_ext_toList
  rw [byteArray_append_toList]
  simp only [Cryptix.CertiBlake2b.pushWord64, byteArray_push_toList, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

private theorem pushU64W32_pair_eq (buf : ByteArray) (a b : UInt32) :
    pushU64W32 buf a b = pushU32W (pushU32W buf a) b := rfl

private theorem digest64_toBytes_split (d : Cryptix.CertiBlake2b.Digest64) :
    ∃ tail : ByteArray, d.toBytes = (digest64First32 d).toBytes ++ tail := by
  let p := Cryptix.CertiBlake2b.pushWord64
  refine ⟨p (p (p (p ByteArray.empty d.w4) d.w5) d.w6) d.w7, ?_⟩
  have h1 : (digest64First32 d).toBytes =
      p (p (p (p ByteArray.empty d.w0) d.w1) d.w2) d.w3 := by
    rw [← digestToBytes_eq]
    unfold digestToBytes pushDigest digest64First32
    dsimp only
    simp only [emptyWithCapacity_eq_empty, ← pushU64W32_pair_eq, pushU64W32_of_u64, p]
  rw [h1]
  unfold Cryptix.CertiBlake2b.Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, emptyWithCapacity_eq_empty]
  change p (p (p (p (p (p (p (p ByteArray.empty d.w0) d.w1) d.w2) d.w3) d.w4) d.w5) d.w6) d.w7 =
    p (p (p (p ByteArray.empty d.w0) d.w1) d.w2) d.w3 ++
      p (p (p (p ByteArray.empty d.w4) d.w5) d.w6) d.w7
  apply byteArray_ext_toList
  let chunk (w : UInt64) : List UInt8 := (p ByteArray.empty w).data.toList
  have hp : ∀ b w, (p b w).data.toList = b.data.toList ++ chunk w := by
    intro b w
    rw [← byteArray_append_toList, ← pushWord64_eq_append]
  have hempty : ByteArray.empty.data.toList = [] := rfl
  rw [byteArray_append_toList,
      hp _ d.w7, hp _ d.w6, hp _ d.w5, hp _ d.w4,
      hp _ d.w3, hp _ d.w2, hp _ d.w1, hp _ d.w0,
      hp _ d.w7, hp _ d.w6, hp _ d.w5, hp _ d.w4]
  simp only [hempty, List.nil_append, List.append_assoc]

private theorem byteArray_getBang_append_left (a b : ByteArray) (k : Nat) (hk : k < a.data.size) :
    (a ++ b).get! k = a.get! k := by
  have hlt : k < (a.data ++ b.data).size := by rw [Array.size_append]; omega
  change (a ++ b).data[k]! = a.data[k]!
  rw [ByteArray.data_append, getElem!_pos (a.data ++ b.data) k hlt, getElem!_pos a.data k hk]
  exact Array.getElem_append_left hk

/-- `OuterCompact.digestWords` on a 64-byte `Digest64`'s `toBytes` equals `digestWords` on its
first-32-byte `digest64First32` projection (matching `B2M16::pack_digest`). -/
theorem digestWords_digest64_eq (d : Cryptix.CertiBlake2b.Digest64) :
    digestWords d.toBytes = digestWords (digest64First32 d).toBytes := by
  obtain ⟨tail, hsplit⟩ := digest64_toBytes_split d
  have hsz : (digest64First32 d).toBytes.data.size = 32 := by
    rw [← Array.length_toList, digest_toBytes_toList]; rfl
  have hget : ∀ k, k < 32 → d.toBytes.get! k = (digest64First32 d).toBytes.get! k := by
    intro k hk
    rw [hsplit]
    exact byteArray_getBang_append_left _ tail k (by omega)
  unfold digestWords
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [h4]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [hget (4 * i + 0) (by omega), hget (4 * i + 1) (by omega),
      hget (4 * i + 2) (by omega), hget (4 * i + 3) (by omega)]

/-- Exact equality of the grounded 144-byte `ep1Allowed32` against `ep1Allowed`. -/
theorem ep1Allowed32_eq : ep1Allowed32 = ep1Allowed := by
  unfold ep1Allowed32 ep1Allowed ep1AllowedOf pinnedIxvmCEntry pinnedAggrCEntry
  dsimp only
  simp only [emptyWithCapacity_eq_empty, pushDigest64W32_eq_append, pushU64W32_eq_append,
    byteArray_empty_append]
  rfl

/-- Exact equality of grounded `ep1Statement32` against `ep1Statement`. -/
theorem ep1Statement32_eq (claimBytes : ByteArray) :
    ep1Statement32 claimBytes = ep1Statement claimBytes := by
  unfold ep1Statement32 ep1Statement ep1StatementWith pinnedAggrCEntry
  dsimp only
  rw [pushSingleClaim18_eq, ep1Allowed32_eq, ← digestWords_digest64_eq, ← digestWords_digest64_eq]
  rfl

/-- Exact equality of grounded `ep1OuterClaims32` against `ep1OuterClaims`. -/
theorem ep1OuterClaims32_eq (claimBytes : ByteArray) :
    ep1OuterClaims32 claimBytes = ep1OuterClaims claimBytes := by
  unfold ep1OuterClaims32 ep1OuterClaims pinnedRecursionEntry
  dsimp only
  rw [pushSingleClaim18_eq, ep1Statement32_eq, blake3KeyDigest32_eq]
  rfl

private theorem pushCompressWrapDomain32_eq :
    pushCompressWrapDomain32 ByteArray.empty = compressWrapStatementDomain := by
  decide

private theorem cwDigest32_eq (vkDig stmtDig : Digest) :
    (cwDigest32 vkDig stmtDig).toBytes =
      Cryptix.CertiFRI.P3.blake3 (compressWrapStatementDomain ++ vkDig.toBytes ++ stmtDig.toBytes) := by
  unfold cwDigest32
  dsimp only
  rw [emptyWithCapacity_eq_empty, pushCompressWrapDomain32_eq,
    pushDigest_eq_append, pushDigest_eq_append, blake3KeyDigest32_eq]
  rfl

private theorem compressWrapStatementArgs_digests (vkDig stmtDig : Digest) :
    compressWrapStatementArgs vkDig.toBytes stmtDig.toBytes =
      [0, 0, 0, 0, 0, 0, 0, 0,
       (cwDigest32 vkDig stmtDig).w0.toNat, (cwDigest32 vkDig stmtDig).w1.toNat,
       (cwDigest32 vkDig stmtDig).w2.toNat, (cwDigest32 vkDig stmtDig).w3.toNat,
       (cwDigest32 vkDig stmtDig).w4.toNat, (cwDigest32 vkDig stmtDig).w5.toNat,
       (cwDigest32 vkDig stmtDig).w6.toNat, (cwDigest32 vkDig stmtDig).w7.toNat] := by
  unfold compressWrapStatementArgs
  dsimp only
  rw [← cwDigest32_eq, digestWords_toBytes]
  rfl

private theorem pushTiling2Hop1Claims32_eq (cw1 : Digest) :
    pushTiling2Hop1Claims32 cw1 =
      serializeSingleClaimWords
        ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          cw1.w0.toNat, cw1.w1.toNat, cw1.w2.toNat, cw1.w3.toNat,
          cw1.w4.toNat, cw1.w5.toNat, cw1.w6.toNat, cw1.w7.toNat]) := by
  rw [serializeSingleClaimWords_eq_foldl]
  unfold pushTiling2Hop1Claims32 pushZeroU64x8 pushDigestAsU64Words
  dsimp only
  simp only [emptyWithCapacity_eq_empty, pushU32AsU64_eq_append, pushU64W32_eq_append,
    byteArray_empty_append, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  rfl

private theorem array_foldl_toList_u64 (row : Array Nat) (init : ByteArray) :
    row.foldl (fun a w => a ++ u64leBytes w) init =
      row.toList.foldl (fun a w => a ++ u64leBytes w) init := by
  rw [← Array.foldl_toList]

private theorem pushTiling2ChunkedClaims32_eq (cw : Digest) :
    pushTiling2ChunkedClaims32 cw =
      serializeMultiClaimWords #[
        #[17179869185, 0, 0, 0, 0, 0, 0, 0, 0, 0, cw.w0.toNat, cw.w1.toNat],
        #[34359738369, 0, cw.w2.toNat, cw.w3.toNat, cw.w4.toNat, cw.w5.toNat, cw.w6.toNat, cw.w7.toNat,
          0, 0, 0, 0]] := by
  rw [serializeMultiClaimWords_eq_foldl, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, array_foldl_toList_u64, List.size_toArray]
  unfold pushTiling2ChunkedClaims32 pushZeroU64x8
  dsimp only
  simp only [emptyWithCapacity_eq_empty, pushU32AsU64_eq_append, pushU64W32_eq_append,
    byteArray_empty_append]
  have h1 : (1 : UInt32).toNat + (4 : UInt32).toNat * 2 ^ 32 = 17179869185 := by decide
  have h2 : (1 : UInt32).toNat + (8 : UInt32).toNat * 2 ^ 32 = 34359738369 := by decide
  rw [h1, h2]
  rfl

private theorem pushZeroU64x8_eq (buf : ByteArray) :
    pushZeroU64x8 buf =
      buf ++ u64leBytes 0 ++ u64leBytes 0 ++ u64leBytes 0 ++ u64leBytes 0 ++
        u64leBytes 0 ++ u64leBytes 0 ++ u64leBytes 0 ++ u64leBytes 0 := by
  unfold pushZeroU64x8
  dsimp only
  simp only [pushU64W32_eq_append]
  rfl

private theorem pushDigestAsU64Words_eq (buf : ByteArray) (d : Digest) :
    pushDigestAsU64Words buf d =
      buf ++ u64leBytes d.w0.toNat ++ u64leBytes d.w1.toNat ++ u64leBytes d.w2.toNat ++
        u64leBytes d.w3.toNat ++ u64leBytes d.w4.toNat ++ u64leBytes d.w5.toNat ++
        u64leBytes d.w6.toNat ++ u64leBytes d.w7.toNat := by
  unfold pushDigestAsU64Words
  dsimp only
  simp only [pushU32AsU64_eq_append]

private theorem pushTiling2TerminalClaims32_eq (cw4 : Digest) :
    pushTiling2TerminalClaims32 cw4 =
      serializeMultiClaimWords #[
        #[1, 0, 0, 0, 0, 0, 0, 0, 0,
          cw4.w0.toNat, cw4.w1.toNat, cw4.w2.toNat, cw4.w3.toNat,
          cw4.w4.toNat, cw4.w5.toNat, cw4.w6.toNat, cw4.w7.toNat,
          0, 0, 0]] := by
  rw [serializeMultiClaimWords_eq_foldl, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, array_foldl_toList_u64, List.size_toArray]
  unfold pushTiling2TerminalClaims32
  dsimp only
  simp only [emptyWithCapacity_eq_empty, pushU32AsU64_eq_append, pushZeroU64x8_eq,
    pushDigestAsU64Words_eq, pushU64W32_eq_append, byteArray_empty_append]
  rfl

private theorem digest_toBytes_size32 (d : Digest) : d.toBytes.size = 32 := by
  have h := congrArg List.length (digest_toBytes_toList d)
  rw [Array.length_toList] at h
  exact h

private theorem tiling2EncodeClaims_chunked_eq (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2ChunkedSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[
        #[17179869185, 0, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1],
        #[34359738369, 0, w2, w3, w4, w5, w6, w7, 0, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2ChunkedSpec outerBounds
  dsimp only
  have hsplits :
      splitChunksAux (12 - 2)
        ([0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7].length + 1)
        [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      [[0, 0, 0, 0, 0, 0, 0, 0, w0, w1], [w2, w3, w4, w5, w6, w7]] := by
    simp [splitChunksAux]
  rw [hsplits]
  have hcheck :
      (#[#[17179869185, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         #[34359738369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : Array (Array Nat)).isEmpty = false := rfl
  have hdups : ([17179869185, 34359738369] : List Nat).eraseDups.length = 2 := by
    simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  simp [hcheck, hdups]

private theorem tiling2EncodeClaims_terminal_eq (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) :
    tiling2EncodeClaims ep1Tiling2TerminalSpec
      [0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7] =
      some #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, w0, w1, w2, w3, w4, w5, w6, w7, 0, 0, 0]] := by
  unfold tiling2EncodeClaims ep1Tiling2TerminalSpec
  simp

private theorem chunkedSpec_wordsCanonical :
    (ep1Tiling2ChunkedSpec.requestTemplate.all fun row =>
      row.all fun w => decide (w < Goldilocks.order)) = true := by
  unfold ep1Tiling2ChunkedSpec
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  rw [Array.all_eq_true]
  intro i hi
  rw [Array.all_eq_true]
  intro j hj
  have h1 : 17179869185 < Goldilocks.order := by rw [hord]; omega
  have h2 : 34359738369 < Goldilocks.order := by rw [hord]; omega
  have h0 : 0 < Goldilocks.order := by rw [hord]; omega
  match i, hi with
  | 0, _ =>
    match j, hj with
    | 0, _ => exact decide_eq_true h1
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      exact decide_eq_true h0
  | 1, _ =>
    match j, hj with
    | 0, _ => exact decide_eq_true h2
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      exact decide_eq_true h0

/-- The 4-hop reference specification `ep1Tiling2OuterClaims?` succeeds for every `claimBytes` and
returns `some (ep1Tiling2OuterClaims32 claimBytes)`. -/
theorem ep1Tiling2OuterClaims?_eq_some (claimBytes : ByteArray) :
    ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims32 claimBytes) := by
  unfold ep1Tiling2OuterClaims? ep1Tiling2OuterClaims32 tiling2ExpectedArgs
  have hszA : pinnedAggrCVkDigest.toBytes.size = 32 := digest_toBytes_size32 _
  have hszS : (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)).size = 32 :=
    digest_toBytes_size32 _
  have hpins : (ep1Tiling2HopPins.all fun p => p.vkDigest.size == 32) = true := by
    simp [ep1Tiling2HopPins, digest_toBytes_size32]
  simp only [hszA, hszS, hpins, bne_self_eq_false, Bool.or_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  -- Rewrite the statement digest to match the grounded `blake3KeyDigest32 (ep1Statement32 claimBytes)`.
  have hstmt : Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes) =
      (blake3KeyDigest32 (ep1Statement32 claimBytes)).toBytes := by
    rw [ep1Statement32_eq, blake3KeyDigest32_eq]; rfl
  rw [hstmt]
  generalize blake3KeyDigest32 (ep1Statement32 claimBytes) = stmtDig
  -- Unfold `chainHopStatementsChecked` over the 3 constant hop pins.
  unfold chainHopStatementsChecked ep1Tiling2HopPins
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Option.bind, pure]
  -- Hop 1: wide CompressWrap
  rw [compressWrapStatementArgs_digests pinnedAggrCVkDigest stmtDig]
  have hord1 : (decide (Goldilocks.order ≤ 1) || decide (Goldilocks.order ≤ 0)) = false := by
    have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
    simp [hord]
  simp only [hord1, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  rw [← pushTiling2Hop1Claims32_eq]
  have hd1 : Cryptix.CertiFRI.P3.blake3 (pushTiling2Hop1Claims32 (cwDigest32 pinnedAggrCVkDigest stmtDig)) =
      (blake3KeyDigest32 (pushTiling2Hop1Claims32 (cwDigest32 pinnedAggrCVkDigest stmtDig))).toBytes := by
    rw [blake3KeyDigest32_eq]; rfl
  rw [hd1]
  generalize blake3KeyDigest32 (pushTiling2Hop1Claims32 (cwDigest32 pinnedAggrCVkDigest stmtDig)) = d1
  -- Hop 2: chunked tiling2 (`shardWidth = 12`)
  rw [compressWrapStatementArgs_digests pinnedTiling2Hop1VkDigest d1]
  have hchunkOk : ep1Tiling2ChunkedSpec.requestTemplate.isEmpty = false := rfl
  have hchunkW0 : (ep1Tiling2ChunkedSpec.requestTemplate.getD 0 #[]).getD 0 0 = 17179869185 := rfl
  have hchunkW1 : (ep1Tiling2ChunkedSpec.requestTemplate.getD 0 #[]).getD 1 0 = 0 := rfl
  simp only [hchunkOk, chunkedSpec_wordsCanonical, hchunkW0, hchunkW1,
    Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [tiling2EncodeClaims_chunked_eq]
  simp only [Option.map_some]
  rw [← pushTiling2ChunkedClaims32_eq]
  have hd2 : Cryptix.CertiFRI.P3.blake3 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop1VkDigest d1)) =
      (blake3KeyDigest32 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop1VkDigest d1))).toBytes := by
    rw [blake3KeyDigest32_eq]; rfl
  rw [hd2]
  generalize blake3KeyDigest32 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop1VkDigest d1)) = d2
  -- Hop 3: chunked tiling2 (`shardWidth = 12`)
  rw [compressWrapStatementArgs_digests pinnedTiling2Hop2VkDigest d2]
  rw [tiling2EncodeClaims_chunked_eq]
  simp only [Option.map_some]
  rw [← pushTiling2ChunkedClaims32_eq]
  have hd3 : Cryptix.CertiFRI.P3.blake3 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop2VkDigest d2)) =
      (blake3KeyDigest32 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop2VkDigest d2))).toBytes := by
    rw [blake3KeyDigest32_eq]; rfl
  rw [hd3]
  generalize blake3KeyDigest32 (pushTiling2ChunkedClaims32 (cwDigest32 pinnedTiling2Hop2VkDigest d2)) = d3
  -- Hop 4 (terminal): width-20 single row
  rw [compressWrapStatementArgs_digests pinnedTiling2Hop3VkDigest d3]
  rw [tiling2EncodeClaims_terminal_eq]
  simp only [Option.some.injEq]
  generalize cwDigest32 pinnedTiling2Hop3VkDigest d3 = cw4
  exact (pushTiling2TerminalClaims32_eq cw4).symm

/-- Exact equality of grounded `ep1Tiling2OuterClaims32` against `ep1Tiling2OuterClaims`. -/
theorem ep1Tiling2OuterClaims32_eq (claimBytes : ByteArray) :
    ep1Tiling2OuterClaims32 claimBytes = ep1Tiling2OuterClaims claimBytes := by
  unfold ep1Tiling2OuterClaims
  rw [ep1Tiling2OuterClaims?_eq_some]
  simp only [Option.getD_some]

/-- `digestBytes d` is always exactly 32 bytes. -/
theorem digestBytes_size (d : Digest) : (digestBytes d).size = 32 := by
  change (d.toBytes).data.toList.length = 32
  rw [digest_toBytes_toList]; rfl

/-- The pinned `ixvm-c` verifying-key digest serializes to exactly 32 bytes. -/
theorem pinnedIxvmCVkDigest_size : pinnedIxvmCVkDigest.toBytes.size = 32 :=
  digestBytes_size pinnedIxvmCVkDigest

/-- The pinned `aggregation-c` verifying-key digest serializes to exactly 32 bytes. -/
theorem pinnedAggrCVkDigest_size : pinnedAggrCVkDigest.toBytes.size = 32 :=
  digestBytes_size pinnedAggrCVkDigest

/-- The pinned `ixvm-c` and `aggregation-c` verifying-key digests are distinct. -/
theorem pinnedIxvmCVkDigest_ne_pinnedAggrCVkDigest :
    pinnedIxvmCVkDigest ≠ pinnedAggrCVkDigest := by
  decide

/-- `u64leBytes n` is always exactly 8 bytes. -/
theorem u64leBytes_size (n : Nat) : (u64leBytes n).size = 8 := by
  change (u64leBytes n).data.toList.length = 8
  simp [u64leBytes]

/-- `ep1Allowed` is always exactly 144 bytes. -/
theorem ep1Allowed_size : ep1Allowed.size = 144 := by
  unfold ep1Allowed ep1AllowedOf
  simp only [ByteArray.size_append, Cryptix.CertiBlake2b.Digest64.toBytes_size, u64leBytes_size]

private theorem foldl_append_u64le_size (init : ByteArray) (ws : List Nat) :
    (ws.foldl (fun acc w => acc ++ u64leBytes w) init).size = init.size + 8 * ws.length := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih, ByteArray.size_append, u64leBytes_size, List.length_cons]
    omega

/-- `ep1StatementWith` always emits exactly `160` bytes (`20` little-endian `u64` words). -/
theorem ep1StatementWith_size (h : ByteArray → ByteArray) (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) :
    (ep1StatementWith h allowed aggrIdx claimBytes).size = 160 := by
  unfold ep1StatementWith
  rw [serializeSingleClaimWords_eq_foldl, foldl_append_u64le_size,
    ByteArray.size_append, u64leBytes_size, u64leBytes_size]
  have hlen : ([1, aggrIdx] ++ digestWords (h allowed) ++ digestWords (h claimBytes)).length = 18 := by
    simp [digestWords]
  rw [hlen]

/-- `ep1Statement` always emits exactly `160` bytes. -/
theorem ep1Statement_size (claimBytes : ByteArray) : (ep1Statement claimBytes).size = 160 :=
  ep1StatementWith_size (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed pinnedAggrCEntry claimBytes

/-- `ep1OuterClaims` always emits exactly `160` bytes. -/
theorem ep1OuterClaims_size (claimBytes : ByteArray) : (ep1OuterClaims claimBytes).size = 160 := by
  unfold ep1OuterClaims
  rw [serializeSingleClaimWords_eq_foldl, foldl_append_u64le_size,
    ByteArray.size_append, u64leBytes_size, u64leBytes_size]
  have hlen : ([1, pinnedRecursionEntry] ++ digestWords pinnedAggrCVkDigest.toBytes ++
      digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))).length = 18 := by
    simp [digestWords]
  rw [hlen]

/-- Existential unpacking of `ep1Tiling2OuterClaims` into `tiling2ExpectedArgs` and
`tiling2EncodeClaims`. -/
theorem ep1Tiling2OuterClaims_spec (claimBytes : ByteArray) :
    ∃ args rows,
      tiling2ExpectedArgs true ep1Tiling2HopPins
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = some args ∧
      tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows ∧
      ep1Tiling2OuterClaims claimBytes = serializeMultiClaimWords rows := by
  have h := ep1Tiling2OuterClaims?_eq_some claimBytes
  rw [ep1Tiling2OuterClaims32_eq] at h
  change Option.bind
      (tiling2ExpectedArgs true ep1Tiling2HopPins (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)))
      (fun args => Option.bind (tiling2EncodeClaims ep1Tiling2TerminalSpec args)
        (fun rows => some (serializeMultiClaimWords rows))) =
      some (ep1Tiling2OuterClaims claimBytes) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨args, hargs, h2⟩ := h
  rw [Option.bind_eq_some_iff] at h2
  obtain ⟨rows, henc, h3⟩ := h2
  exact ⟨args, rows, hargs, henc, (Option.some.inj h3).symm⟩

end Proofs

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.digestWords_toBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestWords_toBytes

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Allowed32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Allowed32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Tiling2OuterClaims?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims?_eq_some

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Tiling2OuterClaims32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims32_eq

end Ix.Cert.MultiStark.Ep1Claim

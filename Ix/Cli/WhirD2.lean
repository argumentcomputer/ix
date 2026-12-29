module
public import Ix.Cert.Whir.EnvelopeV2
public import Ix.Cli.FormalKeys
public import Ix.Cli.PureStarkVerifier
public import Ix.Cli.Options

/-! # Option D2 (`WHIR-in-WHIR`) CLI Helpers (`Ix.Cli.WhirD2`)

Dedicated `module`-compatible CLI helper layer bridging `ix compress` (`Ix.Cli.CompressCmd`)
and pure-Lean zero-FFI `ix verify` (`Ix.Cli.VerifyCmd`) to `Ix.Cert.Whir.EnvelopeV2` and
`PureStarkVerifier.V7Backend.verifyWhirV2Envelope`:

1. **Pinned `aggregation-v7{,-a,-c}-vk64` Extraction (`pinnedAggrV7Vk64OfKey`):**
   Validates dense layout-8 `.vk` bytes against `tools/formal-aiur.keys`, extracts the canonical
   64-byte `*-vk64` header digest (`vkBytes.extract 6 70` — NOT raw `.vk` `B2M16`!), and asserts
   membership in the 3 frozen `Ix.Cert.Whir.PinnedAggrV7Program` pins.
2. **Option D2 `CompressPlan` (`resolveCompressPlan`):**
   Maps CLI `--mode stark|stark-zk`, `--profile compact|balanced|fast`, and shard count `S`
   to the exact locked `(zk, Hop4Preset, Hop3Tier, qpow, < 512,000 B trans / < 560,000 B ZK)` Option D2 plan.
3. **Pure-Lean Zero-FFI `verifyBoundWhirV2Cli`:**
   Dispatches `F9 04` / `F9 05` `WhirEnvelopeHeaderV2` (`envelopeVersion == 2`) directly to
   `PureStarkVerifier.verifyCertiWhirV2Envelope` without requiring `--diagnostic-pcs-only`,
   while keeping `v1` stubs, oversized (`>= 512,000 B` trans / `>= 560,000 B` ZK), unpinned-VK,
   tampered, and unlinked envelopes strictly fail-closed!
-/

public section

namespace Ix.Cli.WhirD2

open Ix.Cert.Whir
open Ix.Cli.Options
open Ix.Crypto.Blake2b512 (Digest64)

/-- Resolved Option D2 / Path I (`WHIR-in-WHIR`, `< 512,000 B` trans / `< 560,000 B` ZK)
compression plan for `ix compress`. -/
structure CompressPlan where
  zk : Bool
  preset : Hop4Preset
  hop3Tier : Hop3Tier
  logN : Nat := whirProdLogN
  numCols : Nat := whirProdNumCols
  viaM24Bridge : Bool := false
  queryPowBits : Nat
  maxEnvelopeBytes : Nat := whirMaxEnvelopeBytes
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Map CLI `CompressProfile` to locked Option D2 `Hop4Preset`:
- `.balanced` → `.cdhz25` (`CDHZ25` 128-bit PQ QROM, `qpow = 34` ZK / `28` `m=23` trans / `32` `m=24` trans)
- `.compact` | `.fast` → `.v7J` (`v7-J` dyadic Johnson, `qpow = 32` ZK / `28` `m=23` trans / `32` `m=24` trans). -/
def presetOfProfile : CompressProfile → Hop4Preset
  | .balanced => .cdhz25
  | .compact | .fast => .v7J

/-- Resolve an Option A (`m_4 = 23`) / Path I compression plan from `(zk, profile, shardCount)`:
- `S = 1`: direct 1-hop `Hop 3(m=24, b0=8) -> Hop 4(m=23, viaM24Bridge=false)`
  (`~525.9/527.5 KiB < 560,000 B` ZK, `~449.2/460.3 KiB < 512,000 B` trans)
- `S = 2..8`:
  - `zk = true` (`F9 05`): `Hop 3 -> Hop 4a(m=24 trans) -> Hop 4b(m=23 ZK, viaM24Bridge=true)` (`< 560,000 B`)
  - `zk = false` (`F9 04`): `Hop 3 -> Hop 4(m=24 trans, qpow=32, viaM24Bridge=false)` (`482.9/491.5 KiB < 512,000 B`).
Fails closed if `shardCount == 0` or `shardCount > 8` (callers must shrink via `Shape 1` first). -/
def resolveCompressPlan (zk : Bool) (profile : CompressProfile) (shardCount : Nat := 8) :
    Except String CompressPlan := do
  let some tier := Hop3Tier.forShardCount? shardCount
    | throw s!"Option D2 Hop 3 supports 1..{whirHop3MaxShards} shards directly (got {shardCount}); \
        reduce via aggregation-v7 Shape 1 before Hop 3 compression"
  let preset := presetOfProfile profile
  let needsBridge := tier != .s1
  let logN := if zk || !needsBridge then whirProdLogN else whirProdM24LogN
  let qpow :=
    if !zk && needsBridge then whirProdM24TransQueryPowBits
    else preset.expectedProdQueryPowBits zk
  pure {
    zk
    preset
    hop3Tier := tier
    logN
    numCols := whirProdNumCols
    viaM24Bridge := zk && needsBridge
    queryPowBits := qpow
    maxEnvelopeBytes := whirMaxEnvelopeBytesForMode zk
  }

/-- Human-readable one-line summary of an Option A / Path I `CompressPlan`. -/
def CompressPlan.describe (plan : CompressPlan) : String :=
  let modeTag := if plan.zk then "F9 05 (v7-whir-128-zk, ZOOK MSB ZK, 64 B salts)"
                 else "F9 04 (v7-whir-128, transparent)"
  let bridgeTag := if plan.viaM24Bridge then ", viaM24Bridge=true (Hop4a m=24 -> Hop4b m=23)" else ""
  s!"Option D2 WHIR-in-WHIR v2: {modeTag}, preset={plan.preset.name}, \
    hop3Tier={plan.hop3Tier.name} (S≤{plan.hop3Tier.maxShards}, m={plan.hop3Tier.logNumRows}), \
    hop4=(m={plan.logN}, C={plan.numCols}, qpow={plan.queryPowBits}{bridgeTag}), cap<{plan.maxEnvelopeBytes} B"

/-- Validate dense layout-8 `aggregation-v7*` verifying-key bytes against `tools/formal-aiur.keys`
and extract the canonical 64-byte `*-vk64` header digest (`vkBytes[6..70)`), confirming it matches
the frozen `PinnedAggrV7Program` table in `Ix.Cert.Whir.EnvelopeV2`. -/
def pinnedAggrV7Vk64OfKey (vkBytes : ByteArray) (program : String) : IO Digest64 := do
  let _ ← FormalKeys.checkAggregationV7Vk vkBytes program
  let hdrVk64Bytes := vkBytes.extract 6 70
  let some vk64 := Digest64.ofBytes? hdrVk64Bytes
    | throw (IO.userError s!"{program} verifying key header vk_digest_64 is truncated")
  unless isPinnedAggrV7Vk64 vk64 do
    throw (IO.userError s!"{program} verifying key vk_digest_64 {vk64.toHex} is not in the \
      frozen Option D2 pinned aggregation-v7 / aggregation-v7-a / aggregation-v7-c set")
  return vk64

/-- Format a verified `WhirEnvelopeHeaderV2` acceptance banner (pure-Lean zero-FFI). -/
def formatVerifiedBanner (label : String) (hdr : WhirEnvelopeHeaderV2)
    (envelopeBytes : Nat) (claimCommit : Address) : String :=
  let modeLabel := if hdr.zk then "v7-whir-128-zk (F9 05, ZOOK MSB ZK)"
                   else "v7-whir-128 (F9 04, transparent)"
  let cap := whirMaxEnvelopeBytesForMode hdr.zk
  let prevVk := hdr.effectivePrevVkDigest64
  let bridgeNote := if hdr.viaM24Bridge then ", viaM24Bridge=1" else ""
  s!"ok: pure-Lean Option D2 CertiWHIR v2 {modeLabel} proof {label} ({envelopeBytes} B < {cap} B, \
    preset={hdr.preset.name}, m={hdr.logN}, hop3Tier={hdr.hop3Tier.name}{bridgeNote}, qpow={hdr.queryPowBits}, \
    prevVk64={prevVk.toHex.take 16}..) verifies claim {claimCommit}"

/-- Pure-Lean zero-FFI verification of a `WhirEnvelopeHeaderV2` (`F9 04` / `F9 05`,
`envelopeVersion == 2`) against a pinned `aggregation-v7*` verifying key and canonical
`claimsBytes`. Fails closed on any header/cap/VK/claim/inner-framing/AIR error via the live
compiled `Cryptix.CertiWHIR.WhirVerTables` production verifier. -/
def verifyBoundWhirV2WithKey (aggrVkBytes : ByteArray) (aggrProgram : String)
    (claimsBytes envelope : ByteArray)
    (backend? : Option PureStarkVerifier.V7Backend) : IO WhirEnvelopeHeaderV2 := do
  let vk64 ← pinnedAggrV7Vk64OfKey aggrVkBytes aggrProgram
  PureStarkVerifier.verifyCertiWhirV2Envelope vk64.toBytes claimsBytes envelope backend?

end Ix.Cli.WhirD2
end

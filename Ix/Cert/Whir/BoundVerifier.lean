import Ix.Cert.Whir.EnvelopeV2
import Ix.Cert.Whir.EnvelopeV2Pins
import Ix.Cert.MultiStark.V7PureVerifier
import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.Hop4Air
import Cryptix.CertiFRI.P3.V7Transcript

/-! # Pure-Lean Option D2 (`WHIR-in-WHIR`) Bound `CertiWHIR` Verifier (`Ix.Cert.Whir.BoundVerifier`)

Mathlib-free, zero-FFI pure-Lean Option D2 / Option A (`m_4 = 23`, `< 512,000 B` Transparent /
`< 560,000 B` ZK) bound verifier connecting:
1. `Ix.Cert.Whir.EnvelopeV2` (`141 B` `WhirEnvelopeHeaderV2`, strict mode-aware caps, 5 frozen
   Option 1A pinned inner VK digests `aggregation-v7{,-a,-c}-vk-auth64` and
   `hop25-tiling2-v7-{a,c}-vk64`, `Hop3Tier ∈ {s8, s1, s5}`, `Hop4Preset ∈ {v7J, cdhz25}`,
   `hop3VkDigest64`, `hop4aVkDigest64?`, `pack_hop4_envelope` framing),
2. W1/W3's kernel-certified `Cryptix.CertiWHIR.Params` (`hop4V7JM23ZkCert`, `hop4Cdhz25M23ZkCert`,
   `hop4V7JM23TransCert`, `hop4Cdhz25M23TransCert`, `hop4V7JM24TransCert`, `hop4Cdhz25M24TransCert`,
   `hop3V7J1ShB8Cert`, `hop3V7J5ShCert`, `hop3V7J8ShCert`),
3. `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes` (exact canonical claim digest),
4. W3's compiled production `Cryptix.CertiWHIR.Hop4Air` (`verifyBoundHop4{Transparent,Zk}` backed by
   `Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` across all 9 direct + bridged schedules,
   ZERO toy/default FSM tables!).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.BoundVerifier

open Ix.Cert.Whir
open Ix.Crypto.Blake2b512 (Digest64)

/-! ## 1. Exact Bridge to W1 Kernel-Certified `Cryptix.CertiWHIR.Params` -/

/-- Lossless conversion from `Ix.Crypto.Blake2b512.Digest64` (`Cryptix.CertiBlake2b.Digest64`)
to `Cryptix.CertiFRI.P3.Digest64` (identical 8 little-endian `UInt64` words). -/
@[inline] def toCryptixDigest64 (d : Digest64) : Cryptix.CertiFRI.P3.Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Lossless inverse conversion from `Cryptix.CertiFRI.P3.Digest64` to `Ix.Crypto.Blake2b512.Digest64`. -/
@[inline] def ofCryptixDigest64 (d : Cryptix.CertiFRI.P3.Digest64) : Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

theorem toCryptixDigest64_roundtrip (d : Digest64) :
    ofCryptixDigest64 (toCryptixDigest64 d) = d := rfl

theorem ofCryptixDigest64_roundtrip (d : Cryptix.CertiFRI.P3.Digest64) :
    toCryptixDigest64 (ofCryptixDigest64 d) = d := rfl

/-- Exact conversion from `Ix.Cert.Whir.Hop3Tier` to `Cryptix.CertiWHIR.Hop4Air.Hop3Tier`. -/
@[inline] def toCryptixHop3Tier : Hop3Tier → Cryptix.CertiWHIR.Hop4Air.Hop3Tier
  | .s8 => .s8
  | .s1 => .s1
  | .s5 => .s5

/-- Exact conversion from `Ix.Cert.Whir.Hop4Preset` to `Cryptix.CertiWHIR.Hop4Air.Hop4Preset`. -/
@[inline] def toCryptixHop4Preset : Hop4Preset → Cryptix.CertiWHIR.Hop4Air.Hop4Preset
  | .v7J => .v7J
  | .cdhz25 => .cdhz25

theorem toCryptixHop3Tier_bits (t : Hop3Tier) :
    (toCryptixHop3Tier t).toBits = t.code.toNat := by
  cases t <;> rfl

theorem toCryptixHop4Preset_code (p : Hop4Preset) :
    (toCryptixHop4Preset p).toUInt8 = p.code := by
  cases p <;> rfl

private theorem whirVerConfig_isValid_of_size (cfg : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig)
    {n : Nat} (hsize : cfg.phaseTable.size = n)
    (h1 : cfg.dagLen ≥ 8) (h2 : cfg.dagLen % 8 = 0)
    (h3 : cfg.dagLen < Cryptix.CertiWHIR.Ext5Air.fsmHaltSentinel)
    (h4 : cfg.memSize ≥ 1) (h5 : cfg.memSize ≤ 65536)
    (h6 : n ≥ 1) (h7 : n ≤ Cryptix.CertiWHIR.Hop4Air.phaseLutSize) :
    cfg.isValid = true := by
  unfold Cryptix.CertiWHIR.Hop4Air.WhirVerConfig.isValid
  rw [hsize]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- Kernel-checked: all 9 compiled production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules in
`Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` satisfy `WhirVerConfig.isValid = true`. -/
theorem all_prodWhirVerConfigs_valid (viaBridge : Bool) (t : Hop3Tier) (p : Hop4Preset) :
    (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor
      viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)).isValid = true := by
  cases viaBridge
  · cases t <;> cases p
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s8_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s8_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s1_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s1_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s5_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_direct_s5_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · cases t <;> cases p
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s1_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s1_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact whirVerConfig_isValid_of_size _
        Cryptix.CertiWHIR.WhirVerTables.whirVerPhaseTable_bridged_s5_v7J_size
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Transparent Path I kernel-certified `m = 24` `Hop 4` / `Hop 4a` bridge `WhirParams`
(`b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5`; `482.92 KiB` `v7-J`, `491.48 KiB` `CDHZ25`,
strictly `< 512,000 B`), delegating directly to `Cryptix.CertiWHIR.hop4{V7J,Cdhz25}M24TransParams`. -/
def hop4M24WhirParams : Hop4Preset → Cryptix.CertiWHIR.WhirParams
  | .v7J => Cryptix.CertiWHIR.hop4V7JM24TransParams
  | .cdhz25 => Cryptix.CertiWHIR.hop4Cdhz25M24TransParams

/-- Kernel-certified Path I `m = 24` transparent `Hop 4a` dyadic Johnson certificate. -/
def hop4M24WhirCert : Hop4Preset → Cryptix.CertiWHIR.WhirParamCert
  | .v7J => Cryptix.CertiWHIR.hop4V7JM24TransCert
  | .cdhz25 => Cryptix.CertiWHIR.hop4Cdhz25M24TransCert

/-- Map `Hop3Tier` directly to W1's kernel-certified transparent `Hop 3` `WhirParams`:
- `.s1` uses Path I `Cryptix.CertiWHIR.hop3V7J1ShB8Params` (`m=24, b0=8, qpow=32, [65,49,41,35,32]`)
- `.s5` / `.s8` use `Cryptix.CertiWHIR.hop3V7J{5,8}ShParams` (`m=26/27, b0=5, qpow=28`). -/
def hop3TierWhirParams : Hop3Tier → Cryptix.CertiWHIR.WhirParams
  | .s1 => Cryptix.CertiWHIR.hop3V7J1ShB8Params
  | .s5 => Cryptix.CertiWHIR.hop3V7J5ShParams
  | .s8 => Cryptix.CertiWHIR.hop3V7J8ShParams

/-- Map `Hop3Tier` to W1's kernel-certified `Hop 3` dyadic Johnson certificate. -/
def hop3TierWhirCert : Hop3Tier → Cryptix.CertiWHIR.WhirParamCert
  | .s1 => Cryptix.CertiWHIR.hop3V7J1ShB8Cert
  | .s5 => Cryptix.CertiWHIR.hop3V7J5ShCert
  | .s8 => Cryptix.CertiWHIR.hop3V7J8ShCert

/-- Map `(preset, zk)` directly to W1/W3's kernel-certified Option A (`m_4 = 23`) `Hop 4` `WhirParams`:
- `.v7J, true`  → `hop4V7JM23ZkParams` (`~525.9 KiB < 560,000 B`)
- `.cdhz25, true` → `hop4Cdhz25M23ZkParams` (`~527.5 KiB < 560,000 B`)
- `.v7J, false` → `hop4V7JM23TransParams` (`~449.2 KiB < 512,000 B`)
- `.cdhz25, false` → `hop4Cdhz25M23TransParams` (`~460.3 KiB < 512,000 B`). -/
def hop4ProdWhirParams (preset : Hop4Preset) (zk : Bool) : Cryptix.CertiWHIR.WhirParams :=
  match preset, zk with
  | .v7J, true => Cryptix.CertiWHIR.hop4V7JM23ZkParams
  | .cdhz25, true => Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams
  | .v7J, false => Cryptix.CertiWHIR.hop4V7JM23TransParams
  | .cdhz25, false => Cryptix.CertiWHIR.hop4Cdhz25M23TransParams

/-- Select locked Option A / Path I `Hop 4` `WhirParams` for a decoded `WhirEnvelopeHeaderV2`:
`hop4M24WhirParams` when transparent `logN = 24`, else `hop4ProdWhirParams` (`m_4 = 23`). -/
def hop4WhirParamsForHeader (hdr : WhirEnvelopeHeaderV2) : Cryptix.CertiWHIR.WhirParams :=
  if !hdr.zk && hdr.logN == whirProdM24LogN then
    hop4M24WhirParams hdr.preset
  else
    hop4ProdWhirParams hdr.preset hdr.zk

/-- Map `(preset, zk)` directly to W1/W3's kernel-certified Option A (`m_4 = 23`) `Hop 4` cert. -/
def hop4ProdWhirCert (preset : Hop4Preset) (zk : Bool) : Cryptix.CertiWHIR.WhirParamCert :=
  match preset, zk with
  | .v7J, true => Cryptix.CertiWHIR.hop4V7JM23ZkCert
  | .cdhz25, true => Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert
  | .v7J, false => Cryptix.CertiWHIR.hop4V7JM23TransCert
  | .cdhz25, false => Cryptix.CertiWHIR.hop4Cdhz25M23TransCert

/-- Kernel-checked parity: `EnvelopeV2.hop3TierSeedHeader` matches
`Cryptix.CertiWHIR.WhirParams.encodeSeedHeader` bit-for-bit on every `Hop3Tier`. -/
theorem hop3TierSeedHeader_eq_cryptix (tier : Hop3Tier) :
    hop3TierSeedHeader tier = (hop3TierWhirParams tier).encodeSeedHeader := by
  cases tier <;> decide +kernel

/-- Kernel-checked parity: `EnvelopeV2.hop4M24SeedHeader` matches
`(hop4M24WhirParams preset).encodeSeedHeader` bit-for-bit AND `shapeValid = true` on every preset. -/
theorem hop4M24SeedHeader_eq_cryptix (preset : Hop4Preset) :
    hop4M24SeedHeader preset = (hop4M24WhirParams preset).encodeSeedHeader ∧
    (hop4M24WhirParams preset).shapeValid = true := by
  cases preset <;> exact ⟨by decide +kernel, by decide⟩

/-- Kernel-checked: all 9 active Option A + Path I (`Hop 3` × 3 tiers + `Hop 4 m_4=23` × 4 +
`Hop 4a m=24` × 2) `WhirParamCert`s pass pure-`Nat` dyadic Johnson certification (`(7/8)/2^259`)
and `shapeValid`. -/
theorem all_optionD2_certs_ok :
    (∀ t : Hop3Tier, (hop3TierWhirCert t).checkOK = true ∧ (hop3TierWhirParams t).shapeValid = true) ∧
    (∀ (p : Hop4Preset) (zk : Bool),
      (hop4ProdWhirCert p zk).checkOK = true ∧ (hop4ProdWhirParams p zk).shapeValid = true) ∧
    (∀ p : Hop4Preset, (hop4M24WhirCert p).checkOK = true ∧ (hop4M24WhirParams p).shapeValid = true) := by
  refine ⟨fun t => ?_, fun p zk => ?_, fun p => ?_⟩
  · cases t
    · exact ⟨Cryptix.CertiWHIR.hop3V7J8ShCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop3V7J1ShB8Cert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop3V7J5ShCert_ok, by decide⟩
  · cases p <;> cases zk
    · exact ⟨Cryptix.CertiWHIR.hop4V7JM23TransCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok, by decide⟩
  · cases p
    · exact ⟨Cryptix.CertiWHIR.hop4V7JM24TransCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4Cdhz25M24TransCert_ok, by decide⟩

/-- Kernel-checked: every production Option A (`m_4 = 23`) `Hop 4` `WhirParams` agrees exactly with
`WhirEnvelopeHeaderV2`'s locked `(logN = 23, numCols = 20, qpow, saltBytes)` geometry. -/
theorem hop4ProdWhirParams_geometry_parity (preset : Hop4Preset) (zk : Bool) :
    let p := hop4ProdWhirParams preset zk
    p.logNumRows = whirProdLogN ∧
    p.numCols = whirProdNumCols ∧
    p.queryPowBits = preset.expectedProdQueryPowBits zk ∧
    p.zkSaltBytes = (if zk then whirZkSaltBytes.toNat else 0) := by
  cases preset <;> cases zk <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Live W3 `Cryptix.CertiWHIR.Hop4Air` Production Backend -/

/-- Pluggable pure-Lean `WhirVerAir` Hop-4 bound verifier backend carrying `(Hop3Tier, Hop4Preset)`
and optional `hop4aVkDigest64?` (`208 B` direct vs `272 B` bridged `Hop 4b`). -/
structure BoundHop4Backend where
  verifyTransparent :
    Hop3Tier →
    Hop4Preset →
    Cryptix.CertiWHIR.WhirParams →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    ByteArray →
    Option Cryptix.CertiFRI.P3.Digest64 → Bool
  verifyZk :
    Hop3Tier →
    Hop4Preset →
    Cryptix.CertiWHIR.WhirParams →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    ByteArray →
    Option Cryptix.CertiFRI.P3.Digest64 → Bool
  isLinked : Bool := true

/-- Oracle-parameterized `BoundHop4Backend` wired directly to W3's compiled `WhirVerTables`
`Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4{Transparent,Zk}` across all 9 direct + bridged
Option A (`m_4 = 23`) / Path I schedules (ZERO toy/default FSM!). -/
private def backendWithOracle (H : Cryptix.CertiWHIR.WhirHashOracle) : BoundHop4Backend where
  verifyTransparent := fun tier preset p vk cl h3 body h4a? =>
    Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentWith H
      (toCryptixHop3Tier tier) (toCryptixHop4Preset preset) p vk cl h3 body h4a?
  verifyZk := fun tier preset p vk cl h3 body h4a? =>
    Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkWith H
      (toCryptixHop3Tier tier) (toCryptixHop4Preset preset) p vk cl h3 body h4a?
  isLinked := true

/-- Production instantiation for both transparent and hiding schedules. -/
def prodWhirVerHop4Backend : BoundHop4Backend :=
  backendWithOracle Cryptix.CertiWHIR.blake2bWhirOracle

/-- Active default `BoundHop4Backend`: live compiled `WhirVerTables` production verifier
(`isLinked := true`). -/
def defaultBoundHop4Backend : BoundHop4Backend :=
  prodWhirVerHop4Backend

theorem defaultBoundHop4Backend_isLinked : defaultBoundHop4Backend.isLinked = true := rfl

/-! ## 3. Canonical Bound Option D2 Envelope Verifier (`verifyBoundWhirEnvelopeV2With`) -/

/-- Structured result returned on successful bound Option D2 verification, carrying the
verified header, pinned program (if pinned), derived `hop3VkDigest64`, optional Option B+
`hop4aVkDigest64?`, effective `boundPrevVkDigest64` pinned on `TAG_PUB_IO`, and locked `WhirParams`. -/
structure VerifiedWhirV2Envelope where
  header : WhirEnvelopeHeaderV2
  pinnedProgram? : Option PinnedAggrV7Program
  hop3VkDigest64 : Digest64
  hop4aVkDigest64? : Option Digest64
  boundPrevVkDigest64 : Digest64
  hop3Params : Cryptix.CertiWHIR.WhirParams
  hop4Params : Cryptix.CertiWHIR.WhirParams
  envelopeBytes : Nat

/-- Fail-closed pure-Lean rejection message for legacy `v1` unbound PCS-only envelopes. -/
def whirV1RetiredErrorMessage : String :=
  "CertiWHIR v1 (envelopeVersion=1) is a retired unbound standalone PCS proximity stub \
   without Hop-4 aggregation-v7 STARK-verifier AIR/GKR circuit binding and is rejected \
   fail-closed; re-compress with Option D2 WHIR-in-WHIR (WhirEnvelopeHeaderV2, envelopeVersion=2)"

/-- Fail-closed pure-Lean rejection message when an unlinked custom `BoundHop4Backend` is passed. -/
def whirV2UnlinkedBackendErrorMessage : String :=
  "CertiWHIR Option D2 (WhirEnvelopeHeaderV2) failed closed: supplied BoundHop4Backend is not linked"

/-- Canonical pure-Lean zero-FFI Option D2 (`WHIR-in-WHIR`) bound verifier parameterized by
`backend : BoundHop4Backend` and `requirePinnedVk : Bool := true`:
1. Rejects retired Protocol `v6` wire prefixes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`).
2. Rejects legacy `v1` standalone PCS stubs (`envelopeVersion = 1`) fail-closed.
3. Decodes `141 B` `WhirEnvelopeHeaderV2` enforcing strict mode-aware caps (`< 512,000 B` trans /
   `< 560,000 B` ZK), exact `[0xF9, 0x04|0x05, 0x00, 0x06]`, `extDegree = 5`, `preset ∈ {v7J, cdhz25}`,
   `flags` reserved bits = `0`, `hop3Tier ∈ {s8, s1, s5}`, `envelopeVersion = 2`,
   and locked Option A / Path I Hop-4 production geometry.
4. Verifies `expectedInnerVkDigest64` is 64 bytes, matches `hdr.innerVkDigest64`, and
   (when `requirePinnedVk = true`) equals one of the 5 frozen Option 1A pinned inner VK digests
   (`aggregation-v7{,-a,-c}-vk-auth64` and `hop25-tiling2-v7-{a,c}-vk64`).
5. Recomputes `v7ClaimDigest64OfBytes claimsBytes` and asserts equality with `hdr.claimDigest64`.
6. Unpacks and validates the `pack_hop4_envelope` inner framing (`airSection` + non-empty `whirBody`,
   exact matching 4-byte mode header).
7. Derives `hop3VkDigest64` and optional `hop4aVkDigest64?` (`viaM24Bridge = true`) and invokes
   `backend.verify{Transparent,Zk} hdr.hop3Tier hdr.preset hop4Params innerVk claimDigest hop3Vk innerBody hop4aVk?`. -/
private def verifyEnvelopeCore (backend : BoundHop4Backend)
    (hashClaims : ByteArray → Except String ByteArray)
    (derive3 : Hop3Tier → Digest64 → Digest64)
    (derive4a : Hop4Preset → Digest64 → Digest64 → Digest64)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray)
    (requirePinnedVk : Bool := true) :
    Except String VerifiedWhirV2Envelope := do
  if envelope.extract 0 9 == "IXSTARK6\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAIUR2\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAGGR2\x00".toUTF8 ||
      envelope.extract 0 4 == ByteArray.mk #[0xF8, 0x00, 0x00, 0x06] then
    throw "Protocol v6 wire format was retired in Ix 0.6.0; expected Option D2 CertiWHIR v2 (F9 04 / F9 05)"
  if isWhirV1EnvelopePrefix envelope then
    throw whirV1RetiredErrorMessage
  let (hdr, innerBody) ←
    (WhirEnvelopeHeaderV2.decodeEnvelope envelope (enforceProdGeometry := true) (enforceCap := true))
      |>.mapError fun e => s!"CertiWHIR v2 envelope header validation failed: {reprStr e}"
  let some expectedInnerVk := Digest64.ofBytes? expectedInnerVkDigest64
    | throw s!"expected 64-byte pinned inner VK digest, got {expectedInnerVkDigest64.size} bytes"
  if hdr.innerVkDigest64 ≠ expectedInnerVk then
    throw "CertiWHIR v2 envelope inner_vk_digest_64 does not match expected verifying key"
  let pinnedProg? := PinnedAggrV7Program.ofVkDigest64? expectedInnerVk
  if requirePinnedVk && pinnedProg?.isNone then
    throw "CertiWHIR v2 envelope inner_vk_digest_64 is not a frozen pinned aggregation-v7{,-a,-c}-vk64 digest"
  let expectedClaimBytes ← hashClaims claimsBytes
  let some expectedClaim := Digest64.ofBytes? expectedClaimBytes
    | throw "internal error: v7ClaimDigest64OfBytes did not return 64 bytes"
  if hdr.claimDigest64 ≠ expectedClaim then
    throw "CertiWHIR v2 envelope claim_digest_64 does not match expected claim"
  let _ ← (unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size)).mapError fun e =>
    s!"CertiWHIR v2 inner Hop-4 envelope framing invalid: {reprStr e}"
  let hop3Params := hop3TierWhirParams hdr.hop3Tier
  let hop4Params := hop4WhirParamsForHeader hdr
  unless hdr.logN == hop4Params.logNumRows && hdr.numCols == hop4Params.numCols &&
      hdr.queryPowBits == hop4Params.queryPowBits &&
      hdr.saltBytes.toNat == hop4Params.zkSaltBytes do
    throw "CertiWHIR v2 envelope header geometry disagrees with locked Hop-4 WhirParams"
  let hop3Vk := derive3 hdr.hop3Tier expectedInnerVk
  let hop4aVk? :=
    if hdr.viaM24Bridge then some (derive4a hdr.preset expectedInnerVk hop3Vk)
    else none
  let boundPrevVk := hop4aVk?.getD hop3Vk
  unless backend.isLinked do
    throw whirV2UnlinkedBackendErrorMessage
  let vkC := toCryptixDigest64 expectedInnerVk
  let clC := toCryptixDigest64 expectedClaim
  let h3C := toCryptixDigest64 hop3Vk
  let h4aC? := hop4aVk?.map toCryptixDigest64
  let verified :=
    if hdr.zk then
      backend.verifyZk hdr.hop3Tier hdr.preset hop4Params vkC clC h3C innerBody h4aC?
    else
      backend.verifyTransparent hdr.hop3Tier hdr.preset hop4Params vkC clC h3C innerBody h4aC?
  unless verified do
    throw s!"pure-Lean Option D2 WhirVerAir Hop-4 {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
  pure {
    header := hdr
    pinnedProgram? := pinnedProg?
    hop3VkDigest64 := hop3Vk
    hop4aVkDigest64? := hop4aVk?
    boundPrevVkDigest64 := boundPrevVk
    hop3Params
    hop4Params
    envelopeBytes := envelope.size
  }

/-- The concrete claim and key hashes share the envelope decoder, mandatory
pin check, geometry checks and dispatch with the oracle instantiation. -/
def verifyBoundWhirEnvelopeV2With (backend : BoundHop4Backend)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray)
    (requirePinnedVk : Bool := true) :
    Except String VerifiedWhirV2Envelope :=
  verifyEnvelopeCore backend Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
    deriveHop3VkDigest64 deriveHop4aVkDigest64 expectedInnerVkDigest64 claimsBytes envelope requirePinnedVk

/-- Custom-geometry pure-Lean zero-FFI Option D2 bound verifier for live Rust → Pure-Lean E2E
cross-verification against explicit `(cfg, hop3Params, hop4Params, hop4aParams?)` schedules
(still running 100% of `WhirEnvelopeHeaderV2.decodeEnvelope`, mode-aware caps, `v7ClaimDigest64`,
`unpackHop4InnerEnvelope`, `hop3VkDigest64`, optional `hop4aVkDigest64`, and
`Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4{Transparent,Zk}ForWhirVerWith`).
NOT used by production `verifyBoundWhirEnvelopeV2Bytes`. -/
def verifyBoundWhirEnvelopeV2Custom
    (cfg : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig)
    (hop3Params hop4Params : Cryptix.CertiWHIR.WhirParams)
    (hop4aParams? : Option Cryptix.CertiWHIR.WhirParams)
    (expectedInnerVkDigest64 expectedClaimDigest64 envelope : ByteArray) :
    Except String VerifiedWhirV2Envelope := do
  if isWhirV1EnvelopePrefix envelope then
    throw whirV1RetiredErrorMessage
  let (hdr, innerBody) ←
    (WhirEnvelopeHeaderV2.decodeEnvelope envelope (enforceProdGeometry := false) (enforceCap := true))
      |>.mapError fun e => s!"CertiWHIR v2 envelope header validation failed: {reprStr e}"
  let some expectedInnerVk := Digest64.ofBytes? expectedInnerVkDigest64
    | throw s!"expected 64-byte inner VK digest, got {expectedInnerVkDigest64.size} bytes"
  let some expectedClaim := Digest64.ofBytes? expectedClaimDigest64
    | throw s!"expected 64-byte claim digest, got {expectedClaimDigest64.size} bytes"
  if hdr.innerVkDigest64 ≠ expectedInnerVk then
    throw "CertiWHIR v2 envelope inner_vk_digest_64 does not match expected verifying key"
  if hdr.claimDigest64 ≠ expectedClaim then
    throw "CertiWHIR v2 envelope claim_digest_64 does not match expected claim"
  let _ ← (unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size)).mapError fun e =>
    s!"CertiWHIR v2 inner Hop-4 envelope framing invalid: {reprStr e}"
  unless hdr.logN == hop4Params.logNumRows && hdr.numCols == hop4Params.numCols &&
      hdr.queryPowBits == hop4Params.queryPowBits &&
      hdr.saltBytes.toNat == hop4Params.zkSaltBytes do
    throw "CertiWHIR v2 envelope header geometry disagrees with supplied Hop-4 WhirParams"
  let vkC := toCryptixDigest64 expectedInnerVk
  let clC := toCryptixDigest64 expectedClaim
  let h3C := Cryptix.CertiWHIR.Hop4Air.hop3VkDigest64With
    Cryptix.CertiWHIR.blake2bWhirOracle hop3Params vkC
  let h4aC? ←
    if hdr.viaM24Bridge then
      match hop4aParams? with
      | some h4aP =>
        let pre := "ix/whir/hop4avk/v2\x00".toUTF8 ++
          h4aP.encodeSeedHeader ++ vkC.toBytes ++ h3C.toBytes
        pure (some (Cryptix.CertiWHIR.blake2bWhirOracle.hashBytes .whirTranscriptInit pre))
      | none =>
        throw "bridged CertiWHIR v2 envelope requires hop4aParams"
    else
      pure none
  let verified :=
    if hdr.zk then
      Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith
        Cryptix.CertiWHIR.blake2bWhirOracle cfg hop4Params vkC clC h3C innerBody h4aC?
    else
      Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith
        Cryptix.CertiWHIR.blake2bWhirOracle cfg hop4Params vkC clC h3C innerBody h4aC?
  unless verified do
    throw s!"pure-Lean custom Option D2 WhirVerAir Hop-4 {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
  let hop3Vk := ofCryptixDigest64 h3C
  let hop4aVk? := h4aC?.map ofCryptixDigest64
  pure {
    header := hdr
    pinnedProgram? := PinnedAggrV7Program.ofVkDigest64? expectedInnerVk
    hop3VkDigest64 := hop3Vk
    hop4aVkDigest64? := hop4aVk?
    boundPrevVkDigest64 := hop4aVk?.getD hop3Vk
    hop3Params
    hop4Params
    envelopeBytes := envelope.size
  }

/-- Pure-Lean deterministic `Hop 2.5` narrow-tiling claim derivation (`W = 20`, 1 row):
hashes canonical bincode `innerClaimsBytes` (`Vec<Vec<Val>>`) via
`Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes` (`64 B`), unpacks all 16
little-endian `u32` words matching `FixedHopV7Full::pack_digest64`, and encodes the
single `W = 20` narrow claim row `[busCode, w0..w15, 0, 0, 0]` (`176 B` bincode).
Matches Rust `ix_prover::hop25::hop25_narrow_claims_from_inner_claims` bit-for-bit. -/
def hop25NarrowClaimsBytes (busCode : UInt64 := 1) (innerClaimsBytes : ByteArray) :
    Except String ByteArray := do
  if busCode == 0 || busCode.toNat ≥ 0xFFFFFFFF00000001 then
    throw s!"invalid Hop 2.5 bus_code {busCode}"
  let innerDigest ← Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes innerClaimsBytes
  if innerDigest.size ≠ 64 then
    throw s!"internal error: v7ClaimDigest64OfBytes returned {innerDigest.size} bytes"
  let mut out := Ix.Crypto.Blake2b512.pushWord64 ByteArray.empty 1
  out := Ix.Crypto.Blake2b512.pushWord64 out 20
  out := Ix.Crypto.Blake2b512.pushWord64 out busCode
  for i in [0:16] do
    let w32 := readU32LE innerDigest (4 * i)
    out := Ix.Crypto.Blake2b512.pushWord64 out w32.toUInt64
  out := Ix.Crypto.Blake2b512.pushWord64 out 0
  out := Ix.Crypto.Blake2b512.pushWord64 out 0
  out := Ix.Crypto.Blake2b512.pushWord64 out 0
  pure out

/-- Production pure-Lean zero-FFI `V7Backend.verifyWhirV2Envelope` entrypoint using live
`defaultBoundHop4Backend` (`prodWhirVerHop4Backend`, compiled `WhirVerTables`) and mandatory
5 frozen Option 1A pinned inner VK digest enforcement. -/
def verifyBoundWhirEnvelopeV2Bytes (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String WhirEnvelopeHeaderV2 := do
  let res ← verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend
    expectedInnerVkDigest64 claimsBytes envelope (requirePinnedVk := true)
  pure res.header

/-! ## 4. Formal Security & Binding Theorems (Zero `sorry`, Standard 3 Axioms) -/

/-- Helper extracting every checked invariant from an accepting `verifyBoundWhirEnvelopeV2With` call:
strict mode-aware byte cap, decoded `WhirEnvelopeHeaderV2`, expected & pinned inner VK binding,
canonical `v7ClaimDigest64OfBytes` claim binding, `unpackHop4InnerEnvelope` framing success, locked
`WhirParams` geometry parity, `backend.isLinked = true`, AND `backend.verify{Zk,Transparent} = true`. -/
theorem verifyBoundWhirEnvelopeV2With_invariants {backend : BoundHop4Backend}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {requirePinnedVk : Bool} {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk = .ok res) :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    envelope.size < whirMaxEnvelopeBytesForMode res.header.zk ∧
    whirHeaderV2Len ≤ envelope.size ∧
    res.envelopeBytes = envelope.size ∧
    WhirEnvelopeHeaderV2.decode envelope true true = .ok res.header ∧
    (∃ expectedVk, Digest64.ofBytes? expectedInnerVkDigest64 = some expectedVk ∧
      res.header.innerVkDigest64 = expectedVk ∧
      res.hop3VkDigest64 = deriveHop3VkDigest64 res.header.hop3Tier expectedVk ∧
      res.hop4aVkDigest64? =
        (if res.header.viaM24Bridge then
           some (deriveHop4aVkDigest64 res.header.preset expectedVk res.hop3VkDigest64)
         else none) ∧
      res.boundPrevVkDigest64 = res.header.effectivePrevVkDigest64 ∧
      (requirePinnedVk = true →
        ∃ prog : PinnedAggrV7Program,
          res.pinnedProgram? = some prog ∧ expectedVk = prog.vkDigest64)) ∧
    (∃ clBytes expectedCl,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.header.claimDigest64 = expectedCl) ∧
    (∃ innerPair, unpackHop4InnerEnvelope innerBody res.header.zk (some innerBody.size) = .ok innerPair) ∧
    (res.hop3Params = hop3TierWhirParams res.header.hop3Tier ∧
      res.hop4Params = hop4WhirParamsForHeader res.header ∧
      res.header.logN = res.hop4Params.logNumRows ∧
      res.header.numCols = res.hop4Params.numCols ∧
      res.header.queryPowBits = res.hop4Params.queryPowBits ∧
      res.header.saltBytes.toNat = res.hop4Params.zkSaltBytes) ∧
    backend.isLinked = true ∧
    (if res.header.zk then
       backend.verifyZk res.header.hop3Tier res.header.preset res.hop4Params
         (toCryptixDigest64 res.header.innerVkDigest64)
         (toCryptixDigest64 res.header.claimDigest64)
         (toCryptixDigest64 res.hop3VkDigest64)
         innerBody (res.hop4aVkDigest64?.map toCryptixDigest64) = true
     else
       backend.verifyTransparent res.header.hop3Tier res.header.preset res.hop4Params
         (toCryptixDigest64 res.header.innerVkDigest64)
         (toCryptixDigest64 res.header.claimDigest64)
         (toCryptixDigest64 res.hop3VkDigest64)
         innerBody (res.hop4aVkDigest64?.map toCryptixDigest64) = true) := by
  unfold verifyBoundWhirEnvelopeV2With verifyEnvelopeCore at hacc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  cases hdec : (WhirEnvelopeHeaderV2.decodeEnvelope envelope true true).mapError
      (fun e => s!"CertiWHIR v2 envelope header validation failed: {reprStr e}") with
  | error e => simp [hdec] at hacc
  | ok pair =>
    rcases pair with ⟨hdr, innerBody⟩
    simp only [hdec] at hacc
    have hdecBoth : WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr ∧
        innerBody = envelope.extract whirHeaderV2Len envelope.size := by
      unfold WhirEnvelopeHeaderV2.decodeEnvelope Except.mapError at hdec
      cases h0 : WhirEnvelopeHeaderV2.decode envelope true true with
      | error e => simp [h0] at hdec
      | ok h' =>
        simp [h0] at hdec
        rcases hdec with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    obtain ⟨hdecOk, hbodyEq⟩ := hdecBoth
    have hltCap : envelope.size < whirMaxEnvelopeBytesForMode hdr.zk :=
      WhirEnvelopeHeaderV2.decode_strict_mode_cap hdecOk
    have hgeHdr : whirHeaderV2Len ≤ envelope.size := by
      by_cases hge : whirHeaderV2Len ≤ envelope.size
      · exact hge
      · have hlt' : envelope.size < whirHeaderV2Len := Nat.lt_of_not_le hge
        have hfail := WhirEnvelopeHeaderV2.decode_rejects_truncated envelope true true hlt'
        rw [hdecOk] at hfail
        cases hfail
    cases hvkOpt : Digest64.ofBytes? expectedInnerVkDigest64 with
    | none => simp [hvkOpt] at hacc
    | some expectedVk =>
      simp only [hvkOpt] at hacc
      split at hacc
      · cases hacc
      · rename_i hvkNe
        have hvkEq' : hdr.innerVkDigest64 = expectedVk :=
          Decidable.of_not_not hvkNe
        split at hacc; · cases hacc
        rename_i hpinNotBad
        cases hclOpt : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes with
        | error e => simp [hclOpt] at hacc
        | ok clBytes =>
          simp only [hclOpt] at hacc
          cases hclDec : Digest64.ofBytes? clBytes with
          | none => simp [hclDec] at hacc
          | some expectedCl =>
            simp only [hclDec] at hacc
            split at hacc
            · cases hacc
            · rename_i hclNe
              have hclEq' : hdr.claimDigest64 = expectedCl :=
                Decidable.of_not_not hclNe
              cases hunpack : (unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size)).mapError
                  (fun e => s!"CertiWHIR v2 inner Hop-4 envelope framing invalid: {reprStr e}") with
              | error e => simp [hunpack] at hacc
              | ok innerPair =>
                simp only [hunpack] at hacc
                have hunpackOk : unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size) = .ok innerPair := by
                  unfold Except.mapError at hunpack
                  cases hu0 : unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size) with
                  | error e => simp [hu0] at hunpack
                  | ok p => simp [hu0] at hunpack; cases hunpack; rfl
                split at hacc
                · rename_i hgeom
                  simp only [Bool.and_eq_true, beq_iff_eq] at hgeom
                  split at hacc
                  · rename_i hlinked
                    have hokAndVer :
                        res = {
                          header := hdr
                          pinnedProgram? := PinnedAggrV7Program.ofVkDigest64? expectedVk
                          hop3VkDigest64 := deriveHop3VkDigest64 hdr.hop3Tier expectedVk
                          hop4aVkDigest64? :=
                            if hdr.viaM24Bridge then
                              some (deriveHop4aVkDigest64 hdr.preset expectedVk
                                (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                            else none
                          boundPrevVkDigest64 :=
                            (if hdr.viaM24Bridge then
                              some (deriveHop4aVkDigest64 hdr.preset expectedVk
                                (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                             else none).getD (deriveHop3VkDigest64 hdr.hop3Tier expectedVk)
                          hop3Params := hop3TierWhirParams hdr.hop3Tier
                          hop4Params := hop4WhirParamsForHeader hdr
                          envelopeBytes := envelope.size } ∧
                        (if hdr.zk then
                           backend.verifyZk hdr.hop3Tier hdr.preset (hop4WhirParamsForHeader hdr)
                             (toCryptixDigest64 expectedVk)
                             (toCryptixDigest64 expectedCl)
                             (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                             innerBody
                             ((if hdr.viaM24Bridge then
                                 some (deriveHop4aVkDigest64 hdr.preset expectedVk
                                   (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                               else none).map toCryptixDigest64) = true
                         else
                           backend.verifyTransparent hdr.hop3Tier hdr.preset (hop4WhirParamsForHeader hdr)
                             (toCryptixDigest64 expectedVk)
                             (toCryptixDigest64 expectedCl)
                             (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                             innerBody
                             ((if hdr.viaM24Bridge then
                                 some (deriveHop4aVkDigest64 hdr.preset expectedVk
                                   (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                               else none).map toCryptixDigest64) = true) := by
                      cases hbr : hdr.viaM24Bridge <;>
                        cases hzk : hdr.zk <;>
                        simp only [hbr, hzk, Bool.false_eq_true, ↓reduceIte] at hacc ⊢ <;>
                        split at hacc <;>
                        cases hacc <;>
                        exact ⟨rfl, ‹_›⟩
                    obtain ⟨hokBody, hbackendVer⟩ := hokAndVer
                    rw [hokBody]
                    have hprevEq :
                        (if hdr.viaM24Bridge then
                          some (deriveHop4aVkDigest64 hdr.preset expectedVk
                            (deriveHop3VkDigest64 hdr.hop3Tier expectedVk))
                         else none).getD (deriveHop3VkDigest64 hdr.hop3Tier expectedVk) =
                        hdr.effectivePrevVkDigest64 := by
                      unfold WhirEnvelopeHeaderV2.effectivePrevVkDigest64
                      rw [hvkEq']
                      cases hdr.viaM24Bridge <;> rfl
                    refine ⟨hltCap, hgeHdr, rfl, hdecOk,
                      ⟨expectedVk, rfl, hvkEq', rfl, rfl, hprevEq, ?_⟩,
                      ⟨clBytes, expectedCl, rfl, hclDec, hclEq'⟩,
                      ⟨innerPair, hbodyEq ▸ hunpackOk⟩,
                      ⟨rfl, rfl, hgeom.1.1.1, hgeom.1.1.2, hgeom.1.2, hgeom.2⟩,
                      hlinked, ?_⟩
                    · intro hreq
                      cases hp : PinnedAggrV7Program.ofVkDigest64? expectedVk with
                      | none =>
                        simp [hreq, hp] at hpinNotBad
                      | some prog =>
                        exact ⟨prog, rfl, PinnedAggrV7Program.ofVkDigest64_sound hp⟩
                    · rw [hvkEq', hclEq', ← hbodyEq]
                      exact hbackendVer
                  · cases hacc
                · cases hacc

/-- Kernel-checked: ANY envelope accepted by `verifyBoundWhirEnvelopeV2With` strictly obeys
its mode-specific byte cap (`< 512_000` B for `F9 04` Transparent, `< 560_000` B for `F9 05` ZK). -/
theorem verifyBoundWhirEnvelopeV2With_strict_cap {backend : BoundHop4Backend}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {requirePinnedVk : Bool} {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk = .ok res) :
    envelope.size < whirMaxEnvelopeBytesForMode res.header.zk :=
  (verifyBoundWhirEnvelopeV2With_invariants hacc).1

/-- Kernel-checked: ANY envelope accepted with `requirePinnedVk = true` is cryptographically
bound to one of the 5 frozen Option 1A pinned inner VK digests (`aggregation-v7{,-a,-c}-vk-auth64`,
`hop25-tiling2-v7-{a,c}-vk64`) AND derives its exact canonical `hop3VkDigest64` and
`boundPrevVkDigest64` (`hop4aVkDigest64` when `viaM24Bridge = true`, else `hop3VkDigest64`). -/
theorem verifyBoundWhirEnvelopeV2With_binds_pinned_vk {backend : BoundHop4Backend}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope true = .ok res) :
    isPinnedAggrV7Vk64 res.header.innerVkDigest64 = true ∧
    (∃ prog : PinnedAggrV7Program,
      res.header.innerVkDigest64 = prog.vkDigest64 ∧
      res.hop3VkDigest64 = deriveHop3VkDigest64 res.header.hop3Tier prog.vkDigest64 ∧
      res.boundPrevVkDigest64 =
        if res.header.viaM24Bridge then
          deriveHop4aVkDigest64 res.header.preset prog.vkDigest64 res.hop3VkDigest64
        else res.hop3VkDigest64) := by
  obtain ⟨_, _, _, _, ⟨expectedVk, _, hvkEq, hh3, _, hprev, hpin⟩, _, _, _, _, _⟩ :=
    verifyBoundWhirEnvelopeV2With_invariants hacc
  obtain ⟨prog, _, hprog⟩ := hpin rfl
  have hh3' : res.hop3VkDigest64 = deriveHop3VkDigest64 res.header.hop3Tier prog.vkDigest64 := by
    rw [← hprog]; exact hh3
  have hprev' : res.boundPrevVkDigest64 =
      if res.header.viaM24Bridge then
        deriveHop4aVkDigest64 res.header.preset prog.vkDigest64 res.hop3VkDigest64
      else res.hop3VkDigest64 := by
    rw [hprev, WhirEnvelopeHeaderV2.effectivePrevVkDigest64, hvkEq, hprog, hh3']
  rw [hvkEq, hprog]
  refine ⟨?_, ⟨prog, rfl, hh3', hprev'⟩⟩
  rw [isPinnedAggrV7Vk64, PinnedAggrV7Program.isPinnedVk64_iff]
  cases prog
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Kernel-checked: any envelope with `envelope.size ≥ 560_000` (including exact `560_000`)
is unconditionally rejected by `verifyBoundWhirEnvelopeV2With`. -/
theorem verifyBoundWhirEnvelopeV2With_rejects_oversized (backend : BoundHop4Backend)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) (requirePinnedVk : Bool)
    (hbig : envelope.size ≥ whirMaxEnvelopeBytes) :
    (verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk).isOk = false := by
  cases h : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk with
  | error _ => rfl
  | ok res =>
    have hlt := verifyBoundWhirEnvelopeV2With_strict_cap h
    have hle : whirMaxEnvelopeBytesForMode res.header.zk ≤ whirMaxEnvelopeBytes := by
      cases res.header.zk <;> decide
    omega

/-- Kernel-checked: any unpinned `innerVkDigest64` fails closed under `requirePinnedVk = true`. -/
theorem verifyBoundWhirEnvelopeV2With_rejects_unpinned_vk (backend : BoundHop4Backend)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray)
    (hunpinned : ∀ d, Digest64.ofBytes? expectedInnerVkDigest64 = some d →
      isPinnedAggrV7Vk64 d = false) :
    (verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope true).isOk = false := by
  cases h : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope true with
  | error _ => rfl
  | ok res =>
    obtain ⟨_, _, _, _, ⟨expectedVk, hopt, hvkEq, _, _, _, _⟩, _, _, _, _, _⟩ :=
      verifyBoundWhirEnvelopeV2With_invariants h
    have hpin := (verifyBoundWhirEnvelopeV2With_binds_pinned_vk h).1
    rw [hvkEq] at hpin
    have hf := hunpinned expectedVk hopt
    rw [hpin] at hf
    cases hf

/-- Kernel-checked: any unlinked `BoundHop4Backend` fails closed unconditionally. -/
theorem verifyBoundWhirEnvelopeV2With_fail_closed_unlinked (backend : BoundHop4Backend)
    (hunlinked : backend.isLinked = false)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) (requirePinnedVk : Bool) :
    (verifyBoundWhirEnvelopeV2With backend
      expectedInnerVkDigest64 claimsBytes envelope requirePinnedVk).isOk = false := by
  cases h : verifyBoundWhirEnvelopeV2With backend
      expectedInnerVkDigest64 claimsBytes envelope requirePinnedVk with
  | error _ => rfl
  | ok res =>
    have hl := (verifyBoundWhirEnvelopeV2With_invariants h).2.2.2.2.2.2.2.2.1
    rw [hunlinked] at hl
    cases hl

/-- Kernel-checked: production `verifyBoundWhirEnvelopeV2Bytes` strictly enforces the mode-aware
byte cap (`< 512,000 B` Transparent / `< 560,000 B` ZK) and binds one of the 5 frozen Option 1A
pinned inner VK digests. -/
theorem verifyBoundWhirEnvelopeV2Bytes_strict_cap_and_pinned
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr) :
    envelope.size < whirMaxEnvelopeBytesForMode hdr.zk ∧
    isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true := by
  unfold verifyBoundWhirEnvelopeV2Bytes at hacc
  simp only [bind, Except.bind, pure, Except.pure] at hacc
  cases h0 : verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend
      expectedInnerVkDigest64 claimsBytes envelope true with
  | error e => simp [h0] at hacc
  | ok res =>
    simp [h0] at hacc
    subst hacc
    exact ⟨verifyBoundWhirEnvelopeV2With_strict_cap h0,
      (verifyBoundWhirEnvelopeV2With_binds_pinned_vk h0).1⟩

/-- **Executed Production Guard Extraction (`verifyBoundWhirEnvelopeV2Bytes_accept_guards`):**
From ANY accepting call to the shipped pure-Lean zero-FFI Option D2 verifier
`verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`,
extracts EVERY runtime guard enforced by the executed binary:
1. Strict mode-aware envelope size bounds (`141 ≤ envelope.size < 512_000` for `F9 04` Transparent,
   `< 560_000` for `F9 05` ZK) and canonical `WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr`.
2. Cryptographic inner-VK binding to one of the 5 frozen Option 1A pins (`PinnedAggrV7Program`).
3. Cryptographic claim binding (`v7ClaimDigest64OfBytes claimsBytes = .ok clBytes` → `hdr.claimDigest64`).
4. Valid `pack_hop4_envelope` inner framing (`unpackHop4InnerEnvelope`).
5. Locked Option A (`m_4 = 23`) / Path I (`m = 24`) geometry parity with `hop4WhirParamsForHeader hdr`
   (including `hdr.zk = false → hdr.viaM24Bridge = false`).
6. Valid compiled production `WhirVerTables.prodWhirVerConfigFor` schedule (`cfg.isValid = true`).
7. Exact accepting call to `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4{Transparent,Zk}ForWhirVerWith`
   with `Cryptix.CertiWHIR.blake2bWhirOracle`, `cfg`, `hop4WhirParamsForHeader hdr`,
   `(innerVk, claimDigest, hop3Vk, hop4aVk?)`, and `innerBody`! -/
theorem verifyBoundWhirEnvelopeV2Bytes_accept_guards
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr) :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4aVk? :=
      if hdr.viaM24Bridge then some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk)
      else none
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor
      hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
    whirHeaderV2Len ≤ envelope.size ∧
    envelope.size < whirMaxEnvelopeBytesForMode hdr.zk ∧
    WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr ∧
    Digest64.ofBytes? expectedInnerVkDigest64 = some hdr.innerVkDigest64 ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧ isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true) ∧
    (∃ clBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some hdr.claimDigest64) ∧
    (∃ innerPair, unpackHop4InnerEnvelope innerBody hdr.zk (some innerBody.size) = .ok innerPair) ∧
    (hdr.logN = hop4Params.logNumRows ∧
      hdr.numCols = hop4Params.numCols ∧
      hdr.queryPowBits = hop4Params.queryPowBits ∧
      hdr.saltBytes.toNat = hop4Params.zkSaltBytes) ∧
    (hdr.zk = false → hdr.viaM24Bridge = false) ∧
    cfg.isValid = true ∧
    (hdr.zk = false →
      Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith
        Cryptix.CertiWHIR.blake2bWhirOracle cfg hop4Params
        (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)
        (toCryptixDigest64 hop3Vk)
        innerBody none = true) ∧
    (hdr.zk = true →
      Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith
        Cryptix.CertiWHIR.blake2bWhirOracle cfg hop4Params
        (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)
        (toCryptixDigest64 hop3Vk)
        innerBody (hop4aVk?.map toCryptixDigest64) = true) := by
  unfold verifyBoundWhirEnvelopeV2Bytes at hacc
  simp only [bind, Except.bind, pure, Except.pure] at hacc
  cases h0 : verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend
      expectedInnerVkDigest64 claimsBytes envelope true with
  | error e => simp [h0] at hacc
  | ok res =>
    simp only [h0, Except.ok.injEq] at hacc
    subst hacc
    obtain ⟨hltCap, hgeHdr, _, hdecOk, ⟨expectedVk, hvkOpt, hvkEq, hh3Eq, hh4aEq, _, hpinFn⟩,
      ⟨clBytes, expectedCl, hclOk, hclOpt, hclEq⟩, hunpack,
      ⟨_, hh4ParamsEq, hlogN, hnumCols, hqpow, hsalt⟩, _, hver⟩ :=
      verifyBoundWhirEnvelopeV2With_invariants h0
    have hpinAll := verifyBoundWhirEnvelopeV2With_binds_pinned_vk h0
    obtain ⟨prog, _, hprogEq⟩ := hpinFn rfl
    have hnoTrBridge : res.header.zk = false → res.header.viaM24Bridge = false :=
      WhirEnvelopeHeaderV2.decode_rejects_transparent_bridge hdecOk
    have hh3' : res.hop3VkDigest64 = deriveHop3VkDigest64 res.header.hop3Tier res.header.innerVkDigest64 := by
      rw [hvkEq]; exact hh3Eq
    have hh4a' : res.hop4aVkDigest64? =
        (if res.header.viaM24Bridge then
           some (deriveHop4aVkDigest64 res.header.preset res.header.innerVkDigest64
             (deriveHop3VkDigest64 res.header.hop3Tier res.header.innerVkDigest64))
         else none) := by
      rw [hh4aEq, hvkEq, hh3Eq]
    have hcfgValid :
        (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor
          res.header.viaM24Bridge (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).isValid = true :=
      all_prodWhirVerConfigs_valid res.header.viaM24Bridge res.header.hop3Tier res.header.preset
    refine ⟨hgeHdr, hltCap, hdecOk, hvkEq.symm ▸ hvkOpt,
      ⟨prog, hvkEq.trans hprogEq, hpinAll.1⟩,
      ⟨clBytes, hclOk, hclEq.symm ▸ hclOpt⟩,
      hunpack,
      ⟨hh4ParamsEq ▸ hlogN, hh4ParamsEq ▸ hnumCols, hh4ParamsEq ▸ hqpow, hh4ParamsEq ▸ hsalt⟩,
      hnoTrBridge, hcfgValid, ?_, ?_⟩
    · intro hzkF
      have hbrF : res.header.viaM24Bridge = false := hnoTrBridge hzkF
      simp only [hzkF, Bool.false_eq_true, ↓reduceIte] at hver
      rw [hh4ParamsEq, hh3', hh4a'] at hver
      simp only [hbrF, Bool.false_eq_true, ↓reduceIte, Option.map_none] at hver ⊢
      exact hver
    · intro hzkT
      simp only [hzkT, ↓reduceIte] at hver
      rw [hh4ParamsEq, hh3', hh4a'] at hver
      have hisSome :
          ((if res.header.viaM24Bridge then
              some (deriveHop4aVkDigest64 res.header.preset res.header.innerVkDigest64
                (deriveHop3VkDigest64 res.header.hop3Tier res.header.innerVkDigest64))
            else none).map toCryptixDigest64).isSome = res.header.viaM24Bridge := by
        cases res.header.viaM24Bridge <;> rfl
      change Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith
        Cryptix.CertiWHIR.blake2bWhirOracle
        (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor _
          (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
        (hop4WhirParamsForHeader res.header)
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 (deriveHop3VkDigest64 res.header.hop3Tier res.header.innerVkDigest64))
        (envelope.extract whirHeaderV2Len envelope.size) _ = true at hver
      rwa [hisSome] at hver

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.Whir.BoundVerifier.all_optionD2_certs_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.all_optionD2_certs_ok

/-- info: 'Ix.Cert.Whir.BoundVerifier.all_prodWhirVerConfigs_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.all_prodWhirVerConfigs_valid

/-- info: 'Ix.Cert.Whir.BoundVerifier.hop3TierSeedHeader_eq_cryptix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.hop3TierSeedHeader_eq_cryptix

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_invariants

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_strict_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_strict_cap

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_binds_pinned_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_binds_pinned_vk

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_strict_cap_and_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_strict_cap_and_pinned

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_accept_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_accept_guards

end Ix.Cert.Whir.BoundVerifier

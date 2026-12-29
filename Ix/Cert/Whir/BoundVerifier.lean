import Ix.Cert.Whir.EnvelopeV2
import Ix.Cert.MultiStark.V7PureVerifier
import Cryptix.CertiWHIR.Params
import Cryptix.CertiFRI.P3.V7Transcript

/-! # Pure-Lean Option D2 (`WHIR-in-WHIR`) Bound `CertiWHIR` Verifier Interface (`Ix.Cert.Whir.BoundVerifier`)

Mathlib-free, zero-FFI pure-Lean Option D2 (`WHIR-in-WHIR`, `< 512,000 B`) bound verifier
connecting:
1. `Ix.Cert.Whir.EnvelopeV2` (`141 B` `WhirEnvelopeHeaderV2`, strict `< 512,000 B`, pinned
   `aggregation-v7{,-a,-c}-vk64`, `Hop3Tier ∈ {s8, s1, s5}`, `Hop4Preset ∈ {v7J, cdhz25}`,
   `hop3VkDigest64`, `pack_hop4_envelope` framing),
2. W1's kernel-certified `Cryptix.CertiWHIR.Params` (`hop4V7JCert`, `hop4Cdhz25Cert`,
   `hop3V7J1ShCert`, `hop3V7J5ShCert`, `hop3V7J8ShCert`),
3. `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes` (exact canonical claim digest),
4. W3's `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4{Transparent,Zk}` via `BoundHop4Backend`!

## W3 Drop-In Wiring Point (2 Lines)
While W3 (`Cryptix.CertiWHIR.Hop4Air`) finishes landing in `Cryptix`, `defaultBoundHop4Backend`
is `failClosedPendingW3Backend` (NEVER falsely accepts any proof). Once `Hop4Air` lands in
`Cryptix`, import `Cryptix.CertiWHIR.Hop4Air` and set:
```lean
def defaultBoundHop4Backend : BoundHop4Backend where
  verifyTransparent := Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4Transparent
  verifyZk          := Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4Zk
  isLinked          := true
```
Zero other changes are required in `Ix.Cert.Whir` or `Ix.Cli`!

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

/-- Transparent Path I kernel-certified (`#1276`) `m = 24` `Hop 4` / `Hop 4a` bridge `WhirParams`
(`b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5`; `482.92 KiB` `v7-J`, `491.48 KiB` `CDHZ25`,
strictly `< 512,000 B`). Also equals W1's `hop3V7J1ShB8Params` for `.v7J`.
Drop-in swap to W1's `Cryptix.CertiWHIR.hop4{V7J,Cdhz25}M24TransParams` once merged into `Cryptix`. -/
def hop4M24WhirParams (preset : Hop4Preset) : Cryptix.CertiWHIR.WhirParams where
  mode := .transparent
  logNumRows := whirProdM24LogN
  numCols := whirProdNumCols
  logBlowup0 := 8
  foldingFactor := 3
  domainShrink := 1
  logFinalPolyLen := 9
  oodSamples := 2
  queryPowBits := whirProdM24TransQueryPowBits
  zkSaltBytes := 0
  capHeight := 0
  queries := preset.m24TransparentQueries

/-- Map `Hop3Tier` directly to W1's kernel-certified transparent `Hop 3` `WhirParams`:
- `.s1` uses Path I `hop3V7J1ShB8Params` (`m=24, b0=8, qpow=32, [65,49,41,35,32]`, `#1276`)
- `.s5` / `.s8` use `Cryptix.CertiWHIR.hop3V7J{5,8}ShParams` (`m=26/27, b0=5, qpow=28`). -/
def hop3TierWhirParams : Hop3Tier → Cryptix.CertiWHIR.WhirParams
  | .s1 => hop4M24WhirParams .v7J
  | .s5 => Cryptix.CertiWHIR.hop3V7J5ShParams
  | .s8 => Cryptix.CertiWHIR.hop3V7J8ShParams

/-- Map `Hop3Tier` to W1's kernel-certified `Hop 3` dyadic Johnson certificate
(`hop3V7J1ShCert` for `.s1` until `hop3V7J1ShB8Cert` merges into `Cryptix`). -/
def hop3TierWhirCert : Hop3Tier → Cryptix.CertiWHIR.WhirParamCert
  | .s1 => Cryptix.CertiWHIR.hop3V7J1ShCert
  | .s5 => Cryptix.CertiWHIR.hop3V7J5ShCert
  | .s8 => Cryptix.CertiWHIR.hop3V7J8ShCert

/-- Map `(preset, zk)` directly to W1's kernel-certified production `m = 22` `Hop 4` `WhirParams`. -/
def hop4ProdWhirParams (preset : Hop4Preset) (zk : Bool) : Cryptix.CertiWHIR.WhirParams :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  match preset with
  | .v7J => Cryptix.CertiWHIR.hop4V7JParams mode
  | .cdhz25 => Cryptix.CertiWHIR.hop4Cdhz25Params mode

/-- Select locked Path I `Hop 4` `WhirParams` for a decoded `WhirEnvelopeHeaderV2`:
`hop4M24WhirParams` when transparent `logN = 24`, else `hop4ProdWhirParams` (`m = 22`). -/
def hop4WhirParamsForHeader (hdr : WhirEnvelopeHeaderV2) : Cryptix.CertiWHIR.WhirParams :=
  if !hdr.zk && hdr.logN == whirProdM24LogN then
    hop4M24WhirParams hdr.preset
  else
    hop4ProdWhirParams hdr.preset hdr.zk

/-- Map `(preset, zk)` directly to W1's kernel-certified production `Hop 4` dyadic Johnson cert. -/
def hop4ProdWhirCert (preset : Hop4Preset) (zk : Bool) : Cryptix.CertiWHIR.WhirParamCert :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  match preset with
  | .v7J => Cryptix.CertiWHIR.hop4V7JCert mode
  | .cdhz25 => Cryptix.CertiWHIR.hop4Cdhz25Cert mode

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

/-- Kernel-checked: all 7 active Option D2 (`Hop 3` × 3 tiers + `Hop 4` × 4 presets/modes)
`WhirParamCert`s pass pure-`Nat` dyadic Johnson certification (`(7/8)/2^259`) and `shapeValid`. -/
theorem all_optionD2_certs_ok :
    (∀ t : Hop3Tier, (hop3TierWhirCert t).checkOK = true ∧ (hop3TierWhirParams t).shapeValid = true) ∧
    (∀ (p : Hop4Preset) (zk : Bool),
      (hop4ProdWhirCert p zk).checkOK = true ∧ (hop4ProdWhirParams p zk).shapeValid = true) := by
  refine ⟨fun t => ?_, fun p zk => ?_⟩
  · cases t
    · exact ⟨Cryptix.CertiWHIR.hop3V7J8ShCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop3V7J1ShCert_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop3V7J5ShCert_ok, by decide⟩
  · cases p <;> cases zk
    · exact ⟨Cryptix.CertiWHIR.hop4V7JCert_transparent_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4V7JCert_zk_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4Cdhz25Cert_transparent_ok, by decide⟩
    · exact ⟨Cryptix.CertiWHIR.hop4Cdhz25Cert_zk_ok, by decide⟩

/-- Kernel-checked: every production `Hop 4` `WhirParams` agrees exactly with
`WhirEnvelopeHeaderV2`'s locked `(logN = 22, numCols = 20, qpow, saltBytes)` geometry. -/
theorem hop4ProdWhirParams_geometry_parity (preset : Hop4Preset) (zk : Bool) :
    let p := hop4ProdWhirParams preset zk
    p.logNumRows = whirProdLogN ∧
    p.numCols = whirProdNumCols ∧
    p.queryPowBits = preset.expectedProdQueryPowBits zk ∧
    p.zkSaltBytes = (if zk then whirZkSaltBytes.toNat else 0) := by
  cases preset <;> cases zk <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. W3 `Cryptix.CertiWHIR.Hop4Air` Pluggable Adapter Hook -/

/-- Pluggable pure-Lean `CoreChipAir` v2 Hop-4 bound verifier backend matching W3's exact
`Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4{Transparent,Zk}` signatures. -/
structure BoundHop4Backend where
  verifyTransparent :
    Cryptix.CertiWHIR.WhirParams →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    ByteArray → Bool
  verifyZk :
    Cryptix.CertiWHIR.WhirParams →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 →
    ByteArray → Bool
  /-- `false` until W3 (`Cryptix.CertiWHIR.Hop4Air`) is linked into `Cryptix`. -/
  isLinked : Bool := true

/-- Fail-closed placeholder backend used while W3 (`Cryptix.CertiWHIR.Hop4Air`) lands in `Cryptix`.
NEVER accepts any envelope. -/
def failClosedPendingW3Backend : BoundHop4Backend where
  verifyTransparent := fun _ _ _ _ _ => false
  verifyZk := fun _ _ _ _ _ => false
  isLinked := false

/-- Active default `BoundHop4Backend`.
Drop-in swap once W3 lands `Cryptix.CertiWHIR.Hop4Air`:
replace with `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4Transparent` / `verifyBoundHop4Zk`
and `isLinked := true`. -/
def defaultBoundHop4Backend : BoundHop4Backend :=
  failClosedPendingW3Backend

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

/-- Fail-closed pure-Lean message when `WhirEnvelopeHeaderV2` passed all outer header, cap,
pinned-VK, claim-digest, and inner-framing checks, and awaits W3 `Cryptix.CertiWHIR.Hop4Air`. -/
def whirV2PendingW3ErrorMessage : String :=
  "CertiWHIR Option D2 (WhirEnvelopeHeaderV2) outer header, <512,000 B cap, pinned VK, \
   claim digest, and inner framing validated, failing closed because Cryptix.CertiWHIR.Hop4Air \
   (W3 CoreChipAir v2 verifier) is not yet linked into this build"

/-- Canonical pure-Lean zero-FFI Option D2 (`WHIR-in-WHIR`) bound verifier parameterized by
`backend : BoundHop4Backend` and `requirePinnedVk : Bool := true`:
1. Rejects retired Protocol `v6` wire prefixes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`).
2. Rejects legacy `v1` standalone PCS stubs (`envelopeVersion = 1`) fail-closed.
3. Decodes `141 B` `WhirEnvelopeHeaderV2` enforcing strict `envelope.size < 512_000`,
   exact `[0xF9, 0x04|0x05, 0x00, 0x06]`, `extDegree = 5`, `preset ∈ {v7J, cdhz25}`,
   `flags` reserved bits = `0`, `hop3Tier ∈ {s8, s1, s5}`, `envelopeVersion = 2`,
   and locked Hop-4 production geometry (`logN = 22, numCols = 20, qpow = 32/34/28`).
4. Verifies `expectedInnerVkDigest64` is 64 bytes, matches `hdr.innerVkDigest64`, and
   (when `requirePinnedVk = true`) equals one of the 3 frozen `aggregation-v7{,-a,-c}-vk64` pins.
5. Recomputes `v7ClaimDigest64OfBytes claimsBytes` and asserts equality with `hdr.claimDigest64`.
6. Unpacks and validates the `pack_hop4_envelope` inner framing (`airSection` + non-empty `whirBody`,
   exact matching 4-byte mode header).
7. Derives `hop3VkDigest64 = deriveHop3VkDigest64 hdr.hop3Tier expectedInnerVk` and invokes
   `backend.verify{Transparent,Zk} hop4Params innerVk claimDigest hop3Vk innerBody`. -/
def verifyBoundWhirEnvelopeV2With (backend : BoundHop4Backend)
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
  let expectedClaimBytes ← Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes
  let some expectedClaim := Digest64.ofBytes? expectedClaimBytes
    | throw "internal error: v7ClaimDigest64OfBytes did not return 64 bytes"
  if hdr.claimDigest64 ≠ expectedClaim then
    throw "CertiWHIR v2 envelope claim_digest_64 does not match expected claim"
  let _ ← (unpackHop4InnerEnvelope innerBody hdr.zk).mapError fun e =>
    s!"CertiWHIR v2 inner Hop-4 envelope framing invalid: {reprStr e}"
  let hop3Params := hop3TierWhirParams hdr.hop3Tier
  let hop4Params := hop4WhirParamsForHeader hdr
  unless hdr.logN == hop4Params.logNumRows && hdr.numCols == hop4Params.numCols &&
      hdr.queryPowBits == hop4Params.queryPowBits &&
      hdr.saltBytes.toNat == hop4Params.zkSaltBytes do
    throw "CertiWHIR v2 envelope header geometry disagrees with locked Hop-4 WhirParams"
  let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier expectedInnerVk
  let hop4aVk? :=
    if hdr.viaM24Bridge then some (deriveHop4aVkDigest64 hdr.preset expectedInnerVk hop3Vk)
    else none
  let boundPrevVk := hop4aVk?.getD hop3Vk
  unless backend.isLinked do
    throw whirV2PendingW3ErrorMessage
  let vkC := toCryptixDigest64 expectedInnerVk
  let clC := toCryptixDigest64 expectedClaim
  let prevC := toCryptixDigest64 boundPrevVk
  let verified :=
    if hdr.zk then
      backend.verifyZk hop4Params vkC clC prevC innerBody
    else
      backend.verifyTransparent hop4Params vkC clC prevC innerBody
  unless verified do
    throw s!"pure-Lean Option D2 CoreChipAir v2 Hop-4 {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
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

/-- Production pure-Lean zero-FFI `V7Backend.verifyWhirV2Envelope` entrypoint using
`defaultBoundHop4Backend` and mandatory pinned `aggregation-v7{,-a,-c}-vk64` enforcement. -/
def verifyBoundWhirEnvelopeV2Bytes (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String WhirEnvelopeHeaderV2 := do
  let res ← verifyBoundWhirEnvelopeV2With defaultBoundHop4Backend
    expectedInnerVkDigest64 claimsBytes envelope (requirePinnedVk := true)
  pure res.header

/-! ## 4. Formal Security & Binding Theorems (Zero `sorry`, Standard 3 Axioms) -/

/-- Helper extracting every checked invariant from an accepting `verifyBoundWhirEnvelopeV2With` call. -/
theorem verifyBoundWhirEnvelopeV2With_invariants {backend : BoundHop4Backend}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {requirePinnedVk : Bool} {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk = .ok res) :
    envelope.size < whirMaxEnvelopeBytes ∧
    whirHeaderV2Len ≤ envelope.size ∧
    res.envelopeBytes = envelope.size ∧
    (∃ expectedVk, Digest64.ofBytes? expectedInnerVkDigest64 = some expectedVk ∧
      res.header.innerVkDigest64 = expectedVk ∧
      res.hop3VkDigest64 = deriveHop3VkDigest64 res.header.hop3Tier expectedVk ∧
      res.boundPrevVkDigest64 = res.header.effectivePrevVkDigest64 ∧
      (requirePinnedVk = true →
        ∃ prog : PinnedAggrV7Program,
          res.pinnedProgram? = some prog ∧ expectedVk = prog.vkDigest64)) ∧
    backend.isLinked = true := by
  unfold verifyBoundWhirEnvelopeV2With at hacc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  cases hdec : (WhirEnvelopeHeaderV2.decodeEnvelope envelope true true).mapError
      (fun e => s!"CertiWHIR v2 envelope header validation failed: {reprStr e}") with
  | error e => simp [hdec] at hacc
  | ok pair =>
    rcases pair with ⟨hdr, innerBody⟩
    simp only [hdec] at hacc
    have hdecOk : WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr := by
      unfold WhirEnvelopeHeaderV2.decodeEnvelope Except.mapError at hdec
      cases h0 : WhirEnvelopeHeaderV2.decode envelope true true with
      | error e => simp [h0] at hdec
      | ok h' =>
        simp [h0] at hdec
        cases hdec.1
        rfl
    have hltCap : envelope.size < whirMaxEnvelopeBytes := by
      by_cases hlt : envelope.size < whirMaxEnvelopeBytes
      · exact hlt
      · have hge' : envelope.size ≥ whirMaxEnvelopeBytes := Nat.le_of_not_lt hlt
        have hfail := WhirEnvelopeHeaderV2.decode_rejects_oversized envelope true hge'
        rw [hdecOk] at hfail
        cases hfail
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
            · cases hunpack : (unpackHop4InnerEnvelope innerBody hdr.zk).mapError
                  (fun e => s!"CertiWHIR v2 inner Hop-4 envelope framing invalid: {reprStr e}") with
              | error e => simp [hunpack] at hacc
              | ok _ =>
                simp only [hunpack] at hacc
                split at hacc
                · split at hacc
                  · rename_i hlinked
                    have hokBody : res = {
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
                        envelopeBytes := envelope.size } := by
                      cases hbr : hdr.viaM24Bridge <;>
                        cases hzk : hdr.zk <;>
                        simp only [hbr, hzk, Bool.false_eq_true, ↓reduceIte] at hacc ⊢ <;>
                        split at hacc <;> cases hacc <;> rfl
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
                    refine ⟨hltCap, hgeHdr, rfl, ⟨expectedVk, rfl, hvkEq', rfl, hprevEq, ?_⟩, hlinked⟩
                    intro hreq
                    cases hp : PinnedAggrV7Program.ofVkDigest64? expectedVk with
                    | none =>
                      simp [hreq, hp] at hpinNotBad
                    | some prog =>
                      exact ⟨prog, rfl, PinnedAggrV7Program.ofVkDigest64_sound hp⟩
                  · cases hacc
                · cases hacc

/-- Kernel-checked: ANY envelope accepted by `verifyBoundWhirEnvelopeV2With` strictly obeys
`envelope.size < 512_000` (`< 500 KiB`, closing `audit-w3-helium` P2-1!). -/
theorem verifyBoundWhirEnvelopeV2With_strict_cap {backend : BoundHop4Backend}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {requirePinnedVk : Bool} {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With backend expectedInnerVkDigest64 claimsBytes envelope
      requirePinnedVk = .ok res) :
    envelope.size < whirMaxEnvelopeBytes :=
  (verifyBoundWhirEnvelopeV2With_invariants hacc).1

/-- Kernel-checked: ANY envelope accepted with `requirePinnedVk = true` is cryptographically
bound to one of the 3 frozen `aggregation-v7{,-a,-c}-vk64` digests AND derives its exact
canonical `hop3VkDigest64` and `boundPrevVkDigest64` (`hop4aVkDigest64` when `viaM23Bridge = true`,
else `hop3VkDigest64`). -/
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
  obtain ⟨_, _, _, ⟨expectedVk, _, hvkEq, hh3, hprev, hpin⟩, _⟩ :=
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
  · exact Or.inr (Or.inr rfl)

/-- Kernel-checked: any envelope with `envelope.size ≥ 512_000` (including exact `512_000`)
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
    obtain ⟨_, _, _, ⟨expectedVk, hopt, hvkEq, _, _, _⟩, _⟩ :=
      verifyBoundWhirEnvelopeV2With_invariants h
    have hpin := (verifyBoundWhirEnvelopeV2With_binds_pinned_vk h).1
    rw [hvkEq] at hpin
    have hf := hunpinned expectedVk hopt
    rw [hpin] at hf
    cases hf

/-- Kernel-checked: `failClosedPendingW3Backend` (and therefore `verifyBoundWhirEnvelopeV2Bytes`
prior to W3 drop-in) NEVER accepts any forged or arbitrary envelope. -/
theorem verifyBoundWhirEnvelopeV2With_fail_closed_pending_w3
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) (requirePinnedVk : Bool) :
    (verifyBoundWhirEnvelopeV2With failClosedPendingW3Backend
      expectedInnerVkDigest64 claimsBytes envelope requirePinnedVk).isOk = false := by
  cases h : verifyBoundWhirEnvelopeV2With failClosedPendingW3Backend
      expectedInnerVkDigest64 claimsBytes envelope requirePinnedVk with
  | error _ => rfl
  | ok res =>
    have hl := (verifyBoundWhirEnvelopeV2With_invariants h).2.2.2.2
    cases hl

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.Whir.BoundVerifier.all_optionD2_certs_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.all_optionD2_certs_ok

/-- info: 'Ix.Cert.Whir.BoundVerifier.hop3TierSeedHeader_eq_cryptix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.hop3TierSeedHeader_eq_cryptix

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_strict_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_strict_cap

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_binds_pinned_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_binds_pinned_vk

/-- info: 'Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_fail_closed_pending_w3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With_fail_closed_pending_w3

end Ix.Cert.Whir.BoundVerifier

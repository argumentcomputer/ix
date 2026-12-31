import MultiStark.Modules.V7.PureVerifierV7
import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.VerifyZk
import Ix.Cert.MultiStark.AdmissionSpec
import Ix.Cert.V7.WhirEnvelope

/-! # Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) STARK Verifier (`Ix.Cert.MultiStark.V7PureVerifier`)

Zero-FFI, Mathlib-free pure-Lean verifier for root `Ix`, delegating 100% of Protocol `v7` /
`v7-zk` key decoding, QROM-Q1 admission, preamble/closure/row/tensor guards, and STARK/ZK
verification to the single canonical implementation in `MultiStark.V7.PureVerifierV7`
instantiated with `Ix.Cert.MultiStark.AdmissionSpec` (`ixV7RomPolicy`).
-/

namespace Ix.Cert.MultiStark.V7PureVerifier

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open MultiStark.V7.PureVerifierV7

/-- Project a CertiFRI `Circuit Goldilocks` into `AdmissionSpec.CircuitView`. -/
def circuitToAdmissionView (c : Circuit Goldilocks) : AdmissionSpec.CircuitView where
  mainWidth := c.mainWidth
  preprocessedHeight := c.preprocessedHeight
  nodes := c.graph.nodes.map fun n => match n with
    | .const v => .const v.val.toNat
    | .var col =>
      let sv : AdmissionSpec.ColSourceView := match col.source with
        | .preprocessed => .preprocessed
        | .main => .main
        | .stage2 => .stage2
      .var ⟨sv, col.next, col.index⟩
    | .pub idx => .publicInput idx
    | .isFirstRow => .isFirstRow
    | .isLastRow => .isLastRow
    | .isTransition => .isTransition
    | .add a b => .add a b
    | .sub a b => .sub a b
    | .mul a b => .mul a b
    | .neg a => .neg a
  zeros := c.graph.zeros
  lookups := c.graph.lookups.map fun lk => ⟨lk.multiplicity, lk.args⟩

/-- Single-source `AdmissionSpec`-backed ROM / `MEMSEG` / row-weight policy for root `Ix`. -/
def ixV7RomPolicy : V7RomPolicy where
  hasForbiddenMemseg cs := AdmissionSpec.systemHasForbiddenMemseg (cs.map circuitToAdmissionView)
  hasUnsegmentedRom cs := AdmissionSpec.systemHasUnsegmentedRom (cs.map circuitToAdmissionView)
  romWidths cs := AdmissionSpec.romWidthsOfCircuits (cs.map circuitToAdmissionView)
  circuitRowWeight c := AdmissionSpec.circuitRowWeight (circuitToAdmissionView c)

abbrev DecodedV7Key := MultiStark.V7.PureVerifierV7.DecodedV7Key
abbrev DecodedV7ZkKey := MultiStark.V7.PureVerifierV7.DecodedV7ZkKey

abbrev MAX_PROOF_BYTES := MultiStark.V7.PureVerifierV7.MAX_PROOF_BYTES
abbrev V7_ROUND_BUDGET := MultiStark.V7.PureVerifierV7.V7_ROUND_BUDGET
abbrev v7MaxLogDegree := MultiStark.V7.PureVerifierV7.v7MaxLogDegree
abbrev meetsCdhz25FloorFri := MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri
abbrev v7ClaimDigest64 := MultiStark.V7.PureVerifierV7.v7ClaimDigest64
abbrev v7ClaimDigest64OfBytes := MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes
abbrev decodeV7ProofBytes := MultiStark.V7.PureVerifierV7.decodeV7ProofBytes
abbrev decodeV7ZkProofBytes := MultiStark.V7.PureVerifierV7.decodeV7ZkProofBytes

/-- Decode and validate a transparent Protocol `v7` (layout `8`) verifying key using
`AdmissionSpec`-backed `ixV7RomPolicy`. -/
def decodeV7Key (bytes : ByteArray) : Option DecodedV7Key :=
  MultiStark.V7.PureVerifierV7.decodeV7KeyWith ixV7RomPolicy bytes

/-- Decode and validate a hiding Protocol `v7-zk` (layout `9`) verifying key using
`AdmissionSpec`-backed `ixV7RomPolicy`. -/
def decodeV7ZkKey (bytes : ByteArray) : Option DecodedV7ZkKey :=
  MultiStark.V7.PureVerifierV7.decodeV7ZkKeyWith ixV7RomPolicy bytes

/-- Compute the Option 1A `Hop 3` authenticated verifying-key digest (`DOM_V7_VK_AUTH`)
directly from dense layout-8 Pure Protocol `v7` verifying-key bytes. -/
def v7VkAuthDigest64OfKeyBytes (vkBytes : ByteArray) : Except String Digest64 :=
  MultiStark.V7.PureVerifierV7.v7VkAuthDigest64OfKeyBytesWith ixV7RomPolicy vkBytes

/-- Validate Protocol `v7` / `v7-zk` batch-preamble guards under `ixV7RomPolicy`. -/
def v7BatchPreambleOk {P : Type} (isZk : Bool) (minLogDegree randomizerWidth : Nat)
    (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Bool :=
  MultiStark.V7.PureVerifierV7.v7BatchPreambleOkWith ixV7RomPolicy isZk minLogDegree
    randomizerWidth sys pb

/-- Pure-Lean verification of raw transparent Protocol `v7` (`F9 00`) batch-proof bytes
against dense layout-8 `vkBytes` and bincode-serialized `claimsBytes`. Zero FFI. -/
def verifyProtocolV7Bytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  MultiStark.V7.PureVerifierV7.verifyProtocolV7BytesWith ixV7RomPolicy vkBytes claimsBytes proofBytes

/-- Pure-Lean verification of raw hiding Protocol `v7-zk` (`F9 02`) batch-proof bytes
against dense layout-9 `vkBytes` and bincode-serialized `claimsBytes`. Zero FFI. -/
def verifyProtocolV7ZkBytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  MultiStark.V7.PureVerifierV7.verifyProtocolV7ZkBytesWith ixV7RomPolicy vkBytes claimsBytes proofBytes

/-- Public claim rows in the canonical verifier's batch order. -/
abbrev bodyClaims := MultiStark.V7.PureVerifierV7.bodyClaims

/-- The transparent verifier binds the actual rows of the pinned proof. -/
theorem verifyProtocolV7Bytes_claims {vk wire body : ByteArray}
    (ok : verifyProtocolV7Bytes vk wire body = true) :
    ∃ rows, Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some rows ∧
      bodyClaims false body = some rows :=
  MultiStark.V7.PureVerifierV7.verifyProtocolV7BytesWith_claims ixV7RomPolicy ok

/-- The hiding verifier binds the actual rows of the pinned proof. -/
theorem verifyProtocolV7ZkBytes_claims {vk wire body : ByteArray}
    (ok : verifyProtocolV7ZkBytes vk wire body = true) :
    ∃ rows, Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some rows ∧
      bodyClaims true body = some rows :=
  MultiStark.V7.PureVerifierV7.verifyProtocolV7ZkBytesWith_claims ixV7RomPolicy ok

/-- Check a 141-byte `F9 00 00 06` (`zk = false`) or `F9 02 00 06` (`zk = true`) wire
envelope header and verify its full STARK proof body purely in Lean under `ixV7RomPolicy`. -/
def verifyV7EnvelopeBytes (expectZk : Bool) (vkBytes claimsBytes envelope : ByteArray) :
    Except String Unit :=
  MultiStark.V7.PureVerifierV7.verifyV7EnvelopeBytesWith ixV7RomPolicy expectZk vkBytes
    claimsBytes envelope

private def wordsToExt5 (ws : Array UInt64) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat (ws.getD 0 0).toNat,
   Goldilocks.ofNat (ws.getD 1 0).toNat,
   Goldilocks.ofNat (ws.getD 2 0).toNat,
   Goldilocks.ofNat (ws.getD 3 0).toNat,
   Goldilocks.ofNat (ws.getD 4 0).toNat⟩

private def prodWhirParams (zk : Bool) (preset : Ix.Cert.V7.WhirEnvelopePreset) :
    Cryptix.CertiWHIR.WhirParams :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  match preset with
  | .v7J => Cryptix.CertiWHIR.v7JParams mode
  | .cdhz25 => Cryptix.CertiWHIR.cdhz25Params mode

/-- Canonical fail-closed rejection message for standalone `CertiWHIR` (`F9 04` / `F9 05`)
envelopes presented as claim validity proofs in Ix 0.6.0. -/
def certiWhirUnboundErrorMessage : String :=
  "CertiWHIR (F9 04 / F9 05) is a standalone PCS proximity envelope without Hop-4 \
   aggregation-v7 STARK-verifier AIR/GKR circuit binding in Ix 0.6.0 (planned for 0.7 Gauss) \
   and is rejected fail-closed as a claim validity proof; verify a fully-bound Pure Protocol v7 \
   STARK proof (F9 00 / F9 02 / IXV7VM0 / IXV7LF0 / IXV7AG0), or use `ix dev verify \
   --diagnostic-pcs-only` / `ix-prover whir-check` for PCS-only diagnostics"

/-- **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):** Pure-Lean zero-FFI
PCS proximity check of a `CertiWHIR` (`F9 04 00 06` transparent or `F9 05 00 06` ZOOK MSB ZK)
envelope against an explicit `WhirParams`, 64-byte `expectedInnerVkDigest64`, and bincode
`claimsBytes`. NEVER call from default release `ix verify`. -/
def verifyWhirPcsEnvelopeDiagnosticWithParams (params : Cryptix.CertiWHIR.WhirParams)
    (enforceProdGeometry : Bool)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader := do
  if envelope.extract 0 9 == "IXSTARK6\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAIUR2\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAGGR2\x00".toUTF8 ||
      envelope.extract 0 4 == ByteArray.mk #[0xF8, 0x00, 0x00, 0x06] then
    throw "Protocol v6 wire format was retired in Ix 0.6.0; expected Pure v7 CertiWHIR (F9 04 / F9 05)"
  let hdr ← (Ix.Cert.V7.WhirEnvelopeHeader.decode envelope
      (enforceProdGeometry := enforceProdGeometry) (enforceCap := true)).mapError fun e =>
    s!"CertiWHIR envelope header validation failed: {reprStr e}"
  unless expectedInnerVkDigest64.size == 64 do
    throw s!"expected 64-byte pinned inner VK digest, got {expectedInnerVkDigest64.size} bytes"
  unless hdr.innerVkDigest64.toBytes == expectedInnerVkDigest64 do
    throw "CertiWHIR envelope inner_vk_digest_64 does not match pinned verifying key"
  let expectedClaimDigest ← v7ClaimDigest64OfBytes claimsBytes
  unless hdr.claimDigest64.toBytes == expectedClaimDigest do
    throw "CertiWHIR envelope claim_digest_64 does not match expected claim"
  let expectZk := params.mode == .zk
  unless hdr.zk == expectZk && hdr.logN == params.logNumRows &&
      hdr.numCols == params.numCols && hdr.queryPowBits == params.queryPowBits do
    throw "CertiWHIR envelope header geometry disagrees with locked WHIR parameters"
  let targetWords ← (Ix.Cert.V7.decodeWhirTargetsWords envelope Ix.Cert.V7.whirHeaderLen hdr.numCols).mapError
    fun e => s!"CertiWHIR targets decode failed: {reprStr e}"
  let evalPoint := (Ix.Cert.V7.deriveWhirEvalPointWords hdr).map wordsToExt5
  let targets := targetWords.map wordsToExt5
  let proofOff := Ix.Cert.V7.whirHeaderLen + hdr.numCols * 40
  let whirBody := envelope.extract proofOff envelope.size
  unless Cryptix.CertiWHIR.verifyMulti params evalPoint targets whirBody do
    throw s!"pure-Lean Cryptix.CertiWHIR {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
  return hdr

/-- **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):** Production-geometry
Pure-Lean zero-FFI PCS proximity check for a `< 500 KiB` `CertiWHIR` (`F9 04` / `F9 05`)
envelope. NEVER call from default release `ix verify`. -/
def verifyWhirPcsEnvelopeDiagnostic (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader := do
  let hdr ← (Ix.Cert.V7.WhirEnvelopeHeader.decode envelope
      (enforceProdGeometry := true) (enforceCap := true)).mapError fun e =>
    s!"CertiWHIR envelope header validation failed: {reprStr e}"
  let params := prodWhirParams hdr.zk hdr.preset
  verifyWhirPcsEnvelopeDiagnosticWithParams params true expectedInnerVkDigest64 claimsBytes envelope

/-- Production claim-validity verifier entrypoint for `CertiWHIR` (`F9 04` / `F9 05`) envelopes:
**FAILS CLOSED unconditionally in Ix 0.6.0** because `F9 04` / `F9 05` is a standalone PCS
proximity envelope without Hop-4 `aggregation-v7` STARK-verifier AIR/GKR circuit binding
(planned for Ix 0.7 Gauss). -/
def verifyWhirEnvelopeBytes (_expectedInnerVkDigest64 _claimsBytes _envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader :=
  .error certiWhirUnboundErrorMessage

end Ix.Cert.MultiStark.V7PureVerifier

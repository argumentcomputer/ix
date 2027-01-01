import LSpec
import FormalAiurKeys
import FormalTiling2Keys
import Ix.Cli.FormalKeys
import Ix.Cert.Whir.EnvelopeV2
import Ix.Cert.Whir.EnvelopeV2Pins
import Ix.Cert.Aggr.V7CatalogDispatch
import Ix.Cert.Aggr.V7DischargeReceipt
import Ix.Cert.Aggr.V7ReceiptRequests
import Ix.Cert.Aggr.V7RemainingDispatch
import Ix.Cert.IxVMBridge.ClaimsBytes
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.Ep1ClaimKeys
import Ix.Cert.MultiStark.Ep1ClaimParity
import Ix.Cert.MultiStark.Ep1ProfileSpec
import Ix.Cert.MultiStark.Ep1PureVerifier
import Ix.Cert.MultiStark.Ep1WhirTerminal
import Ix.Cert.MultiStark.LookupsPlain
import Ix.Cert.MultiStark.OuterTiling2Meta
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.MultiStark.PinnedProductionVerifier
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.Preamble
import Ix.Cert.MultiStark.StarkKey
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.Wire
import Ix.Cli.FormalAiur

/-!
# Runtime Regression & Sanity Suite Migrated from Formal `Ix` & `MultiStark` Modules

The 188 formal, MultiStark and CLI checks and 138 v7 aggregation checks run
in `formal-package-tests` (`Tests/FormalPackageMain.lean`, `ix-formal-prod-guards`).
This keeps the host `IxTests` suite free of formal-package dependencies.

1. `Ix.Cert.IxVMBridge.ClaimsBytes` (1)
2. `Ix.Cert.MultiStark.Ep1WhirTerminal` (10, including `P1-1.A` short-seed fail-closed guard #10)
3. `Ix.Cert.MultiStark.OuterZkCompiled` (2)
4. `Ix.Cert.MultiStark.Ep1Claim` (7, including 64B `B2M16` `pinnedIxvmCVkB2m16`/`pinnedAggrCVkB2m16`)
5. `Ix.Cert.MultiStark.Ep1ClaimKeys` (18, including `B2M16` key-pin negative controls)
6. `Ix.Cert.MultiStark.Ep1ClaimParity` (17, including the legacy EP1 projection of full-width `Aggr.pubInput`)
7. `Ix.Cert.MultiStark.Ep1ProfileSpec` (1)
8. `Ix.Cert.MultiStark.Ep1PureVerifier` (3)
9. `Ix.Cert.MultiStark.LookupsPlain` (8)
10. `Ix.Cert.MultiStark.OuterTiling2Meta` (12)
11. `Ix.Cert.MultiStark.PinnedProductionVerifier` (36)
12. `Ix.Cert.MultiStark.PinnedVerifier` (27)
13. `Ix.Cert.MultiStark.Preamble` (21)
14. `Ix.Cert.MultiStark.StarkKey` (4)
15. `Ix.Cert.MultiStark.Verifier` (13)
16. `Ix.Cert.MultiStark.Wire` (4)
17. `Ix.Cli.FormalAiur` (4, preserving 128-hex `B2M16` pin digest checks)
18. Public v7 controller inputs and receipt traversal (138)
-/

set_option compiler.extract_closed false
set_option autoImplicit false

namespace Tests.Ix.FormalProdGuards

/-! ## 1. `Ix.Cert.IxVMBridge.ClaimsBytes` (1 check) -/

private def claimsBytesSpec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.IxVMBridge.ClaimsBytes" do
    itBool "decodeClaims round-trips serialized verify_claim digest words"
      ((Cryptix.CertiFRI.P3.Wire.decodeClaims (MultiStark.serializeClaims
          #[Aiur.buildClaim 3 ((Array.range 8).map Aiur.G.ofNat) #[]])).map
            (fun cs => cs.map fun c => c.map fun g => g.val.toNat) ==
          some #[#[1, 3, 0, 1, 2, 3, 4, 5, 6, 7]])

/-! ## 2. `Ix.Cert.MultiStark.Ep1WhirTerminal` (10 checks) -/

namespace Ep1WhirTerminalChecks

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Ep1WhirTerminal

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1WhirTerminal" do
    itBool "real ZOOK MSB [0xF9, 0x05, 0x00, 0x06] proof accepts under 500 KiB cap" (
      match smallValidZkOutput with
      | some out =>
        out.proof.extract 0 4 == Cryptix.CertiWHIR.zkHeaderPrefix &&
        verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets out.proof
      | none => false)
    itBool "real transparent [0xF9, 0x04, 0x00, 0x06] proof accepts" (
      match smallValidTransparentOutput with
      | some out =>
        out.proof.extract 0 4 == Cryptix.CertiWHIR.transparentHeaderPrefix &&
        Cryptix.CertiWHIR.verifyTransparentMulti smallTestTransparentParams
          smallTestEvalPoint out.targets out.proof
      | none => false)
    itBool "bad mode byte (0x04 instead of 0x05) rejected fail-closed" (
      match smallValidZkOutput with
      | some out =>
        let badMode := out.proof.set! 1 0x04
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets badMode
      | none => false)
    itBool "bad IxVersion ([0x01, 0x00]) rejected fail-closed" (
      match smallValidZkOutput with
      | some out =>
        let badVer := (out.proof.set! 2 0x01).set! 3 0x00
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets badVer
      | none => false)
    itBool "trailing byte rejected fail-closed" (
      match smallValidZkOutput with
      | some out =>
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets (out.proof.push 0x00)
      | none => false)
    itBool "truncated proof rejected fail-closed" (
      match smallValidZkOutput with
      | some out =>
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets (out.proof.extract 0 (out.proof.size - 1))
      | none => false)
    itBool "oversized proof (maxBytes = proof.size - 1) rejected fail-closed" (
      match smallValidZkOutput with
      | some out =>
        !verifyEp1WhirZkWithParams smallTestZkParams (out.proof.size - 1)
          smallTestEvalPoint out.targets out.proof
      | none => false)
    itBool "bit flips in root_0, maskTarget, and trailing Merkle/salt rejected" (
      match smallValidZkOutput with
      | some out =>
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets (flipByteBit0 out.proof 4) &&
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets (flipByteBit0 out.proof 68) &&
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint out.targets (flipByteBit0 out.proof (out.proof.size - 1))
      | none => false)
    itBool "explicit P0-1.1 adaptive maskTarget forgery rejected" (
      match smallValidZkOutput with
      | some out =>
        let (forgedTargets, forgedProof) :=
          forgeP011Attack smallTestZkParams smallTestEvalPoint out.targets out.proof
        !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
          smallTestEvalPoint forgedTargets forgedProof
      | none => false)
    itBool "P1-1.A explicit zkSeed.size >= 32 fail-closed guards (empty, 31-byte, none rejected)" (
      smallTestZkSeed.size == 32 &&
      smallValidZkChecked.isOk &&
      !(Cryptix.CertiWHIR.Prover.proveZkMultiChecked smallTestZkParams smallTestCols
          smallTestEvalPoint ByteArray.empty true).isOk &&
      !(Cryptix.CertiWHIR.Prover.proveZkMultiChecked smallTestZkParams smallTestCols
          smallTestEvalPoint (smallTestZkSeed.extract 0 31) true).isOk &&
      !(Cryptix.CertiWHIR.Prover.proveMulti smallTestZkParams smallTestCols
          smallTestEvalPoint none true).isOk &&
      !(Cryptix.CertiWHIR.Prover.proveMulti smallTestZkParams smallTestCols
          smallTestEvalPoint (some (smallTestZkSeed.extract 0 31)) true).isOk)

end Ep1WhirTerminalChecks

/-! ## 3. `Ix.Cert.MultiStark.OuterZkCompiled` (2 checks) -/

private def outerZkCompiledSpec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.OuterZkCompiled" do
    itBool "pinnedTiling2FastLb5VkDigest.toHex"
      (Ix.Cert.MultiStark.OuterZkCompiled.pinnedTiling2FastLb5VkDigest.toHex ==
        "9d896e43b5b1efe77a3b85b2ece9f791c2dd8cba6edde2b4d6322ad9957a04db")
    itBool "pinnedTiling2ZkFastLb5VkDigest.toHex"
      (Ix.Cert.MultiStark.OuterZkCompiled.pinnedTiling2ZkFastLb5VkDigest.toHex ==
        "bae32d633ab79527b7bfb042f9fed812c72a153052a5b77dbbb508c5c9b179a3")

/-! ## 4. `Ix.Cert.MultiStark.Ep1Claim` (7 checks) -/

private def ep1ClaimSpec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1Claim" do
    itBool "pinnedIxvmCVkDigest.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedIxvmCVkDigest.toHex ==
        "4141089b0e04788441d3176bd26a6b1d265011c473ae51a6876587950e22bd80")
    itBool "pinnedAggrCVkDigest.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedAggrCVkDigest.toHex ==
        "45eda2f45a55c54d898855ee84b37b8d0a3620e721d76bb82a2cbc7507ee8a7c")
    itBool "pinnedIxvmCVkB2m16.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedIxvmCVkB2m16.toHex ==
        "1fd145bb03214ad64bc20a0370acda67d972609a793716635a144a4dcfcd3a1b1d7be3701285579223f55c791da1a8dc142763d0d7bd137098233ff6868650cb")
    itBool "pinnedAggrCVkB2m16.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedAggrCVkB2m16.toHex ==
        "5112f8558f06616032ff1146b216b05ded2f09983d0839963a4d4c1431e4d6aa4c64f181e5b752731a11889342a2e33768be8e37a916b133da11f00b3a92871f")
    itBool "pinnedTiling2Hop1VkDigest.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop1VkDigest.toHex ==
        "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1")
    itBool "pinnedTiling2Hop2VkDigest.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop2VkDigest.toHex ==
        "1476274568a7c61824ea1d936dfc990783ee443283e0be9f88e53f8fd333c2be")
    itBool "pinnedTiling2Hop3VkDigest.toHex"
      (Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop3VkDigest.toHex ==
        "a08cb2a4cbc97d564d094d0e2d4fb13b9d18ccbb1bb5fd720ad65e258ffcac76")

/-! ## 5. `Ix.Cert.MultiStark.Ep1ClaimKeys` (18 checks) -/

namespace Ep1ClaimKeysChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.Ep1ClaimKeys
open Ix.Cert.MultiStark.OuterCompiled

/-- These exact rows belong to the historical EP1 circuit. They must never
be used to configure a release verifier. -/
private def legacyInnerRows : String := include_str "../Fixtures/ep1-v6-inner.keys"

/-- Compare all five authenticated digests used by the WHIR verifier with
the actual committed table. This checks the mapping, separate from
CheckFormalKeys, which derives identities from the compiled programs. -/
private def activePinsMatch (text : String) : Bool :=
  let present := fun name =>
    match Ix.Cli.FormalKeys.parseV7AggrPinFor text name with
    | .ok (some pin) => pin.entry == 0 && pin.zkVkB2m16?.isSome
    | _ => false
  present "ixvm-c" && present "aggregation-v7-c" &&
    Ix.Cert.Whir.PinnedAggrV7Program.all.all fun p =>
      match Ix.Cli.FormalKeys.parseStandaloneVkB2m16 text p.formalKeysKeyName with
      | .ok (some digest) => digest == p.vkDigest64Hex
      | _ => false

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1ClaimKeys" do
    itBool "the archived v6 rows match the historical EP1 inner constants"
      (checkInnerKeyPins legacyInnerRows)
    itBool "the retired inner checker refuses the live v7 table"
      (!checkInnerKeyPins Ix.FormalAiurKeys.text)
    itBool "live v7 VM and aggregation records and all five WHIR identities agree"
      (activePinsMatch Ix.FormalAiurKeys.text)
    itBool "each modified authenticated identity is rejected" (
      Ix.Cert.Whir.PinnedAggrV7Program.all.all fun p =>
        let changed := Ix.FormalAiurKeys.text.replace p.vkDigest64Hex (String.ofList (List.replicate 128 '0'))
        changed != Ix.FormalAiurKeys.text && !activePinsMatch changed)
    itBool "checkOuterMetaPins passes on embedded outer-meta.json"
      (checkOuterMetaPins embeddedOuterMetaText)
    itBool "checkOuterMetaManifestPin passes on embedded outer-meta.json + FormalTiling2Keys"
      (checkOuterMetaManifestPin embeddedOuterMetaText Ix.FormalTiling2Keys.text)
    itBool "negative: mutating aggregation-c digest fails checkInnerKeyPins"
      (!checkInnerKeyPins (legacyInnerRows.replace pinnedAggrCVkDigest.toHex
        "0000000000000000000000000000000000000000000000000000000000000000"))
    itBool "negative: mutating ixvm-c digest fails checkInnerKeyPins"
      (!checkInnerKeyPins (legacyInnerRows.replace pinnedIxvmCVkDigest.toHex
        "0000000000000000000000000000000000000000000000000000000000000000"))
    itBool "negative: mutating vk-b2m16 ixvm-c digest fails checkInnerKeyPins"
      (!checkInnerKeyPins (legacyInnerRows.replace pinnedIxvmCVkB2m16.toHex
        (String.ofList (List.replicate 128 '0'))))
    itBool "negative: mutating vk-b2m16 aggregation-c digest fails checkInnerKeyPins"
      (!checkInnerKeyPins (legacyInnerRows.replace pinnedAggrCVkB2m16.toHex
        (String.ofList (List.replicate 128 '0'))))
    itBool "negative: mutating hop_pins[0] fails checkOuterMetaPins"
      (!checkOuterMetaPins (embeddedOuterMetaText.replace pinnedTiling2Hop1VkDigest.toHex
        "0000000000000000000000000000000000000000000000000000000000000000"))
    itBool "negative: swapping hop_pins[1] and hop_pins[2] fails checkOuterMetaPins" (
      let tmp := "0000000000000000000000000000000000000000000000000000000000000000"
      let h2 := pinnedTiling2Hop2VkDigest.toHex
      let h3 := pinnedTiling2Hop3VkDigest.toHex
      let swapped := ((embeddedOuterMetaText.replace h2 tmp).replace h3 h2).replace tmp h3
      swapped != embeddedOuterMetaText && !checkOuterMetaPins swapped)
    itBool "negative: altering entry_call_channel fails checkOuterMetaPins" (
      let mutated := embeddedOuterMetaText.replace
        "\"entry_call_channel\": 17179869185" "\"entry_call_channel\": 17179869186"
      mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated)
    itBool "negative: altering entry_fn_index fails checkOuterMetaPins" (
      let mutated := embeddedOuterMetaText.replace "\"entry_fn_index\": 0" "\"entry_fn_index\": 1"
      mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated)
    itBool "negative: altering request_template bus word fails checkOuterMetaPins" (
      let mutated := embeddedOuterMetaText.replace "34359738369" "34359738370"
      mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated)
    itBool "negative: altering terminal request_template word fails checkOuterMetaPins" (
      let mutated := embeddedOuterMetaText.replace
        "\"request_template\": [\n    [\n      1," "\"request_template\": [\n    [\n      2,"
      mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated)
    itBool "negative: altering shard_width or entrypoint fails checkOuterMetaPins" (
      let badW12 := embeddedOuterMetaText.replace "\"shard_width\": 12" "\"shard_width\": 13"
      let badW20 := embeddedOuterMetaText.replace "\"shard_width\": 20" "\"shard_width\": 21"
      let badEp := embeddedOuterMetaText.replace
        "\"entrypoint\": \"FixedHop::verify_root\"" "\"entrypoint\": \"FixedHop::verify_other\""
      badW12 != embeddedOuterMetaText && !checkOuterMetaPins badW12 &&
      badW20 != embeddedOuterMetaText && !checkOuterMetaPins badW20 &&
      badEp != embeddedOuterMetaText && !checkOuterMetaPins badEp)
    itBool "negative: mismatched meta_blake3, version, or entries.*.vk_blake3 fails manifest pin" (
      let metaHex := (Cryptix.CertiFRI.P3.Blake3.hash embeddedOuterMetaText.toUTF8).toHex
      let badMeta := Ix.FormalTiling2Keys.text.replace metaHex
        "0000000000000000000000000000000000000000000000000000000000000000"
      let badVer := Ix.FormalTiling2Keys.text.replace "\"version\": 1" "\"version\": 2"
      let badEntry := Ix.FormalTiling2Keys.text.replace pinnedTiling2CompactVkDigest.toHex
        "0000000000000000000000000000000000000000000000000000000000000000"
      badMeta != Ix.FormalTiling2Keys.text &&
      !checkOuterMetaManifestPin embeddedOuterMetaText badMeta &&
      badVer != Ix.FormalTiling2Keys.text &&
      !checkOuterMetaManifestPin embeddedOuterMetaText badVer &&
      badEntry != Ix.FormalTiling2Keys.text &&
      !checkOuterMetaManifestPin embeddedOuterMetaText badEntry)

end Ep1ClaimKeysChecks

/-! ## 6. `Ix.Cert.MultiStark.Ep1ClaimParity` (17 checks, 144 B `B2M16` `Aggr.pubInput`) -/

namespace Ep1ClaimParityChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

private def mkAddr (tag : UInt8) : Address :=
  ⟨ByteArray.mk (Array.replicate 64 tag)⟩

private def baseClaim : Ix.Claim :=
  .checkEnv
    { spec := mkAddr 0x11, binding := mkAddr 0x22, axioms := none,
      bindingAssumed := false, literalClass := false }
    (mkAddr 0x33) none

private def diffRootClaim : Ix.Claim :=
  .checkEnv
    { spec := mkAddr 0x11, binding := mkAddr 0x22, axioms := none,
      bindingAssumed := false, literalClass := false }
    (mkAddr 0x34) none

private def withAxiomsClaim : Ix.Claim :=
  .checkEnv
    { spec := mkAddr 0x11, binding := mkAddr 0x22, axioms := some (mkAddr 0x44),
      bindingAssumed := false, literalClass := false }
    (mkAddr 0x33) none

private def withAssumptionsClaim : Ix.Claim :=
  .checkEnv
    { spec := mkAddr 0x11, binding := mkAddr 0x22, axioms := none,
      bindingAssumed := false, literalClass := false }
    (mkAddr 0x33) (some (mkAddr 0x55))

private def withBindingAssumedClaim : Ix.Claim :=
  .checkEnv
    { spec := mkAddr 0x11, binding := mkAddr 0x22, axioms := none,
      bindingAssumed := true, literalClass := false }
    (mkAddr 0x33) none

/-- Only the historical EP1 fixtures use two eight-word prefixes. Project
them from the checked full input explicitly here, outside the verifier. -/
private def legacyParity (claim : Ix.Claim) : Bool :=
  let bytes := Ix.Claim.ser claim
  let inputs := Aggr.pubInput ep1Allowed bytes
  let legacy := inputs.extract 0 8 ++ inputs.extract 16 24
  let wire := fun xs => MultiStark.serializeClaims #[Aiur.buildClaim pinnedAggrCEntry xs #[]]
  inputs.size == 32 && (wire inputs).size == 288 && wire inputs != ep1Statement bytes &&
    wire legacy == ep1Statement bytes

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1ClaimParity" do
    itBool "v7 and historical EP1 layouts on baseClaim" (legacyParity baseClaim)
    itBool "v7 and historical EP1 layouts on diffRootClaim" (legacyParity diffRootClaim)
    itBool "v7 and historical EP1 layouts on withAxiomsClaim" (legacyParity withAxiomsClaim)
    itBool "v7 and historical EP1 layouts on withAssumptionsClaim" (legacyParity withAssumptionsClaim)
    itBool "v7 and historical EP1 layouts on withBindingAssumedClaim" (legacyParity withBindingAssumedClaim)
    itBool "1-hop ep1OuterClaims sensitive to root mutation"
      (ep1OuterClaims (Ix.Claim.ser baseClaim) != ep1OuterClaims (Ix.Claim.ser diffRootClaim))
    itBool "1-hop ep1OuterClaims sensitive to axioms mutation"
      (ep1OuterClaims (Ix.Claim.ser baseClaim) != ep1OuterClaims (Ix.Claim.ser withAxiomsClaim))
    itBool "1-hop ep1OuterClaims sensitive to assumptions mutation"
      (ep1OuterClaims (Ix.Claim.ser baseClaim) != ep1OuterClaims (Ix.Claim.ser withAssumptionsClaim))
    itBool "1-hop ep1OuterClaims sensitive to bindingAssumed mutation"
      (ep1OuterClaims (Ix.Claim.ser baseClaim) != ep1OuterClaims (Ix.Claim.ser withBindingAssumedClaim))
    itBool "4-hop ep1Tiling2OuterClaims sensitive to root mutation"
      (ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim) != ep1Tiling2OuterClaims (Ix.Claim.ser diffRootClaim))
    itBool "4-hop ep1Tiling2OuterClaims sensitive to axioms mutation"
      (ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim) != ep1Tiling2OuterClaims (Ix.Claim.ser withAxiomsClaim))
    itBool "4-hop ep1Tiling2OuterClaims sensitive to assumptions mutation"
      (ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim) != ep1Tiling2OuterClaims (Ix.Claim.ser withAssumptionsClaim))
    itBool "4-hop ep1Tiling2OuterClaims sensitive to bindingAssumed mutation"
      (ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim) != ep1Tiling2OuterClaims (Ix.Claim.ser withBindingAssumedClaim))
    itBool "1-hop grounded ep1OuterClaims32 matches ep1OuterClaims"
      (ep1OuterClaims32 (Ix.Claim.ser baseClaim) == ep1OuterClaims (Ix.Claim.ser baseClaim))
    itBool "4-hop grounded ep1Tiling2OuterClaims32 matches ep1Tiling2OuterClaims"
      (ep1Tiling2OuterClaims32 (Ix.Claim.ser baseClaim) == ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim))
    itBool "4-hop terminal claim passes outerClaimOkTiling2Checked"
      (outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims (Ix.Claim.ser baseClaim))
        pinnedAggrCVkDigest.toBytes
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement (Ix.Claim.ser baseClaim))))
    itBool "1-hop outer claim passes outerClaimOkWideWithEntry 0"
      (outerClaimOkWideWithEntry 0
        (ep1OuterClaims (Ix.Claim.ser baseClaim))
        pinnedAggrCVkDigest.toBytes
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement (Ix.Claim.ser baseClaim))))

end Ep1ClaimParityChecks

/-! ## 7. `Ix.Cert.MultiStark.Ep1ProfileSpec` (1 check) -/

private def ep1ProfileSpecCheck : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1ProfileSpec" do
    itBool "OuterProfileWire round-trip and negative controls across all Ep1Profile" (
      Ix.Cert.MultiStark.Ep1Profile.all.all fun p =>
        let w := Ix.Cert.MultiStark.OuterProfileWire.ofProfile p
          Ix.Crypto.Blake2b512.Digest64.zero Ix.Crypto.Blake2b512.Digest64.zero
        match w.encode with
        | .ok bs =>
          bs.size == Ix.Cert.MultiStark.outerProfileWireLen &&
          (match Ix.Cert.MultiStark.OuterProfileWire.decode bs with
            | .ok w' => w' == w | .error _ => false) &&
          (Ix.Cert.MultiStark.OuterProfileWire.decode (bs.push 0x00)).isOk == false &&
          (Ix.Cert.MultiStark.OuterProfileWire.decode (bs.set! 0 0x02)).isOk == false &&
          (Ix.Cert.MultiStark.OuterProfileWire.decode (bs.set! 2 0x01)).isOk == false &&
          (Ix.Cert.MultiStark.OuterProfileWire.decode (bs.set! 5 0x11)).isOk == false &&
          (Ix.Cert.MultiStark.OuterProfileWire.decode (bs.set! 8 0x80)).isOk == false
        | .error _ => false)

/-! ## 8. `Ix.Cert.MultiStark.Ep1PureVerifier` (3 checks) -/

private def ep1PureVerifierSpec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Ep1PureVerifier" do
    itBool "balanced HeaderParams is admitted EP1 profile"
      ((Ix.Cert.MultiStark.Ep1PureVerifier.HeaderParams.mk 4 0 8 3 58 0 28).isAdmittedEp1Profile == true)
    itBool "compact HeaderParams is admitted EP1 profile"
      ((Ix.Cert.MultiStark.Ep1PureVerifier.HeaderParams.mk 4 0 8 3 55 0 30).isAdmittedEp1Profile == true)
    itBool "fast HeaderParams is rejected as pinned EP1 profile"
      ((Ix.Cert.MultiStark.Ep1PureVerifier.HeaderParams.mk 4 0 8 3 62 0 24).isAdmittedEp1Profile == false)

/-! ## 9. `Ix.Cert.MultiStark.LookupsPlain` (8 checks) -/

namespace LookupsPlainChecks

open Ix.Cert.MultiStark

private def f30PublicInZerosCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .main .current 0, .publicInput 6, .sub 0 1],
    zeros := #[2], lookups := #[] }

private def f30UnusedPublicBeforeZeroCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.publicInput 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30UnusedStage2BeforeZeroCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30PlainZeroTrailingPublicCircuit : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0, .isTransition, .mul 0 1, .publicInput 0],
    zeros := #[2], lookups := #[] }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.LookupsPlain" do
    itBool "checkCompilerContexts rejects Public(6) in zeros"
      ((checkCompilerContexts f30PublicInZerosCircuit).isOk == false)
    itBool "checkConstraintsPlain rejects Public(6) in zeros"
      (checkConstraintsPlain f30PublicInZerosCircuit == false)
    itBool "checkCompilerContexts rejects unused Public(0) before zero"
      ((checkCompilerContexts f30UnusedPublicBeforeZeroCircuit).isOk == false)
    itBool "checkConstraintsPlain rejects unused Public(0) before zero"
      (checkConstraintsPlain f30UnusedPublicBeforeZeroCircuit == false)
    itBool "checkCompilerContexts rejects unused Stage2(0) before zero"
      ((checkCompilerContexts f30UnusedStage2BeforeZeroCircuit).isOk == false)
    itBool "checkConstraintsPlain rejects unused Stage2(0) before zero"
      (checkConstraintsPlain f30UnusedStage2BeforeZeroCircuit == false)
    itBool "checkCompilerContexts accepts plain zero with trailing Public(0)"
      ((checkCompilerContexts f30PlainZeroTrailingPublicCircuit).isOk == true)
    itBool "checkConstraintsPlain accepts plain zero with trailing Public(0)"
      (checkConstraintsPlain f30PlainZeroTrailingPublicCircuit == true)

end LookupsPlainChecks

/-! ## 10. `Ix.Cert.MultiStark.OuterTiling2Meta` (12 checks) -/

namespace OuterTiling2MetaChecks

open Ix.Cert.MultiStark.OuterTiling2Meta

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.OuterTiling2Meta" do
    itBool "hop1VkBytes matches pinned hex"
      (bytesToHex committedOuterMeta.hopPins[0]!.vkDigest ==
        "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1")
    itBool "hop2VkBytes matches pinned hex"
      (bytesToHex committedOuterMeta.hopPins[1]!.vkDigest ==
        "1476274568a7c61824ea1d936dfc990783ee443283e0be9f88e53f8fd333c2be")
    itBool "hop3VkBytes matches pinned hex"
      (bytesToHex committedOuterMeta.hopPins[2]!.vkDigest ==
        "a08cb2a4cbc97d564d094d0e2d4fb13b9d18ccbb1bb5fd720ad65e258ffcac76")
    itBool "committedMetaBlake3Bytes matches pinned hex"
      (bytesToHex committedManifest.metaDigest ==
        "ed9c8201dd591b5995d2aebfc5d66e9f92c222a41e06de3be255ace669e82a6c")
    itBool "committedOuterMeta.validate succeeds"
      committedOuterMeta.validate.isOk
    itBool "committedManifest.validate succeeds"
      committedManifest.validate.isOk
    itBool "encodeTiling2Meta/decodeTiling2Meta round-trips" (
      match encodeTiling2Meta committedOuterMeta >>= decodeTiling2Meta with
      | .ok m => m == committedOuterMeta
      | .error _ => false)
    itBool "encodeArtifactPin/decodeArtifactPin round-trips committedManifest" (
      match encodeArtifactPin (.tiling2Manifest committedManifest) >>= decodeArtifactPin with
      | .ok (.tiling2Manifest m) => m == committedManifest
      | _ => false)
    itBool "encoded tiling2 meta carries artifactPinHeader"
      ((encodeTiling2Meta committedOuterMeta |>.toOption.map isArtifactPinHeader) == some true)
    itBool "decodeTiling2Meta rejects trailing byte"
      ((encodeTiling2Meta committedOuterMeta >>= fun b => decodeTiling2Meta (b.push 0x00)).isOk == false)
    itBool "artifactPinHeader equals E9 12 00 06"
      (artifactPinHeader == ⟨#[0xE9, 0x12, 0x00, 0x06]⟩)
    itBool "decodeArtifactPin rejects wrong tag E9 11 00 06"
      ((decodeArtifactPin (⟨#[0xE9, 0x11, 0x00, 0x06]⟩)).isOk == false)

end OuterTiling2MetaChecks

/-! ## 11. `Ix.Cert.MultiStark.PinnedProductionVerifier` (36 checks) -/

namespace PinnedProductionVerifierChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark.PinnedVerifier

private def mkTestConst (n : Nat) : Node Goldilocks :=
  Node.const (Goldilocks.ofNat n)

private def mkTestMainVar (col : Nat) : Node Goldilocks :=
  Node.var ⟨.main, false, col⟩

private def mkTestPrepVar (col : Nat) : Node Goldilocks :=
  Node.var ⟨.preprocessed, false, col⟩

private def testRustUnsegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestMainVar 0,
          mkTestMainVar 1,
          mkTestMainVar 2,
          Node.neg 4
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] } }

private def testWideStageUnsegRom1 : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestMainVar 0,
          Node.sub 0 1,
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestPrepVar 0,
          mkTestMainVar 1
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] } }

private def testSegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 3
    lookupGroupSize := 1
    lookupPrefixLen := 10
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestConst MEMSEG_CHANNEL,
          mkTestMainVar 0,
          mkTestMainVar 1,
          mkTestMainVar 2,
          mkTestMainVar 3,
          Node.neg 3,
          Node.neg 4,
          Node.add 5 1,
          Node.var ⟨.main, true, 1⟩,
          Node.var ⟨.main, true, 2⟩,
          Node.isTransition,
          Node.sub 4 1,
          Node.mul 4 13,
          Node.sub 1 4,
          Node.mul 3 15,
          Node.mul 12 10,
          Node.mul 17 13,
          Node.sub 11 5,
          Node.sub 19 1,
          Node.mul 17 20
        ]
        zeros := #[14, 16, 18, 21]
        lookups := #[
          { multiplicity := 7, args := #[0, 1, 5, 6] },
          { multiplicity := 4, args := #[2, 1, 5] },
          { multiplicity := 8, args := #[2, 1, 9] }
        ] } }

private def mkTestKeyWithParams (p : KeyParams) (c : KeyCircuit) : Key :=
  let hasPrep := c.preprocessedHeight != 0
  { vkDigest := default
    params := p
    circuits := #[c]
    preprocessedCommit := if hasPrep then some #[default] else none
    preprocessedIndices := #[if hasPrep then some 0 else none] }

private def mkTestKey (c : KeyCircuit) : Key :=
  mkTestKeyWithParams
    { logBlowup := 2
      capHeight := 0
      logFinalPolyLen := 0
      maxLogArity := 1
      numQueries := 128
      commitPowBits := 0
      queryPowBits := 20
      stage1Pinning := true } c

private def mkTestPinnedBatch (numShards : Nat) (logDeg : Nat := 4) : PinnedBatch :=
  let hdr : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest :=
    { active := #[true]
      stage1Commit := default
      logDegrees := #[logDeg]
      claims := #[] }
  let sp : Cryptix.CertiFRI.P3.Wire.ShardProof :=
    ⟨#[true], default, default, default, #[], #[logDeg], #[], #[], #[], #[],
      { commitPhaseCommits := #[]
        commitPowWitnesses := #[]
        inputOpenings := #[]
        commitPhaseOpenings := #[]
        finalPoly := #[]
        queryPowWitness := Goldilocks.zero }⟩
  { batch :=
      { preamble :=
          { headers := Array.replicate numShards hdr
            messages := #[] }
        proofs := Array.replicate numShards sp }
    pinned := #[] }

private def testPeriodicCompactCircuit : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestPrepVar 0,
          mkTestPrepVar 2,
          mkTestPrepVar 3,
          mkTestMainVar 0,
          mkTestMainVar 1,
          Node.mul 1 4,
          Node.sub 0 6
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] } }

private def testReadOnlyFixedTableCircuit : KeyCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 3,
          mkTestPrepVar 0,
          mkTestPrepVar 1,
          mkTestMainVar 0,
          Node.neg 3
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] } }

private def ep1BalancedParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 58, commitPowBits := 0, queryPowBits := 28, stage1Pinning := true }

private def ep1CompactParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 55, commitPowBits := 0, queryPowBits := 30, stage1Pinning := true }

private def ep1FastParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 62, commitPowBits := 0, queryPowBits := 24, stage1Pinning := true }

private def testSimpleCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph := { nodes := #[mkTestMainVar 0], zeros := #[], lookups := #[] } }

private def mkTestOverLookupRowsCircuit (_ : Unit) : KeyCircuit :=
  let longLk : Lookup := { multiplicity := 0, args := Array.replicate 1024 0 }
  let shortLk : Lookup := { multiplicity := 0, args := #[0] }
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph := {
      nodes := #[mkTestMainVar 0]
      zeros := #[]
      lookups := #[longLk] ++ Array.replicate 65534 shortLk } }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.PinnedProductionVerifier" do
    itBool "detects Rust unsegmented ROM pull"
      (circuitHasUnsegmentedRomPull testRustUnsegRom1 == true)
    itBool "detects WideStage unsegmented ROM pull"
      (circuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true)
    itBool "does not flag segmented MEMSEG=16 ROM"
      (circuitHasUnsegmentedRomPull testSegRom1 == false)
    itBool "rejects Rust unsegmented ROM at 2 shards"
      (validateIxPreamble (mkTestKey testRustUnsegRom1) (mkTestPinnedBatch 2) true == false)
    itBool "accepts Rust unsegmented ROM at 1 shard"
      (validateIxPreamble (mkTestKey testRustUnsegRom1) (mkTestPinnedBatch 1) true == true)
    itBool "rejects WideStage unsegmented ROM at 2 shards"
      (validateIxPreamble (mkTestKey testWideStageUnsegRom1) (mkTestPinnedBatch 2) true == false)
    itBool "accepts WideStage unsegmented ROM at 1 shard"
      (validateIxPreamble (mkTestKey testWideStageUnsegRom1) (mkTestPinnedBatch 1) true == true)
    itBool "accepts segmented MEMSEG=16 ROM at 2 shards"
      (validateIxPreamble (mkTestKey testSegRom1) (mkTestPinnedBatch 2) true == true)
    itBool "detects Periodic.Compact unsegmented ROM pull"
      (circuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true)
    itBool "rejects Periodic.Compact at 2 shards"
      (validateIxPreamble (mkTestKey testPeriodicCompactCircuit) (mkTestPinnedBatch 2) true == false)
    itBool "accepts Periodic.Compact at 1 shard"
      (validateIxPreamble (mkTestKey testPeriodicCompactCircuit) (mkTestPinnedBatch 1) true == true)
    itBool "does not flag read-only fixed table"
      (circuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false)
    itBool "accepts read-only fixed table at 2 shards"
      (validateIxPreamble (mkTestKey testReadOnlyFixedTableCircuit) (mkTestPinnedBatch 2) true == true)
    itBool "runtimeListSize? standard preset is some 5"
      (runtimeListSize? (mkTestKey testSimpleCircuit).params false == some 5)
    itBool "runtimeListSize? ep1Balanced is some 8"
      (runtimeListSize? ep1BalancedParams false == some 8)
    itBool "runtimeListSize? ep1Compact is some 10"
      (runtimeListSize? ep1CompactParams false == some 10)
    itBool "runtimeListSize? ep1Fast is none (strict)"
      (runtimeListSize? ep1FastParams false == none)
    itBool "runtimeListSize? ep1Fast is none (allowBelowFloor)"
      (runtimeListSize? ep1FastParams true == none)
    itBool "keyAdmissionOkRuntime accepts standard preset"
      (keyAdmissionOkRuntime (mkTestKey testSimpleCircuit) false == true)
    itBool "keyAdmissionOkRuntime accepts ep1Balanced"
      (keyAdmissionOkRuntime (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit) false == true)
    itBool "keyAdmissionOkRuntime accepts ep1Compact"
      (keyAdmissionOkRuntime (mkTestKeyWithParams ep1CompactParams testSimpleCircuit) false == true)
    itBool "keyAdmissionOkRuntime rejects ep1Fast (strict)"
      (keyAdmissionOkRuntime (mkTestKeyWithParams ep1FastParams testSimpleCircuit) false == false)
    itBool "keyAdmissionOkRuntime rejects ep1Fast (allowBelowFloor)"
      (keyAdmissionOkRuntime (mkTestKeyWithParams ep1FastParams testSimpleCircuit) true == false)
    itBool "runtimeProfile standard listSize == 5"
      ((runtimeProfile (mkTestKey testSimpleCircuit)).listSize == 5)
    itBool "runtimeProfile ep1Balanced listSize == 8"
      ((runtimeProfile (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit)).listSize == 8)
    itBool "runtimeProfile ep1Compact listSize == 10"
      ((runtimeProfile (mkTestKeyWithParams ep1CompactParams testSimpleCircuit)).listSize == 10)
    itBool "runtimeProfile standard satisfies Admissible.pinningOk" (
      match (mkTestKey testSimpleCircuit).toPinnedSystem with
      | some sys =>
        let p := runtimeProfile (mkTestKey testSimpleCircuit)
        Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
      | none => false)
    itBool "runtimeProfile ep1Balanced satisfies Admissible.pinningOk" (
      match (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit).toPinnedSystem with
      | some sys =>
        let p := runtimeProfile (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit)
        Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
      | none => false)
    itBool "runtimeProfile ep1Compact satisfies Admissible.pinningOk" (
      match (mkTestKeyWithParams ep1CompactParams testSimpleCircuit).toPinnedSystem with
      | some sys =>
        let p := runtimeProfile (mkTestKeyWithParams ep1CompactParams testSimpleCircuit)
        Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
      | none => false)
    itBool "keyAdmissionOkRuntime rejects mainWidth == 0"
      (keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with mainWidth := 0 }) false == false)
    itBool "keyAdmissionOkRuntime rejects prepHeight == 2^31"
      (keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
        preprocessedWidth := 1, preprocessedHeight := 2 ^ 31 }) false == false)
    itBool "keyAdmissionOkRuntime rejects Stage2 in zeros"
      (keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
        graph := { nodes := #[Node.var ⟨.stage2, false, 0⟩], zeros := #[0], lookups := #[] } }) false == false)
    itBool "keyAdmissionOkRuntime rejects zetaBound > ROUND_BUDGET" (
      let zetaNodes : Array (Node Goldilocks) := Id.run do
        let mut ns : Array (Node Goldilocks) := #[mkTestMainVar 0]
        for i in [0:31] do
          ns := ns.push (Node.mul i i)
        return ns
      keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
        lookupPrefixLen := 0,
        graph := { nodes := zetaNodes, zeros := #[], lookups := #[] } }) false == false)
    itBool "over-lookupRowsBudget circuit passes keyAdmissionOkRuntime"
      (keyAdmissionOkRuntime (mkTestKey (mkTestOverLookupRowsCircuit ())) false == true)
    itBool "over-lookupRowsBudget batch (512 shards, logDeg=30) rejected by validateIxPreamble"
      (validateIxPreamble (mkTestKey (mkTestOverLookupRowsCircuit ())) (mkTestPinnedBatch 512 30) false == false)
    itBool "over-lookupRowsBudget batch (1 shard, logDeg=10) accepted by validateIxPreamble"
      (validateIxPreamble (mkTestKey (mkTestOverLookupRowsCircuit ())) (mkTestPinnedBatch 1 10) false == true)

end PinnedProductionVerifierChecks

/-! ## 12. `Ix.Cert.MultiStark.PinnedVerifier` (27 checks) -/

namespace PinnedVerifierChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Pinned

private def mkTestConst (n : Nat) : Stark.Node Goldilocks :=
  .const (Goldilocks.ofNat n)

private def mkTestMainVar (col : Nat) : Stark.Node Goldilocks :=
  .var ⟨.main, false, col⟩

private def mkTestPrepVar (col : Nat) : Stark.Node Goldilocks :=
  .var ⟨.preprocessed, false, col⟩

private def testRustUnsegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestMainVar 0,
          mkTestMainVar 1,
          mkTestMainVar 2,
          .neg 4
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] } }

private def testWideStageUnsegRom1 : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestMainVar 0,
          .sub 0 1,
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestPrepVar 0,
          mkTestMainVar 1
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] } }

private def testSegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 3
    lookupGroupSize := 1
    lookupPrefixLen := 10
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestConst Ix.Cert.MultiStark.MEMSEG_CHANNEL,
          mkTestMainVar 0,
          mkTestMainVar 1,
          mkTestMainVar 2,
          mkTestMainVar 3,
          .neg 3,
          .neg 4,
          .add 5 1,
          .var ⟨.main, true, 1⟩,
          .var ⟨.main, true, 2⟩,
          .isTransition,
          .sub 4 1,
          .mul 4 13,
          .sub 1 4,
          .mul 3 15,
          .mul 12 10,
          .mul 17 13,
          .sub 11 5,
          .sub 19 1,
          .mul 17 20
        ]
        zeros := #[14, 16, 18, 21]
        lookups := #[
          { multiplicity := 7, args := #[0, 1, 5, 6] },
          { multiplicity := 4, args := #[2, 1, 5] },
          { multiplicity := 8, args := #[2, 1, 9] }
        ] } }

private def testCallPullCircuit (k : Nat) (prepHeight : Nat := 0) : KeyCircuit :=
  let nodes : Array (Stark.Node Goldilocks) :=
    if prepHeight == 0 then #[
      mkTestConst CALL_CHANNEL,
      mkTestMainVar 0,
      .neg 1
    ] else #[
      mkTestConst CALL_CHANNEL,
      mkTestPrepVar 0,
      mkTestMainVar 0,
      .neg 2
    ]
  let lookups : Array Stark.Lookup :=
    if prepHeight == 0 then
      Array.replicate k { multiplicity := 2, args := #[0, 1] }
    else
      Array.replicate k { multiplicity := 3, args := #[0, 1] }
  { mainWidth := max 1 k
    preprocessedWidth := if prepHeight == 0 then 0 else 1
    preprocessedHeight := prepHeight
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph := { nodes, zeros := #[], lookups } }

private def testVecRomCircuit (w k : Nat) (segmented : Bool) : KeyCircuit :=
  let stride := w + 2
  let mainW := 1 + k * stride
  if !segmented then
    let nodes : Array (Stark.Node Goldilocks) := #[
      mkTestConst ROM_CHANNEL,
      mkTestConst w,
      mkTestMainVar 0,
      .neg 2
    ]
    let romArgs := #[0, 1, 2] ++ Array.replicate w 2
    let lookups : Array Stark.Lookup := Array.replicate k { multiplicity := 3, args := romArgs }
    { mainWidth := mainW, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0,
      graph := { nodes, zeros := #[], lookups } }
  else Id.run do
    let mut nodes : Array (Stark.Node Goldilocks) := #[
      mkTestConst ROM_CHANNEL,
      mkTestConst w,
      mkTestConst Ix.Cert.MultiStark.MEMSEG_CHANNEL,
      mkTestConst 1,
      mkTestConst k,
      mkTestMainVar 0,
      .var ⟨.main, true, 0⟩,
      .isTransition
    ]
    let mut lookups : Array Stark.Lookup := #[]
    let mut zeros : Array Nat := #[]
    let mut activeIds : Array Nat := #[]
    let mut endAddrId : Nat := 5
    for l in [0:k] do
      let cCol := 1 + l * stride
      let aCol := cCol + 1
      let cId := nodes.size; nodes := nodes.push (mkTestMainVar cCol)
      let aId := nodes.size; nodes := nodes.push (mkTestMainVar aCol)
      activeIds := activeIds.push aId
      let ncId := nodes.size; nodes := nodes.push (.neg cId)
      let laneAddrId ←
        if l == 0 then pure 5
        else
          let lConst := nodes.size; nodes := nodes.push (mkTestConst l)
          let la := nodes.size; nodes := nodes.push (.add 5 lConst)
          pure la
      let mut rArgs : Array Nat := #[0, 1, laneAddrId]
      for j in [0:w] do
        let pId := nodes.size; nodes := nodes.push (mkTestMainVar (aCol + 1 + j))
        rArgs := rArgs.push pId
      lookups := lookups.push { multiplicity := ncId, args := rArgs }
      let nextEnd := nodes.size; nodes := nodes.push (.add endAddrId aId)
      endAddrId := nextEnd
      let aSub1 := nodes.size; nodes := nodes.push (.sub aId 3)
      let zBool := nodes.size; nodes := nodes.push (.mul aId aSub1)
      let oneSubA := nodes.size; nodes := nodes.push (.sub 3 aId)
      let zCnt := nodes.size; nodes := nodes.push (.mul cId oneSubA)
      zeros := zeros.push zBool |>.push zCnt
    let a0 := activeIds[0]!
    let na0 := nodes.size; nodes := nodes.push (.neg a0)
    lookups := lookups.push { multiplicity := a0, args := #[2, 1, 5] }
    lookups := lookups.push { multiplicity := na0, args := #[2, 1, endAddrId] }
    for l in [0:(k - 1)] do
      let oneSubCur := nodes.size; nodes := nodes.push (.sub 3 activeIds[l]!)
      let zPref := nodes.size; nodes := nodes.push (.mul activeIds[l + 1]! oneSubCur)
      zeros := zeros.push zPref
    let a0Next := nodes.size; nodes := nodes.push (.var ⟨.main, true, 2⟩)
    let trA0Next := nodes.size; nodes := nodes.push (.mul 7 a0Next)
    let lastSub1 := nodes.size; nodes := nodes.push (.sub activeIds[k - 1]! 3)
    let zCont := nodes.size; nodes := nodes.push (.mul trA0Next lastSub1)
    let baseDiff := nodes.size; nodes := nodes.push (.sub 6 5)
    let baseStep := nodes.size; nodes := nodes.push (.sub baseDiff 4)
    let zStep := nodes.size; nodes := nodes.push (.mul trA0Next baseStep)
    zeros := zeros.push zCont |>.push zStep
    return {
      mainWidth := mainW
      preprocessedWidth := 0
      preprocessedHeight := 0
      maxConstraintDegree := 2
      lookupGroupSize := 1
      lookupPrefixLen := 0
      graph := { nodes, zeros, lookups }
    }

private def mkTestKey (c : KeyCircuit) : Key :=
  { vkDigest := default
    params := ⟨2, 0, 0, 1, 128, 0, 20, true⟩
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

private def testPeriodicCompactCircuit : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestPrepVar 0,
          mkTestPrepVar 2,
          mkTestPrepVar 3,
          mkTestMainVar 0,
          mkTestMainVar 1,
          .mul 1 4,
          .sub 0 6
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] } }

private def testReadOnlyFixedTableCircuit : KeyCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 3,
          mkTestPrepVar 0,
          mkTestPrepVar 1,
          mkTestMainVar 0,
          .neg 3
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] } }

private def testF30PublicInZerosCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[mkTestMainVar 0, .pub 6, .sub 0 1]
        zeros := #[2]
        lookups := #[] } }

private def testF30UnusedPublicBeforeZeroCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[.pub 0, mkTestMainVar 0]
        zeros := #[1]
        lookups := #[] } }

private def testF30UnusedStage2BeforeZeroCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[.var ⟨.stage2, false, 0⟩, mkTestMainVar 0]
        zeros := #[1]
        lookups := #[] } }

private def testF30PlainZeroTrailingPublicCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph :=
      { nodes := #[mkTestMainVar 0, .pub 0]
        zeros := #[0]
        lookups := #[] } }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.PinnedVerifier" do
    itBool "keyCircuitHasUnsegmentedRomPull detects Rust unsegmented ROM"
      (keyCircuitHasUnsegmentedRomPull testRustUnsegRom1 == true)
    itBool "keyCircuitHasUnsegmentedRomPull detects WideStage unsegmented ROM"
      (keyCircuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true)
    itBool "keyCircuitHasUnsegmentedRomPull ignores segmented ROM"
      (keyCircuitHasUnsegmentedRomPull testSegRom1 == false)
    itBool "messagesOk rejects Rust unsegmented ROM at 2 shards"
      (messagesOk (mkTestKey testRustUnsegRom1) 2 #[] == false)
    itBool "messagesOk accepts Rust unsegmented ROM at 1 shard"
      (messagesOk (mkTestKey testRustUnsegRom1) 1 #[] == true)
    itBool "messagesOk rejects WideStage unsegmented ROM at 2 shards"
      (messagesOk (mkTestKey testWideStageUnsegRom1) 2 #[] == false)
    itBool "messagesOk accepts WideStage unsegmented ROM at 1 shard"
      (messagesOk (mkTestKey testWideStageUnsegRom1) 1 #[] == true)
    itBool "messagesOk accepts segmented ROM at 2 shards"
      (messagesOk (mkTestKey testSegRom1) 2 #[] == true)
    itBool "keyCircuitRowWeight 0-lane CALL-pull == 1"
      (keyCircuitRowWeight (testCallPullCircuit 0) == 1)
    itBool "keyCircuitRowWeight 1-lane CALL-pull == 1"
      (keyCircuitRowWeight (testCallPullCircuit 1) == 1)
    itBool "keyCircuitRowWeight 4-lane CALL-pull == 4"
      (keyCircuitRowWeight (testCallPullCircuit 4) == 4)
    itBool "keyCircuitRowWeight 8-lane CALL-pull with prepHeight == 8"
      (keyCircuitRowWeight (testCallPullCircuit 8 65536) == 8)
    itBool "keyCircuitRowWeight segmented VecRom(4,8) == 8"
      (keyCircuitRowWeight (testVecRomCircuit 4 8 true) == 8)
    itBool "keyCircuitRowWeight unsegmented VecRom(8,4) == 4"
      (keyCircuitRowWeight (testVecRomCircuit 8 4 false) == 4)
    itBool "keyCircuitHasUnsegmentedRomPull detects Periodic.Compact"
      (keyCircuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true)
    itBool "messagesOk rejects Periodic.Compact at 2 shards"
      (messagesOk (mkTestKey testPeriodicCompactCircuit) 2 #[] == false)
    itBool "messagesOk accepts Periodic.Compact at 1 shard"
      (messagesOk (mkTestKey testPeriodicCompactCircuit) 1 #[] == true)
    itBool "keyCircuitHasUnsegmentedRomPull ignores read-only fixed table"
      (keyCircuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false)
    itBool "messagesOk accepts read-only fixed table at 2 shards"
      (messagesOk (mkTestKey testReadOnlyFixedTableCircuit) 2 #[] == true)
    itBool "keyAdmissionOk rejects Public(6) in zeros"
      (keyAdmissionOk (mkTestKey testF30PublicInZerosCircuit) == false)
    itBool "keyOk rejects Public(6) in zeros"
      (keyOk (mkTestKey testF30PublicInZerosCircuit) == false)
    itBool "keyAdmissionOk rejects unused Public(0) before zero"
      (keyAdmissionOk (mkTestKey testF30UnusedPublicBeforeZeroCircuit) == false)
    itBool "keyOk rejects unused Public(0) before zero"
      (keyOk (mkTestKey testF30UnusedPublicBeforeZeroCircuit) == false)
    itBool "keyAdmissionOk rejects unused Stage2(0) before zero"
      (keyAdmissionOk (mkTestKey testF30UnusedStage2BeforeZeroCircuit) == false)
    itBool "keyOk rejects unused Stage2(0) before zero"
      (keyOk (mkTestKey testF30UnusedStage2BeforeZeroCircuit) == false)
    itBool "keyAdmissionOk accepts plain zero with trailing Public(0)"
      (keyAdmissionOk (mkTestKey testF30PlainZeroTrailingPublicCircuit) == true)
    itBool "keyOk accepts plain zero with trailing Public(0)"
      (keyOk (mkTestKey testF30PlainZeroTrailingPublicCircuit) == true)

end PinnedVerifierChecks

/-! ## 13. `Ix.Cert.MultiStark.Preamble` (21 checks) -/

namespace PreambleChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark

private def testRustUnsegRom1 : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 6
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .main .current 0,
      GraphNode.var .main .current 1,
      GraphNode.var .main .current 2,
      GraphNode.neg 4
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] }

private def testWideStageUnsegRom1 : SysCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 7
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 0),
      GraphNode.var .main .current 0,
      GraphNode.sub 0 1,
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .preprocessed .current 0,
      GraphNode.var .main .current 1
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] }

private def testSegRom1 : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 10
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.const (Goldilocks.ofNat MEMSEG_CHANNEL),
      GraphNode.var .main .current 0,
      GraphNode.var .main .current 1,
      GraphNode.var .main .current 2,
      GraphNode.var .main .current 3,
      GraphNode.neg 3,
      GraphNode.neg 4,
      GraphNode.add 5 1,
      GraphNode.var .main .next 1,
      GraphNode.var .main .next 2,
      GraphNode.isTransition,
      GraphNode.sub 4 1,
      GraphNode.mul 4 13,
      GraphNode.sub 1 4,
      GraphNode.mul 3 15,
      GraphNode.mul 12 10,
      GraphNode.mul 17 13,
      GraphNode.sub 11 5,
      GraphNode.sub 19 1,
      GraphNode.mul 17 20
    ]
    zeros := #[14, 16, 18, 21]
    lookups := #[
      { multiplicity := 7, args := #[0, 1, 5, 6] },
      { multiplicity := 4, args := #[2, 1, 5] },
      { multiplicity := 8, args := #[2, 1, 9] }
    ] }

private def testCallPullSysCircuit (k : Nat) (prepHeight : Nat := 0) : SysCircuit :=
  let nodes : Array GraphNode :=
    if prepHeight == 0 then #[
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .main .current 0,
      GraphNode.neg 1
    ] else #[
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .preprocessed .current 0,
      GraphNode.var .main .current 0,
      GraphNode.neg 2
    ]
  let lookups : Array CompiledLookup :=
    if prepHeight == 0 then
      Array.replicate k { multiplicity := 2, args := #[0, 1] }
    else
      Array.replicate k { multiplicity := 3, args := #[0, 1] }
  { mainWidth := max 1 k
    preprocessedWidth := if prepHeight == 0 then 0 else 1
    preprocessedHeight := prepHeight
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes, zeros := #[], lookups }

private def testVecRomSysCircuit (w k : Nat) (segmented : Bool) : SysCircuit :=
  let stride := w + 2
  let mainW := 1 + k * stride
  if !segmented then
    let nodes : Array GraphNode := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat w),
      GraphNode.var .main .current 0,
      GraphNode.neg 2
    ]
    let romArgs := #[0, 1, 2] ++ Array.replicate w 2
    let lookups : Array CompiledLookup := Array.replicate k { multiplicity := 3, args := romArgs }
    { mainWidth := mainW, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[], lookups }
  else Id.run do
    let mut nodes : Array GraphNode := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat w),
      GraphNode.const (Goldilocks.ofNat MEMSEG_CHANNEL),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.const (Goldilocks.ofNat k),
      GraphNode.var .main .current 0,
      GraphNode.var .main .next 0,
      GraphNode.isTransition
    ]
    let mut lookups : Array CompiledLookup := #[]
    let mut zeros : Array Nat := #[]
    let mut activeIds : Array Nat := #[]
    let mut endAddrId : Nat := 5
    for l in [0:k] do
      let cCol := 1 + l * stride
      let aCol := cCol + 1
      let cId := nodes.size; nodes := nodes.push (.var .main .current cCol)
      let aId := nodes.size; nodes := nodes.push (.var .main .current aCol)
      activeIds := activeIds.push aId
      let ncId := nodes.size; nodes := nodes.push (.neg cId)
      let laneAddrId ←
        if l == 0 then pure 5
        else
          let lConst := nodes.size; nodes := nodes.push (.const (Goldilocks.ofNat l))
          let la := nodes.size; nodes := nodes.push (.add 5 lConst)
          pure la
      let mut rArgs : Array Nat := #[0, 1, laneAddrId]
      for j in [0:w] do
        let pId := nodes.size; nodes := nodes.push (.var .main .current (aCol + 1 + j))
        rArgs := rArgs.push pId
      lookups := lookups.push { multiplicity := ncId, args := rArgs }
      let nextEnd := nodes.size; nodes := nodes.push (.add endAddrId aId)
      endAddrId := nextEnd
      let aSub1 := nodes.size; nodes := nodes.push (.sub aId 3)
      let zBool := nodes.size; nodes := nodes.push (.mul aId aSub1)
      let oneSubA := nodes.size; nodes := nodes.push (.sub 3 aId)
      let zCnt := nodes.size; nodes := nodes.push (.mul cId oneSubA)
      zeros := zeros.push zBool |>.push zCnt
    let a0 := activeIds[0]!
    let na0 := nodes.size; nodes := nodes.push (.neg a0)
    lookups := lookups.push { multiplicity := a0, args := #[2, 1, 5] }
    lookups := lookups.push { multiplicity := na0, args := #[2, 1, endAddrId] }
    for l in [0:(k - 1)] do
      let oneSubCur := nodes.size; nodes := nodes.push (.sub 3 activeIds[l]!)
      let zPref := nodes.size; nodes := nodes.push (.mul activeIds[l + 1]! oneSubCur)
      zeros := zeros.push zPref
    let a0Next := nodes.size; nodes := nodes.push (.var .main .next 2)
    let trA0Next := nodes.size; nodes := nodes.push (.mul 7 a0Next)
    let lastSub1 := nodes.size; nodes := nodes.push (.sub activeIds[k - 1]! 3)
    let zCont := nodes.size; nodes := nodes.push (.mul trA0Next lastSub1)
    let baseDiff := nodes.size; nodes := nodes.push (.sub 6 5)
    let baseStep := nodes.size; nodes := nodes.push (.sub baseDiff 4)
    let zStep := nodes.size; nodes := nodes.push (.mul trA0Next baseStep)
    zeros := zeros.push zCont |>.push zStep
    return {
      mainWidth := mainW
      preprocessedWidth := 0
      preprocessedHeight := 0
      maxConstraintDegree := 2
      lookupGroupSize := 1
      lookupPrefixLen := 0
      nodes, zeros, lookups
    }

private def mkTestSys (c : SysCircuit) : StarkSystem :=
  let circuits := #[c]
  let hasPrep := c.preprocessedHeight != 0
  { vkDigest := computeVkDigest circuits
    params :=
      { logBlowup := 2
        capHeight := 0
        logFinalPolyLen := 0
        maxLogArity := 1
        numQueries := 128
        commitPowBits := 0
        queryPowBits := 20 }
    circuits
    preprocessedCommit := if hasPrep then some #[default] else none
    preprocessedIndices := #[if hasPrep then some 0 else none] }

private def mkTestBatch (numShards : Nat) : BatchProof :=
  let hdr : ShardHeader :=
    { active := #[true]
      stage1Trace := #[default]
      logDegrees := #[4]
      claims := #[] }
  let sp : ShardProof :=
    { active := #[true]
      commitments := default
      intermediateAccumulators := #[]
      logDegrees := #[4]
      openingProof :=
        { commitPhaseCommits := #[]
          commitPowWitnesses := #[]
          inputOpenings := #[]
          commitPhaseOpenings := #[]
          finalPoly := #[]
          queryPowWitness := default }
      quotientOpenedValues := #[]
      preprocessedOpenedValues := none
      stage1OpenedValues := #[]
      stage2OpenedValues := #[] }
  { preamble :=
      { headers := Array.replicate numShards hdr
        messages := #[] }
    proofs := Array.replicate numShards sp }

private def testPeriodicCompactCircuit : SysCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 8
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 0),
      GraphNode.var .preprocessed .current 0,
      GraphNode.var .preprocessed .current 2,
      GraphNode.var .preprocessed .current 3,
      GraphNode.var .main .current 0,
      GraphNode.var .main .current 1,
      GraphNode.mul 1 4,
      GraphNode.sub 0 6
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] }

private def testReadOnlyFixedTableCircuit : SysCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 5
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 3),
      GraphNode.var .preprocessed .current 0,
      GraphNode.var .preprocessed .current 1,
      GraphNode.var .main .current 0,
      GraphNode.neg 3
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Preamble" do
    itBool "circuitHasUnsegmentedRomPull detects Rust unsegmented ROM"
      (circuitHasUnsegmentedRomPull testRustUnsegRom1 == true)
    itBool "circuitHasUnsegmentedRomPull detects WideStage unsegmented ROM"
      (circuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true)
    itBool "circuitHasUnsegmentedRomPull ignores segmented ROM"
      (circuitHasUnsegmentedRomPull testSegRom1 == false)
    itBool "validatePreamble rejects Rust unsegmented ROM at 2 shards"
      (validatePreamble (mkTestSys testRustUnsegRom1) (mkTestBatch 2) == false)
    itBool "validatePreamble accepts Rust unsegmented ROM at 1 shard"
      (validatePreamble (mkTestSys testRustUnsegRom1) (mkTestBatch 1) == true)
    itBool "validatePreamble rejects WideStage unsegmented ROM at 2 shards"
      (validatePreamble (mkTestSys testWideStageUnsegRom1) (mkTestBatch 2) == false)
    itBool "validatePreamble accepts WideStage unsegmented ROM at 1 shard"
      (validatePreamble (mkTestSys testWideStageUnsegRom1) (mkTestBatch 1) == true)
    itBool "validatePreamble accepts segmented ROM at 2 shards"
      (validatePreamble (mkTestSys testSegRom1) (mkTestBatch 2) == true)
    itBool "preambleCircuitRowWeight 0-lane CALL-pull == 1"
      (preambleCircuitRowWeight (testCallPullSysCircuit 0) == 1)
    itBool "preambleCircuitRowWeight 1-lane CALL-pull == 1"
      (preambleCircuitRowWeight (testCallPullSysCircuit 1) == 1)
    itBool "preambleCircuitRowWeight 4-lane CALL-pull == 4"
      (preambleCircuitRowWeight (testCallPullSysCircuit 4) == 4)
    itBool "preambleCircuitRowWeight 8-lane CALL-pull with prepHeight == 8"
      (preambleCircuitRowWeight (testCallPullSysCircuit 8 65536) == 8)
    itBool "preambleCircuitRowWeight segmented VecRom(4,8) == 8"
      (preambleCircuitRowWeight (testVecRomSysCircuit 4 8 true) == 8)
    itBool "preambleCircuitRowWeight unsegmented VecRom(8,4) == 4"
      (preambleCircuitRowWeight (testVecRomSysCircuit 8 4 false) == 4)
    itBool "checkParams rejects off-preset (lb=3, q=78, qpow=20)"
      (checkParams
        { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
          numQueries := 78, commitPowBits := 0, queryPowBits := 20 } == false)
    itBool "checkParams accepts standard preset (lb=2, q=128, qpow=20)"
      (checkParams
        { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
          numQueries := 128, commitPowBits := 0, queryPowBits := 20 } == true)
    itBool "circuitHasUnsegmentedRomPull detects Periodic.Compact"
      (circuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true)
    itBool "validatePreamble rejects Periodic.Compact at 2 shards"
      (validatePreamble (mkTestSys testPeriodicCompactCircuit) (mkTestBatch 2) == false)
    itBool "validatePreamble accepts Periodic.Compact at 1 shard"
      (validatePreamble (mkTestSys testPeriodicCompactCircuit) (mkTestBatch 1) == true)
    itBool "circuitHasUnsegmentedRomPull ignores read-only fixed table"
      (circuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false)
    itBool "validatePreamble accepts read-only fixed table at 2 shards"
      (validatePreamble (mkTestSys testReadOnlyFixedTableCircuit) (mkTestBatch 2) == true)

end PreambleChecks

/-! ## 14. `Ix.Cert.MultiStark.StarkKey` (4 checks) -/

namespace StarkKeyChecks

open Ix.Cert.MultiStark.StarkKey

private def f30PublicInZerosSys : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .main .current 0, .publicInput 6, .sub 0 1],
    zeros := #[2], lookups := #[] }

private def f30UnusedPublicBeforeZeroSys : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.publicInput 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30UnusedStage2BeforeZeroSys : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30PlainZeroTrailingPublicSys : SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0, .publicInput 0],
    zeros := #[0], lookups := #[] }

private def f30MkSys (c : SysCircuit) : StarkSystem :=
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20, stage1Pinning := 1 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.StarkKey" do
    itBool "constraintsPlainOk rejects Public(6) in zeros"
      (constraintsPlainOk (f30MkSys f30PublicInZerosSys) == false)
    itBool "constraintsPlainOk rejects unused Public(0) before zero"
      (constraintsPlainOk (f30MkSys f30UnusedPublicBeforeZeroSys) == false)
    itBool "constraintsPlainOk rejects unused Stage2(0) before zero"
      (constraintsPlainOk (f30MkSys f30UnusedStage2BeforeZeroSys) == false)
    itBool "constraintsPlainOk accepts plain zero with trailing Public(0)"
      (constraintsPlainOk (f30MkSys f30PlainZeroTrailingPublicSys) == true)

end StarkKeyChecks

/-! ## 15. `Ix.Cert.MultiStark.Verifier` (13 checks) -/

namespace VerifierChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark

private def mkFinding16ZetaOverflowSys (_ : Unit) : StarkSystem := Id.run do
  let mut nodes : Array GraphNode := #[.var .main .current 0]
  for i in [0:32] do
    nodes := nodes.push (.mul i i)
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[], lookups := #[] }
  return {
    vkDigest := computeVkDigest #[c]
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none]
  }

private def mkFinding16LookupRoundOverflowSys (_ : Unit) : StarkSystem :=
  let cWide : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := #[{ multiplicity := 0, args := Array.replicate 20000 0 }] }
  let cMany : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := Array.replicate 6500 { multiplicity := 0, args := #[] } }
  let circuits := #[cWide] ++ Array.replicate 100 cMany
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits
    preprocessedCommit := none
    preprocessedIndices := Array.replicate circuits.size none }

private def mkFinding32JohnsonCounterexampleSys (_ : Unit) : StarkSystem :=
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := #[{ multiplicity := 0, args := Array.replicate 50000 0 }] ++
        Array.replicate 65534 { multiplicity := 0, args := #[] } }
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

private def finding32Lb2Sys : StarkSystem :=
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[], lookups := #[] }
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Verifier" do
    itBool "1-shard unpinned rejects zetaBound overflow"
      (unpinnedShardsOk (mkFinding16ZetaOverflowSys ()) 1 == false)
    itBool "1-shard unpinned rejects ROUND_BUDGET lookup overflow"
      (unpinnedShardsOk (mkFinding16LookupRoundOverflowSys ()) 1 == false)
    itBool "Finding 32 counterexample has lookupsTotal == 65535"
      (lookupsTotal (mkFinding32JohnsonCounterexampleSys ()) == 65535)
    itBool "Finding 32 counterexample has messageLenMax == 50000"
      (messageLenMax (mkFinding32JohnsonCounterexampleSys ()) == 50000)
    itBool "Finding 32 counterexample has unpinnedSingleShardItems == 35183835348993"
      (unpinnedSingleShardItems (mkFinding32JohnsonCounterexampleSys ()) == 35183835348993)
    itBool "Finding 32 counterexample passes unscaled 2*items*len <= roundBudget" (
      let s := mkFinding32JohnsonCounterexampleSys ()
      decide (2 * unpinnedSingleShardItems s * messageLenMax s ≤ Pinned.roundBudget) == true)
    itBool "Finding 32 counterexample exceeds L=5 scaled 5*(2*items*len) <= roundBudget" (
      let s := mkFinding32JohnsonCounterexampleSys ()
      decide (5 * (2 * unpinnedSingleShardItems s * messageLenMax s) ≤ Pinned.roundBudget) == false)
    itBool "unpinnedSingleShardRoundsOk rejects Finding 32 counterexample"
      (unpinnedSingleShardRoundsOk (mkFinding32JohnsonCounterexampleSys ()) == false)
    itBool "unpinnedShardsOk rejects Finding 32 counterexample at 1 shard"
      (unpinnedShardsOk (mkFinding32JohnsonCounterexampleSys ()) 1 == false)
    itBool "finding32Lb2Sys.unpinnedMaxLogDegree == 29"
      (finding32Lb2Sys.unpinnedMaxLogDegree == 29)
    itBool "unpinnedMaxLogDegOk accepts none"
      (unpinnedMaxLogDegOk finding32Lb2Sys none == true)
    itBool "unpinnedMaxLogDegOk accepts some 29"
      (unpinnedMaxLogDegOk finding32Lb2Sys (some 29) == true)
    itBool "unpinnedMaxLogDegOk rejects some 30"
      (unpinnedMaxLogDegOk finding32Lb2Sys (some 30) == false)

end VerifierChecks

/-! ## 16. `Ix.Cert.MultiStark.Wire` (4 checks) -/

namespace WireChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark

private def mkFinding16IsTransitionPowCircuit (_ : Unit) : SysCircuit := Id.run do
  let exp : Nat := Goldilocks.order ^ 3 - 1
  let mut nodes : Array GraphNode := #[.isTransition]
  let mut baseIdx : Nat := 0
  let mut accIdx : Option Nat := none
  let mut e := exp
  for _ in [0:192] do
    if e == 0 then break
    if e % 2 == 1 then
      match accIdx with
      | none => accIdx := some baseIdx
      | some a =>
        let idx := nodes.size
        nodes := nodes.push (.mul a baseIdx)
        accIdx := some idx
    e := e / 2
    if e > 0 then
      let idx := nodes.size
      nodes := nodes.push (.mul baseIdx baseIdx)
      baseIdx := idx
  let powIdx := accIdx.getD 0
  let oneIdx := nodes.size
  nodes := nodes.push (.const Goldilocks.one)
  let subIdx := nodes.size
  nodes := nodes.push (.sub oneIdx powIdx)
  return {
    mainWidth := 1
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes
    zeros := #[subIdx]
    lookups := #[]
  }

private def finding16MainWidthZeroCircuit : SysCircuit :=
  { mainWidth := 0
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[]
    zeros := #[]
    lookups := #[] }

private def finding16PrepOverflowCircuit : SysCircuit :=
  { mainWidth := 1
    preprocessedWidth := 1
    preprocessedHeight := 2 ^ 31
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[]
    zeros := #[]
    lookups := #[] }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cert.MultiStark.Wire" do
    itBool "wireQuotientFits rejects 1 - IsTransition^(p^3 - 1)"
      (wireQuotientFits (mkFinding16IsTransitionPowCircuit ()) == false)
    itBool "validateSysCircuit rejects 1 - IsTransition^(p^3 - 1)"
      ((validateSysCircuit 2 (mkFinding16IsTransitionPowCircuit ())).isOk == false)
    itBool "validateSysCircuit rejects mainWidth == 0"
      ((validateSysCircuit 2 finding16MainWidthZeroCircuit).isOk == false)
    itBool "validateSysCircuit rejects preprocessedHeight == 2^31 overflow"
      ((validateSysCircuit 2 finding16PrepOverflowCircuit).isOk == false)

end WireChecks

/-! ## 17. `Ix.Cli.FormalAiur` (4 checks, 128-hex `B2M16` pin digests) -/

private def formalAiurSpec : LSpec.Spec :=
  LSpec.describe "Ix.Cli.FormalAiur" do
    itBool "embeddedCompiledPinDigestHex root_address parses"
      (Ix.Cli.FormalAiur.embeddedCompiledPinDigestHex "root_address").isOk
    itBool "embeddedCompiledPinDigestHex certified_bindings_allowlist_blake3 parses"
      (Ix.Cli.FormalAiur.embeddedCompiledPinDigestHex "certified_bindings_allowlist_blake3").isOk
    itBool "compiledIxvmPinnedRootAddressHex has 128 hex chars (64B B2M16)"
      (Ix.Cli.FormalAiur.compiledIxvmPinnedRootAddressHex.length == 128)
    itBool "compiledIxvmPinnedAllowlistBlake3Hex has 128 hex chars (64B B2M16)"
      (Ix.Cli.FormalAiur.compiledIxvmPinnedAllowlistBlake3Hex.length == 128)

/-! ## 18. Public v7 aggregation inputs and receipt traversal

The fixtures exercise synthetic calls and heaps. The audits still check
each prepared production source and the axiom sets of the proofs. -/

namespace V7Checks

open _root_.Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind dischargeShapeCode)
open IxVM.Refinement (packDigest digestValue)

namespace ChildChecks

private def fixtureCalls (xs : List F) : Calls :=
  let ptr (i : Nat) : Val := .ptr (.enum wordNode) i
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, ptr (i + 1)]
  [⟨decoder, [.field 0, ptr 0, .field 7, .field 11, IxVM.Refinement.digestValue
    (0 : Ix.Cert.IxVMBridge.Digest16)], cells ++ [.construct wordNode "Nil" []]⟩]

private def leafWords : List F := ([(1 : F), 7] ++ (List.range 16).map fun i => ((i + 1 : Nat) : F))

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7ChildAudit" do
  LSpec.itCheck "decode a complete leaf row" (fun () =>
    carriesRow (fixtureCalls leafWords) leafWords
  )
  LSpec.itCheck "reject a missing call" (fun () =>
    !carriesRow [] leafWords
  )
  LSpec.itCheck "reject a shortened expected row" (fun () =>
    !carriesRow (fixtureCalls leafWords) (leafWords.take 10)
  )
  LSpec.itCheck "reject a changed final word" (fun () =>
    !carriesRow (fixtureCalls leafWords) (leafWords.set 17 0)
  )
  LSpec.itCheck "reject a trailing word" (fun () =>
    !carriesRow (fixtureCalls (leafWords ++ [0])) leafWords
  )
  LSpec.itCheck "reject a word beyond u32" (fun () =>
    !carriesRow (fixtureCalls (leafWords.set 17 (2^32 + 16))) leafWords
  )

end ChildChecks

namespace ChildChainChecks

private def keys : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "self".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def out := "claim".toUTF8

private def atKey (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i

private def sample (kind : F) : Call F :=
  ⟨"AggregationV7::aggr_wrap", wrapArgs kind (atKey 0) (atKey 1) 7 11
      (packDigest (Address.b2m16 keys.allowed)) (packDigest (Address.b2m16 out)),
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def alterAddress (k : ByteArray) : Val :=
  let changed := (Address.b2m16 k).hash.set! 63 (((Address.b2m16 k).hash)[63]! ^^^ 1)
  .tuple (changed.data.toList.map fun b => .field (b.toNat : F))

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7ChildChainAudit" do
  LSpec.itCheck "match an IxVM wrap" (fun () =>
    matchesWrap keys 0 out (sample 0)
  )
  LSpec.itCheck "match an aggregate wrap" (fun () =>
    matchesWrap keys 1 out (sample 1)
  )
  LSpec.itCheck "reject the wrong child kind" (fun () =>
    !matchesWrap keys 0 out (sample 1)
  )
  LSpec.itCheck "reject a different statement" (fun () =>
    !matchesWrap keys 1 "other".toUTF8 (sample 1)
  )
  LSpec.itCheck "reject a pair controller" (fun () =>
    !matchesWrap keys 1 out { sample 1 with name := "AggregationV7::aggr_pair" }
  )
  LSpec.itCheck "reject a changed VM index" (fun () =>
    !matchesWrap keys 0 out { sample 0 with args := (sample 0).args.set 3 (natV 8) }
  )
  LSpec.itCheck "reject a changed aggregate index" (fun () =>
    !matchesWrap keys 1 out { sample 1 with args := (sample 1).args.set 4 (natV 12) }
  )
  LSpec.itCheck "reject reversed verifier keys" (fun () =>
    !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.selfKey, keyCell keys.vmKey] }
  )
  LSpec.itCheck "reject a missing aggregate key" (fun () =>
    !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.vmKey] }
  )
  LSpec.itCheck "reject a changed VM key address" (fun () =>
    !matchesWrap keys 0 out { sample 0 with heap := [alterAddress keys.vmKey, keyCell keys.selfKey] }
  )
  LSpec.itCheck "reject a changed aggregate key address" (fun () =>
    !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.vmKey, alterAddress keys.selfKey] }
  )

end ChildChainChecks

namespace PairChecks

private def fixtureKeys : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "aggregation".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def keyPtr (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def rowPtr (i : Nat) : Val := .ptr (.enum wordNode) i
private def allowed := packDigest (Address.b2m16 fixtureKeys.allowed)
private def publicRow (k : ChildKind) (out : ByteArray) : List F :=
  match k with
  | .ixvm => Ix.Cert.IxVMBridge.claimFp 7 (packDigest (Address.b2m16 out))
  | .aggr => Ix.Cert.IxVMBridge.aggrClaimFp 11 allowed (packDigest (Address.b2m16 out))

private def fixtureDecoder (k : ChildKind) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, rowPtr (i + 1)]
  ⟨decoder, [natV k.code, rowPtr 0, natV 7, natV 11, digestValue allowed],
    cells ++ [.construct wordNode "Nil" []]⟩

private def joinCall (mode : Bool) (l r : ChildKind) : Call F :=
  ⟨pairName mode, [natV l.code, natV r.code, keyPtr 0, keyPtr 1, natV 7, natV 11,
    digestValue allowed, digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell fixtureKeys.vmKey, keyCell fixtureKeys.selfKey]⟩

private def sample (mode : Bool) (l r : ChildKind) (shape : Nat) : Bool :=
  let x := publicRow l "left".toUTF8
  let y := publicRow r "right".toUTF8
  let a := fixtureDecoder l x
  let b := fixtureDecoder r y
  let c := joinCall mode l r
  pairShape mode l r == shape && pairIdentity fixtureKeys [c, a, b] &&
    pairRows [c, a, b] == some (x, y) && pairRows [c, b, a] != some (x, y)

private def pairCall := joinCall true .ixvm .aggr
private def leftCall := fixtureDecoder .ixvm (publicRow .ixvm "left".toUTF8)
private def rightCall := fixtureDecoder .aggr (publicRow .aggr "right".toUTF8)

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7PairAudit" do
  LSpec.itCheck "flat IxVM and IxVM shape 2" (fun () =>
    sample false .ixvm .ixvm 2
  )
  LSpec.itCheck "flat IxVM and aggregate shape 3" (fun () =>
    sample false .ixvm .aggr 3
  )
  LSpec.itCheck "flat aggregate and IxVM shape 4" (fun () =>
    sample false .aggr .ixvm 4
  )
  LSpec.itCheck "flat aggregate and aggregate shape 5" (fun () =>
    sample false .aggr .aggr 5
  )
  LSpec.itCheck "structural IxVM and IxVM shape 6" (fun () =>
    sample true .ixvm .ixvm 6
  )
  LSpec.itCheck "structural IxVM and aggregate shape 7" (fun () =>
    sample true .ixvm .aggr 7
  )
  LSpec.itCheck "structural aggregate and IxVM shape 8" (fun () =>
    sample true .aggr .ixvm 8
  )
  LSpec.itCheck "structural aggregate and aggregate shape 9" (fun () =>
    sample true .aggr .aggr 9
  )
  LSpec.itCheck "reject a missing controller" (fun () =>
    !pairIdentity fixtureKeys []
  )
  LSpec.itCheck "reject a reversed heap" (fun () =>
    !pairIdentity fixtureKeys [{ pairCall with heap := pairCall.heap.reverse }]
  )
  LSpec.itCheck "reject a changed VM index" (fun () =>
    !pairIdentity fixtureKeys [{ pairCall with args := pairCall.args.set 4 (natV 11) }]
  )
  LSpec.itCheck "reject a changed aggregate index" (fun () =>
    !pairIdentity fixtureKeys [{ pairCall with args := pairCall.args.set 5 (natV 7) }]
  )
  LSpec.itCheck "reject a wrap preceding a pair" (fun () =>
    !pairIdentity fixtureKeys [{ pairCall with name := "AggregationV7::aggr_wrap" }, pairCall]
  )
  LSpec.itCheck "reject one child" (fun () =>
    (pairRows [leftCall]).isNone
  )
  LSpec.itCheck "reject three children" (fun () =>
    (pairRows [leftCall, rightCall, rightCall]).isNone
  )
  LSpec.itCheck "reject empty right arguments" (fun () =>
    (pairRows [leftCall, { rightCall with args := [] }]).isNone
  )
  LSpec.itCheck "reject a truncated left heap" (fun () =>
    (pairRows [{ leftCall with heap := leftCall.heap.take 18 }, rightCall]).isNone
  )
  LSpec.itCheck "reject a truncated right heap" (fun () =>
    (pairRows [leftCall, { rightCall with heap := rightCall.heap.take 34 }]).isNone
  )
  LSpec.itCheck "reject absent child envelopes" (fun () =>
    !carriesPairBodies [leftCall, rightCall] ByteArray.empty ByteArray.empty
  )

end PairChecks

namespace QuadChecks

private def ptr (i : Nat) : Val := .ptr (.enum wordNode) i
private def rowCall (kind : F) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) => .construct wordNode "Cons" [wordV x, ptr (i+1)]
  ⟨decoder, [.field kind, ptr 0, .field 7, .field 11, IxVM.Refinement.digestValue
    (0 : Ix.Cert.IxVMBridge.Digest16)], cells ++ [.construct wordNode "Nil" []]⟩

private def leafWords : List F := [1, 7] ++ (List.range 16).map (fun i => (i : F))
private def innerWords : List F := [1, 11] ++ List.replicate 16 0 ++ leafWords.drop 2
private def a := rowCall 0 leafWords
private def b := rowCall 1 innerWords
private def malformed : Call F :=
  { a with heap := a.heap.set 0 (.construct wordNode "Cons"
      [.tuple (.field 256 :: List.replicate 7 (.field 0)), ptr 1]) }

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7QuadAudit" do
  LSpec.itCheck "decode the 18-word leaf" (fun () =>
    decoderWords a.heap (ptr 0) == some leafWords
  )
  LSpec.itCheck "decode the 34-word aggregate" (fun () =>
    decoderWords b.heap (ptr 0) == some innerWords
  )
  LSpec.itCheck "accept four alternating decoders" (fun () =>
    canonicalDecoders [a, b, a, b]
  )
  LSpec.itCheck "reject an empty sequence" (fun () =>
    !canonicalDecoders []
  )
  LSpec.itCheck "reject a non-byte limb" (fun () =>
    !canonicalDecoders [a, b, a, malformed]
  )
  LSpec.itCheck "reject missing arguments" (fun () =>
    !canonicalDecoders [a, { b with args := [] }]
  )
  LSpec.itCheck "reject a truncated leaf heap" (fun () =>
    !canonicalDecoders [a, b, { a with heap := a.heap.take 18 }]
  )
  LSpec.itCheck "reject a trailing aggregate word" (fun () =>
    !canonicalDecoders [rowCall 1 (innerWords ++ [0])]
  )
  LSpec.itCheck "reject a cyclic word list" (fun () =>
    !canonicalDecoders [{ a with heap := a.heap.set 0 (.construct wordNode "Cons" [wordV 0, ptr 0]) }]
  )

end QuadChecks

namespace QuadChildrenChecks

private def quadKeysFixture : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "aggregation".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def keyAt (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def rowAt (i : Nat) : Val := .ptr (.enum wordNode) i

private def selectedQuad (mode : Bool) : Call F :=
  ⟨quadName mode, quadArgs quadKeysFixture (keyAt 0) (keyAt 1) "output".toUTF8,
    [keyCell quadKeysFixture.vmKey, keyCell quadKeysFixture.selfKey]⟩

private def sampleDecoder (kind : F) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, rowAt (i + 1)]
  ⟨decoder, [.field kind, rowAt 0, natV 7, natV 11,
    digestValue (packDigest (Address.b2m16 quadKeysFixture.allowed))],
    cells ++ [.construct wordNode "Nil" []]⟩

private def vmWords : List F :=
  Ix.Cert.IxVMBridge.claimFp 7 (packDigest (Address.b2m16 "vm claim".toUTF8))
private def aggrWords : List F :=
  Ix.Cert.IxVMBridge.aggrClaimFp 11 (packDigest (Address.b2m16 quadKeysFixture.allowed))
    (packDigest (Address.b2m16 "recursive claim".toUTF8))
private def vmCall := sampleDecoder 0 vmWords
private def aggrCall := sampleDecoder 1 aggrWords

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7QuadChildrenAudit" do
  LSpec.itCheck "match the flat quad" (fun () =>
    quadIdentity quadKeysFixture [selectedQuad false, vmCall, aggrCall, vmCall, aggrCall]
  )
  LSpec.itCheck "match the structural quad" (fun () =>
    quadIdentity quadKeysFixture [selectedQuad true, aggrCall, vmCall, vmCall, vmCall]
  )
  LSpec.itCheck "reject a missing controller" (fun () =>
    !quadIdentity quadKeysFixture []
  )
  LSpec.itCheck "reject the wrong entry index" (fun () =>
    !quadIdentity quadKeysFixture [{ selectedQuad true with args := (selectedQuad true).args.set 3 (natV 7) }]
  )
  LSpec.itCheck "reject reversed verifier keys" (fun () =>
    !quadIdentity quadKeysFixture [{ selectedQuad false with heap := (selectedQuad false).heap.reverse }]
  )
  LSpec.itCheck "reject an earlier pair controller" (fun () =>
    !quadIdentity quadKeysFixture [{ selectedQuad false with name := pairName true }, selectedQuad true]
  )
  LSpec.itCheck "preserve two identical pairs in order" (fun () =>
    quadRows [selectedQuad false, vmCall, aggrCall, vmCall, aggrCall] ==
      some ((vmWords, aggrWords), (vmWords, aggrWords))
  )
  LSpec.itCheck "distinguish the swapped middle children" (fun () =>
    quadRows [vmCall, vmCall, aggrCall, aggrCall] !=
      some ((vmWords, aggrWords), (vmWords, aggrWords))
  )
  LSpec.itCheck "preserve four identical children" (fun () =>
    quadRows [vmCall, vmCall, vmCall, vmCall] == some ((vmWords, vmWords), (vmWords, vmWords))
  )
  LSpec.itCheck "reject three children" (fun () =>
    (quadRows [vmCall, aggrCall, vmCall]).isNone
  )
  LSpec.itCheck "reject five children" (fun () =>
    (quadRows [vmCall, aggrCall, vmCall, aggrCall, vmCall]).isNone
  )
  LSpec.itCheck "reject a truncated final heap" (fun () =>
    (quadRows [vmCall, aggrCall, vmCall, { aggrCall with heap := aggrCall.heap.take 34 }]).isNone
  )
  LSpec.itCheck "reject absent child envelopes" (fun () =>
    !carriesQuadBodies [vmCall, aggrCall, vmCall, aggrCall]
      ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
  )

end QuadChildrenChecks

namespace CatalogDispatch

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def sample (mode : Bool) : Call F :=
  ⟨catalogName mode, [ptr 0, ptr 1, natV 7, natV 11,
    digestValue (packDigest (Address.b2m16 keys.allowed)),
    digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def cross := sample false
private def join := sample true
private def other : Call F := { cross with name := "AggregationV7::aggr_quad_v7" }
private def ordinary : Call F := { join with name := "AggregationV7::aggr_read_byte" }

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7CatalogDispatch" do
  LSpec.itCheck "match cross-binding shape 15" (fun () =>
    catalogShape false == 15 && catalogIdentity keys [ordinary, cross]
  )
  LSpec.itCheck "match catalog shape 16" (fun () =>
    catalogShape true == 16 && catalogIdentity keys [join, ordinary]
  )
  LSpec.itCheck "reject an empty trace" (fun () =>
    !catalogIdentity keys []
  )
  LSpec.itCheck "reject an ordinary call alone" (fun () =>
    !catalogIdentity keys [ordinary]
  )
  LSpec.itCheck "reject cross before join" (fun () =>
    !catalogIdentity keys [cross, join]
  )
  LSpec.itCheck "reject join before cross" (fun () =>
    !catalogIdentity keys [join, cross]
  )
  LSpec.itCheck "reject quad before join" (fun () =>
    !catalogIdentity keys [other, join]
  )
  LSpec.itCheck "reject quad after cross" (fun () =>
    !catalogIdentity keys [cross, other]
  )
  LSpec.itCheck "reject quad alone" (fun () =>
    !catalogIdentity keys [other]
  )
  LSpec.itCheck "reject reversed heap cells" (fun () =>
    !catalogIdentity keys [{ cross with heap := cross.heap.reverse }]
  )
  LSpec.itCheck "reject a missing heap cell" (fun () =>
    !catalogIdentity keys [{ join with heap := join.heap.take 1 }]
  )
  LSpec.itCheck "reject a changed VM pointer" (fun () =>
    !catalogIdentity keys [{ join with args := join.args.set 0 (ptr 1) }]
  )
  LSpec.itCheck "reject a changed VM index" (fun () =>
    !catalogIdentity keys [{ cross with args := cross.args.set 2 (natV 11) }]
  )
  LSpec.itCheck "reject a changed aggregate index" (fun () =>
    !catalogIdentity keys [{ join with args := join.args.set 3 (natV 7) }]
  )
  LSpec.itCheck "reject an invalid allowed digest" (fun () =>
    !catalogIdentity keys [{ join with args := join.args.set 4 (natV 0) }]
  )
  LSpec.itCheck "reject a missing statement argument" (fun () =>
    !catalogIdentity keys [{ cross with args := cross.args.take 5 }]
  )

end CatalogDispatch

namespace DischargeDispatch

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def sample (kind : ChildKind) : Call F :=
  ⟨"AggregationV7::aggr_discharge_binding",
    [natV kind.code, ptr 0, ptr 1, natV 7, natV 11,
      digestValue (packDigest (Address.b2m16 keys.allowed)),
      digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def leaf := sample .ixvm
private def recursive := sample .aggr
private def other : Call F := { recursive with name := "AggregationV7::aggr_discharge_eval" }
private def ordinary : Call F := { leaf with name := "AggregationV7::aggr_read_byte" }

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7DischargeDispatch" do
  LSpec.itCheck "match IxVM discharge shape 13" (fun () =>
    dischargeShapeCode .ixvm == 13 && dischargeIdentity keys [ordinary, leaf]
  )
  LSpec.itCheck "match aggregate discharge shape 14" (fun () =>
    dischargeShapeCode .aggr == 14 && dischargeIdentity keys [recursive, ordinary]
  )
  LSpec.itCheck "reject an empty trace" (fun () =>
    !dischargeIdentity keys []
  )
  LSpec.itCheck "reject an ordinary call alone" (fun () =>
    !dischargeIdentity keys [ordinary]
  )
  LSpec.itCheck "reject evaluation before recursive discharge" (fun () =>
    !dischargeIdentity keys [other, recursive]
  )
  LSpec.itCheck "reject evaluation after leaf discharge" (fun () =>
    !dischargeIdentity keys [leaf, other]
  )
  LSpec.itCheck "reject two binding controllers" (fun () =>
    !dischargeIdentity keys [leaf, recursive]
  )
  LSpec.itCheck "reject reversed key cells" (fun () =>
    !dischargeIdentity keys [{ leaf with heap := leaf.heap.reverse }]
  )
  LSpec.itCheck "reject a third child kind" (fun () =>
    !dischargeIdentity keys [{ leaf with args := leaf.args.set 0 (natV 2) }]
  )
  LSpec.itCheck "reject a changed VM index" (fun () =>
    !dischargeIdentity keys [{ leaf with args := leaf.args.set 3 (natV 11) }]
  )
  LSpec.itCheck "reject a changed aggregate index" (fun () =>
    !dischargeIdentity keys [{ recursive with args := recursive.args.set 4 (natV 7) }]
  )
  LSpec.itCheck "reject an invalid allowed digest" (fun () =>
    !dischargeIdentity keys [{ recursive with args := recursive.args.set 5 (natV 0) }]
  )
  LSpec.itCheck "reject a missing first argument" (fun () =>
    !dischargeIdentity keys [{ recursive with args := recursive.args.drop 1 }]
  )

end DischargeDispatch

namespace RemainingDispatch

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def out := "output".toUTF8
private def three := [ptr 0, ptr 1, digestValue (packDigest (Address.b2m16 out))]
private def six := [ptr 0, ptr 1, natV 7, natV 11, digestValue (packDigest (Address.b2m16 keys.allowed)),
  digestValue (packDigest (Address.b2m16 out))]
private def sample (n : String) (args : List Val) : Call F :=
  ⟨n, args, [keyCell keys.vmKey, keyCell keys.selfKey]⟩
private def leaf := sample "AggregationV7::aggr_range_leaf" three
private def join := sample "AggregationV7::aggr_range_join" six
private def root := sample "AggregationV7::aggr_range_root" six
private def link := sample "AggregationV7::aggr_dynamic_link" six
private def discharge := sample "AggregationV7::aggr_discharge_eval" six
private def other := sample "AggregationV7::aggr_catalog_join" six
private def ordinary := sample "AggregationV7::aggr_read_byte" []
private def observed (events : Calls) := remainingSelection keys out events
private def code (c : Call F) := (observed [ordinary, c]).map RemainingShape.code

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7RemainingDispatch" do
  LSpec.itCheck "select range leaf 10" (fun () =>
    code leaf == some 10
  )
  LSpec.itCheck "select range join 11" (fun () =>
    code join == some 11
  )
  LSpec.itCheck "select range root 12" (fun () =>
    code root == some 12
  )
  LSpec.itCheck "select dynamic link 17" (fun () =>
    code link == some 17
  )
  LSpec.itCheck "select evaluation discharge 18" (fun () =>
    code discharge == some 18
  )
  LSpec.itCheck "reject an empty trace" (fun () =>
    (observed []).isNone
  )
  LSpec.itCheck "reject an ordinary call alone" (fun () =>
    (observed [ordinary]).isNone
  )
  LSpec.itCheck "reject catalog join" (fun () =>
    (observed [other]).isNone
  )
  LSpec.itCheck "reject catalog before range join" (fun () =>
    (observed [other, join]).isNone
  )
  LSpec.itCheck "reject catalog after dynamic link" (fun () =>
    (observed [link, other]).isNone
  )
  LSpec.itCheck "reject two distinct remaining controllers" (fun () =>
    (observed [discharge, link]).isNone
  )
  LSpec.itCheck "reject duplicate range leaves" (fun () =>
    (observed [leaf, leaf]).isNone
  )
  LSpec.itCheck "reject six arguments on a leaf" (fun () =>
    (observed [{ leaf with args := six }]).isNone
  )
  LSpec.itCheck "reject three arguments on a join" (fun () =>
    (observed [{ join with args := three }]).isNone
  )
  LSpec.itCheck "reject the wrong root VM index" (fun () =>
    (observed [{ root with args := six.set 2 (natV 8) }]).isNone
  )
  LSpec.itCheck "reject the wrong discharge aggregate index" (fun () =>
    (observed [{ discharge with args := six.set 3 (natV 7) }]).isNone
  )
  LSpec.itCheck "reject an invalid link digest" (fun () =>
    (observed [{ link with args := six.set 4 (natV 1) }]).isNone
  )
  LSpec.itCheck "reject reversed leaf key cells" (fun () =>
    (observed [{ leaf with heap := leaf.heap.reverse }]).isNone
  )
  LSpec.itCheck "reject a missing join key" (fun () =>
    (observed [{ join with heap := join.heap.take 1 }]).isNone
  )
  LSpec.itCheck "reject a changed leaf statement" (fun () =>
    !remainingIdentity keys "different".toUTF8 [leaf]
  )
  LSpec.itCheck "reject a changed link statement" (fun () =>
    !remainingIdentity keys "different".toUTF8 [link]
  )

end RemainingDispatch

namespace DischargeReceipt
open _root_.Ix.Cert.Aggr.V7Child.BindingDischarge (Subject matchesStatements)

private def sample : Subject := ⟨Address.zero, Address.zero, none, Address.zero, none⟩

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7DischargeReceipt" do
  LSpec.itCheck "match a transition from assumed to discharged" (fun () =>
    matchesStatements sample (sample.checkEnv true).ser (sample.checkEnv false).ser
  )
  LSpec.itCheck "reject a reversed transition" (fun () =>
    !(matchesStatements sample (sample.checkEnv false).ser (sample.checkEnv true).ser)
  )
  LSpec.itCheck "reject an unchanged assumption" (fun () =>
    !(matchesStatements sample (sample.checkEnv true).ser (sample.checkEnv true).ser)
  )
  LSpec.itCheck "reject a role claim as a source" (fun () =>
    !(matchesStatements sample sample.role.ser (sample.checkEnv false).ser)
  )
  LSpec.itCheck "reject an empty binding address" (fun () =>
    !({ sample with binding := ⟨ByteArray.empty⟩ } : Subject).wellFormed
  )

end DischargeReceipt

namespace ReceiptChecks

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def sample : Call F :=
  ⟨"AggregationV7::aggr_wrap",
    wrapArgs 0 (ptr 0) (ptr 1) 7 11 (packDigest (Address.b2m16 keys.allowed))
      (packDigest (Address.b2m16 "output".toUTF8)),
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩
private def nested : Call F := { sample with name := pairName false }

private def vm (n : UInt8) : ReceiptTree := .leaf (.contains Address.zero Address.zero) ⟨#[n]⟩
private def r : EntryReceipt := ⟨"output".toUTF8, ByteArray.empty, [], [sample]⟩
private def tree : ReceiptTree :=
  .wrap r (.quad r (.pair r (vm 0) (vm 1)) (vm 1) (.wrap r (vm 2)) (vm 3))
private def marker (path : List Nat) :=
  (tree.atPath path).map fun child => child.output.envelope

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7ReceiptAudit" do
  LSpec.itCheck "match a top-level wrap" (fun () =>
    wrapIdentity keys 0 "output".toUTF8 [sample]
  )
  LSpec.itCheck "reject a missing wrap" (fun () =>
    !wrapIdentity keys 0 "output".toUTF8 []
  )
  LSpec.itCheck "reject a nested call before the wrap" (fun () =>
    !wrapIdentity keys 0 "output".toUTF8 [nested, sample]
  )
  LSpec.itCheck "reject a nested call after the wrap" (fun () =>
    !wrapIdentity keys 0 "output".toUTF8 [sample, nested]
  )
  LSpec.itCheck "reject a changed wrap kind" (fun () =>
    !wrapIdentity keys 1 "output".toUTF8 [sample]
  )
  LSpec.itCheck "reject a changed wrap statement" (fun () =>
    !wrapIdentity keys 0 "other".toUTF8 [sample]
  )
  LSpec.itCheck "reject a reversed wrap heap" (fun () =>
    !wrapIdentity keys 0 "output".toUTF8 [{ sample with heap := sample.heap.reverse }]
  )
  LSpec.itCheck "preserve duplicate leaves and order" (fun () =>
    tree.leaves.map Prod.snd == [⟨#[0]⟩, ⟨#[1]⟩, ⟨#[1]⟩, ⟨#[2]⟩, ⟨#[3]⟩]
  )
  LSpec.itCheck "select the second child of the nested pair" (fun () =>
    marker [0,0,1] == some ⟨#[1]⟩
  )
  LSpec.itCheck "select the repeated leaf at its own path" (fun () =>
    marker [0,1] == some ⟨#[1]⟩
  )
  LSpec.itCheck "select the wrapped third child" (fun () =>
    marker [0,2,0] == some ⟨#[2]⟩
  )
  LSpec.itCheck "select the fourth child" (fun () =>
    marker [0,3] == some ⟨#[3]⟩
  )
  LSpec.itCheck "reject out-of-range paths" (fun () =>
    (marker [0,0,2]).isNone && (marker [0,4]).isNone && (marker [1]).isNone
  )
  LSpec.itCheck "reject an empty transparent leaf envelope" (fun () =>
    !(vm 0).checkReceipts keys ByteArray.empty false
  )
  LSpec.itCheck "reject an empty ZK leaf envelope" (fun () =>
    !(vm 0).checkReceipts keys ByteArray.empty true
  )
  LSpec.itCheck "reject a tree with missing receipts" (fun () =>
    !tree.checkReceipts keys ByteArray.empty false
  )

end ReceiptChecks

namespace ReceiptRequests
open _root_.Ix.Cert.Aggr.V7Child.ReceiptTree (Request walk)
open _root_.Ix.Cert.Aggr.V7Child.ReceiptTree.Request (Plan root)

private def sample : Request Unit := root () true ("s".toUTF8, "proof".toUTF8)

private def repeated : PairChild := .leaf (.contains Address.zero Address.zero) ByteArray.empty

private def testPlan : Plan Unit Nat Nat where
  queries n := match n.revPath with
    | [] => [(0, 4)]
    | i :: _ => [(i+1, i+5)]
  openJoin _ _ := ⟨[], [], .pair repeated repeated⟩

private def answers (x : Nat) := some (x + 4)
private def testWalk (credit depth : Nat) (db : Nat → Option Nat) :=
  walk testPlan.next testPlan.queries ⟨1, credit⟩ db sample depth

def spec : LSpec.Spec := LSpec.describe "Ix.Cert.Aggr.V7ReceiptRequests" do
  LSpec.itCheck "distinguish equal outputs by slot" (fun () =>
    (testPlan.children sample).map (·.revPath) == [[0], [1]]
  )
  LSpec.itCheck "select transparent children" (fun () =>
    (testPlan.children sample).all (fun n => !n.mode)
  )
  LSpec.itCheck "retain query order and remaining credit" (fun () =>
    testWalk 4 1 answers == some ([(0,4), (1,5), (2,6)], 1)
  )
  LSpec.itCheck "reject insufficient credit" (fun () =>
    (testWalk 2 1 answers).isNone
  )
  LSpec.itCheck "reject insufficient depth" (fun () =>
    (testWalk 4 0 answers).isNone
  )
  LSpec.itCheck "reject a missing answer" (fun () =>
    (testWalk 4 1 (fun i => if i == 2 then none else answers i)).isNone
  )
  LSpec.itCheck "reject a changed answer" (fun () =>
    (testWalk 4 1 (fun i => if i == 1 then some 6 else answers i)).isNone
  )
  LSpec.itCheck "read complete entries" (fun () =>
    (testPlan.read answers sample).isSome
  )
  LSpec.itCheck "reject a missing entry" (fun () =>
    (testPlan.read (fun _ => none) sample).isNone
  )

end ReceiptRequests

def suite : LSpec.Spec := do
  ChildChecks.spec
  ChildChainChecks.spec
  PairChecks.spec
  QuadChecks.spec
  QuadChildrenChecks.spec
  CatalogDispatch.spec
  DischargeDispatch.spec
  RemainingDispatch.spec
  DischargeReceipt.spec
  ReceiptChecks.spec
  ReceiptRequests.spec

end V7Checks

/-- All 323 compiled regression checks. -/
def suite : LSpec.Spec := do
  claimsBytesSpec
  Ep1WhirTerminalChecks.spec
  outerZkCompiledSpec
  ep1ClaimSpec
  Ep1ClaimKeysChecks.spec
  Ep1ClaimParityChecks.spec
  ep1ProfileSpecCheck
  ep1PureVerifierSpec
  LookupsPlainChecks.spec
  OuterTiling2MetaChecks.spec
  PinnedProductionVerifierChecks.spec
  PinnedVerifierChecks.spec
  PreambleChecks.spec
  StarkKeyChecks.spec
  VerifierChecks.spec
  WireChecks.spec
  formalAiurSpec
  V7Checks.suite

end Tests.Ix.FormalProdGuards

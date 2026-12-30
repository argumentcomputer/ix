/-
  Tests for `Ix.Version` and `Ix.TagRegistry`:
  - `IxVersion = [0x00, 0x06]`, `0xFF.*` dev rejection, standard SemVer rules
    (`0.x` minor epochs incompatible; `1.x` minor bumps compatible).
  - All 107 allocated `TagN(4)` enum entries bijective through `encodeHeader` / `peekHeader`
    (106 non-test-only; 106 non-deprecated; 105 strict production slots).
  - Live drift fixes (`E8 0D..10`), Wave 5A slots (`E8 0C` `roleTableV6`, `E9 14..16`),
    AccFfi slots (`E8 11` `accFfiClaim`, `E9 17` `accFfiArtifact`), IxDE 0.7 + Infra slots
    (`E9 18..23`), WHIR ACC trailer slots (`E9 24` `ixCertWhirAcc`, `E9 25` `ixFfiWhirAcc`),
    CertiWHIR Option D2 slots (`F9 04` / `F9 05`), legacy `E8 03` `roleTable`
    deprecated migration-only, typed report/pin slots (`E9 0F..13`).
  - Frozen `0x0..0xD` core nibbles (zero Gratzer `Sig`/`Body` split).
  - Pure total `securityLevelOf` and fail-closed rejection matrix.
  - Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

module

public import LSpec
public import Ix.Version
public import Ix.TagRegistry

set_option autoImplicit false

public section

namespace Tests.Ix.TagRegistry

open _root_.Ix
open _root_.Ix.TagRegistry

private def eqExcept {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

-- Executable parity runner (can be invoked via `lake env lean --run` or imported).
def runAll : IO Unit := do
  if !allWireBytesDistinct then
    throw <| IO.userError "TagRegistry: duplicate wire bytes detected"
  for tag in ObjectTag.all do
    let hdr := encodeHeader tag IxVersion.current
    match peekHeader hdr (allowTestOnly := true) with
    | .error e =>
      throw <| IO.userError s!"TagRegistry: failed to decode {repr tag}: {repr e}"
    | .ok h =>
      if h.tag != tag then
        throw <| IO.userError s!"TagRegistry: tag mismatch for {repr tag}"
      let expectedOff := if tag.carriesIxVersion then 4 else tag.wireBytes.length
      if h.payloadOffset != expectedOff then
        throw <| IO.userError s!"TagRegistry: offset mismatch for {repr tag}"
  -- Confirm `0.x` minor epochs [0x00, 0x05] and [0x00, 0x07] as well as [0x01, 0x00]
  -- fail closed under Ix 0.6.0 production and maxMinor?=some 0x06 checks.
  let v05 := encodeHeader .b2m16Outboard ⟨0x00, 0x05⟩
  match peekHeader v05 with
  | .error (.versionError (.versionMismatch ⟨0x00, 0x06⟩ ⟨0x00, 0x05⟩)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: failed to reject 0.5: {repr other}"
  match peekHeader v05 (maxMinor? := some 0x06) with
  | .error (.versionError (.versionMismatch ⟨0x00, 0x06⟩ ⟨0x00, 0x05⟩)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: maxMinor=6 failed to reject 0.5: {repr other}"
  let v07 := encodeHeader .b2m16Outboard ⟨0x00, 0x07⟩
  match peekHeader v07 with
  | .error (.versionError (.versionMismatch ⟨0x00, 0x06⟩ ⟨0x00, 0x07⟩)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: failed to reject 0.7: {repr other}"
  match peekHeader v07 (maxMinor? := some 0x06) with
  | .error (.versionError (.unsupportedMinor ⟨0x00, 0x07⟩ 0x06)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: maxMinor=6 failed to reject 0.7: {repr other}"
  let v10 := encodeHeader .b2m16Outboard ⟨0x01, 0x00⟩
  match peekHeader v10 with
  | .error (.versionError (.unsupportedMajor ⟨0x01, 0x00⟩)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: failed to reject 1.0: {repr other}"
  IO.println s!"OK Tests.Ix.TagRegistry: {ObjectTag.all.length} tags verified"

/-- Compiled LSpec suite covering concrete TagRegistry/IxVersion checks plus `runAll`. -/
def suite : LSpec.Spec := do
  LSpec.describe "ObjectTag counts" do
    -- Exact count of allocated Ix 0.7/1.0 enum entries (7 + 18 + 38 + 16 + 7 + 11 + 10 = 107).
    itBool "ObjectTag.all.length == 107" (ObjectTag.all.length == 107)
    itBool "non-test-only count == 106" ((ObjectTag.all.filter (!·.isTestOnly)).length == 106)
    itBool "non-deprecated count == 106" ((ObjectTag.all.filter (!·.isDeprecatedMigrationOnly)).length == 106)
    itBool "production-allowed count == 105" ((ObjectTag.all.filter (·.isProductionAllowed)).length == 105)

  LSpec.describe "IxVersion compatibility" do
    itBool "IxVersion.current == 0.6" (IxVersion.current == ⟨0x00, 0x06⟩)
    itBool "isCompatibleSemver 0.6 0.6" (IxVersion.isCompatibleSemver ⟨0x00, 0x06⟩ ⟨0x00, 0x06⟩ == true)
    itBool "isCompatibleSemver 0.6 0.7 is false" (IxVersion.isCompatibleSemver ⟨0x00, 0x06⟩ ⟨0x00, 0x07⟩ == false)
    itBool "isCompatibleSemver 0.5 0.6 is false" (IxVersion.isCompatibleSemver ⟨0x00, 0x05⟩ ⟨0x00, 0x06⟩ == false)
    itBool "isCompatibleMinorBump 1.0 1.1 is false" (IxVersion.isCompatibleMinorBump ⟨0x01, 0x00⟩ ⟨0x01, 0x01⟩ == false)
    itBool "isCompatibleMinorBump 1.1 1.0 is false" (IxVersion.isCompatibleMinorBump ⟨0x01, 0x01⟩ ⟨0x01, 0x00⟩ == false)
    itBool "isCompatibleMinorBump 2.0 2.1 is false" (IxVersion.isCompatibleMinorBump ⟨0x02, 0x00⟩ ⟨0x02, 0x01⟩ == false)
    itBool "isCompatibleSemver 1.0 2.0 is false" (IxVersion.isCompatibleSemver ⟨0x01, 0x00⟩ ⟨0x02, 0x00⟩ == false)
    itBool "isCompatibleSemver 0xFF.0 0xFF.0 is false" (IxVersion.isCompatibleSemver ⟨0xFF, 0x00⟩ ⟨0xFF, 0x00⟩ == false)

  LSpec.describe "IxVersion fail-closed reject matrix" do
    itBool "validateProduction rejects 0xFF.00"
      (eqExcept (IxVersion.validateProduction ⟨0xFF, 0x00⟩) (.error (.devVersionRejected ⟨0xFF, 0x00⟩)))
    itBool "validateProduction rejects 0xFF.FF"
      (eqExcept (IxVersion.validateProduction ⟨0xFF, 0xFF⟩) (.error (.devVersionRejected ⟨0xFF, 0xFF⟩)))
    itBool "validateProduction rejects 1.0"
      (eqExcept (IxVersion.validateProduction ⟨0x01, 0x00⟩) (.error (.unsupportedMajor ⟨0x01, 0x00⟩)))
    itBool "validateProduction rejects 2.0"
      (eqExcept (IxVersion.validateProduction ⟨0x02, 0x00⟩) (.error (.unsupportedMajor ⟨0x02, 0x00⟩)))
    itBool "validateProduction rejects 4.0"
      (eqExcept (IxVersion.validateProduction ⟨0x04, 0x00⟩) (.error (.unsupportedMajor ⟨0x04, 0x00⟩)))
    itBool "validateProduction rejects 0.5"
      (eqExcept (IxVersion.validateProduction ⟨0x00, 0x05⟩) (.error (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩)))
    itBool "validateProduction rejects 0.7"
      (eqExcept (IxVersion.validateProduction ⟨0x00, 0x07⟩) (.error (.versionMismatch IxVersion.current ⟨0x00, 0x07⟩)))
    itBool "validateSupported 0.5 max 6 rejects versionMismatch"
      (eqExcept (IxVersion.validateSupported ⟨0x00, 0x05⟩ 0x06) (.error (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩)))
    itBool "validateSupported 0.7 max 6 rejects unsupportedMinor"
      (eqExcept (IxVersion.validateSupported ⟨0x00, 0x07⟩ 0x06) (.error (.unsupportedMinor ⟨0x00, 0x07⟩ 0x06)))

  LSpec.describe "peekHeader fail-closed reject matrix" do
    itBool "empty input" (eqExcept (peekHeader (ByteArray.mk #[])) (.error .emptyInput))
    itBool "truncated 0xE9" (eqExcept (peekHeader (ByteArray.mk #[0xE9])) (.error (.truncated 2 1)))
    itBool "truncated version on E9 00 00"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x00, 0x00])) (.error (.versionError (.truncated 1))))
    itBool "retired E8 01" (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x01])) (.error (.retiredTag 0xE8 (some 0x01))))
    itBool "retired F6" (eqExcept (peekHeader (ByteArray.mk #[0xF6])) (.error (.retiredTag 0xF6 none)))
    itBool "legacy container slot E8 06"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x06])) (.error (.legacyContainerSlot 0x06)))
    itBool "E8 0C roleTableV6"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x0C])) (.ok ⟨.roleTableV6, none, 2, none⟩))
    itBool "peekHeaderProduction rejects deprecated E8 03"
      (eqExcept (peekHeaderProduction (ByteArray.mk #[0xE8, 0x03])) (.error (.deprecatedMigrationOnlyTag .roleTable)))
    itBool "peekHeader accepts migration-only E8 03"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x03])) (.ok ⟨.roleTable, none, 2, none⟩))
    itBool "E9 14 00 06 tensorBlob"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x14, 0x00, 0x06])) (.ok ⟨.tensorBlob, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 15 00 06 ixhBinderHints"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x15, 0x00, 0x06])) (.ok ⟨.ixhBinderHints, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 16 00 06 ixsplitPlan"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x16, 0x00, 0x06])) (.ok ⟨.ixsplitPlan, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E8 11 00 06 accFfiClaim (versioned)"
      (eqExcept (peekHeaderProduction (ByteArray.mk #[0xE8, 0x11, 0x00, 0x06]))
        (.ok ⟨.accFfiClaim, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E8 11 truncated rejected"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x11])) (.error (.versionError (.truncated 0))))
    itBool "E8 11 00 05 rejected versionMismatch"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x11, 0x00, 0x05]))
        (.error (.versionError (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩))))
    itBool "E8 11 FF 00 rejected devVersionRejected"
      (eqExcept (peekHeader (ByteArray.mk #[0xE8, 0x11, 0xFF, 0x00]))
        (.error (.versionError (.devVersionRejected ⟨0xFF, 0x00⟩))))
    itBool "E9 17 00 06 accFfiArtifact (.ixffi)"
      (eqExcept (peekHeaderProduction (ByteArray.mk #[0xE9, 0x17, 0x00, 0x06]))
        (.ok ⟨.accFfiArtifact, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 17 truncated rejected"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x17])) (.error (.versionError (.truncated 0))))
    itBool "E9 17 FF 00 rejected devVersionRejected"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x17, 0xFF, 0x00]))
        (.error (.versionError (.devVersionRejected ⟨0xFF, 0x00⟩))))
    itBool "E9 18 00 06 wikiPageOp"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x18, 0x00, 0x06])) (.ok ⟨.wikiPageOp, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 19 00 06 issueOp"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x19, 0x00, 0x06])) (.ok ⟨.issueOp, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1A 00 06 reviewRecord"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1A, 0x00, 0x06])) (.ok ⟨.reviewRecord, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1B 00 06 convNode"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1B, 0x00, 0x06])) (.ok ⟨.convNode, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1C 00 06 importEnvSnapshot"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1C, 0x00, 0x06])) (.ok ⟨.importEnvSnapshot, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1D 00 06 preIxon"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1D, 0x00, 0x06])) (.ok ⟨.preIxon, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1E 00 06 ixccIncEntry"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1E, 0x00, 0x06])) (.ok ⟨.ixccIncEntry, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 1F 00 06 infraFleetSpec"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x1F, 0x00, 0x06])) (.ok ⟨.infraFleetSpec, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 20 00 06 infraStorageSpec"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x20, 0x00, 0x06])) (.ok ⟨.infraStorageSpec, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 21 00 06 infraCostPolicy"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x21, 0x00, 0x06])) (.ok ⟨.infraCostPolicy, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 22 00 06 infraReceipt"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x22, 0x00, 0x06])) (.ok ⟨.infraReceipt, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 23 00 06 infraWalEntry"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x23, 0x00, 0x06])) (.ok ⟨.infraWalEntry, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 24 00 06 ixCertWhirAcc (.ix.cert WHIR ACC)"
      (eqExcept (peekHeaderProduction (ByteArray.mk #[0xE9, 0x24, 0x00, 0x06]))
        (.ok ⟨.ixCertWhirAcc, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "E9 25 00 06 ixFfiWhirAcc (.ixffi WHIR ACC)"
      (eqExcept (peekHeaderProduction (ByteArray.mk #[0xE9, 0x25, 0x00, 0x06]))
        (.ok ⟨.ixFfiWhirAcc, some ⟨0x00, 0x06⟩, 4, none⟩))
    itBool "unallocated E9 26"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x26, 0x00, 0x06])) (.error (.unallocatedTag 0xE9 (some 0x26))))
    itBool "unallocated E0" (eqExcept (peekHeader (ByteArray.mk #[0xE0])) (.error (.unallocatedTag 0xE0 none)))
    itBool "test-only F9 11 rejected by default"
      (eqExcept (peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06])) (.error (.testOnlyTagRejected .legacyAkitaCat1)))
    itBool "test-only F9 11 accepted with allowTestOnly := true"
      (eqExcept (peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) (allowTestOnly := true))
        (.ok ⟨.legacyAkitaCat1, some ⟨0x00, 0x06⟩, 4, some .legacyAkitaCat1⟩))
    itBool "unallocated F9 23"
      (eqExcept (peekHeader (ByteArray.mk #[0xF9, 0x23, 0x00, 0x06])) (.error (.unallocatedTag 0xF9 (some 0x23))))
    itBool "E9 08 00 05 rejected versionMismatch"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x08, 0x00, 0x05]))
        (.error (.versionError (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩))))
    itBool "E9 08 00 07 rejected versionMismatch"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x08, 0x00, 0x07]))
        (.error (.versionError (.versionMismatch IxVersion.current ⟨0x00, 0x07⟩))))
    itBool "E9 08 01 00 rejected unsupportedMajor"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x08, 0x01, 0x00]))
        (.error (.versionError (.unsupportedMajor ⟨0x01, 0x00⟩))))
    itBool "E9 08 FF 00 rejected devVersionRejected"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x08, 0xFF, 0x00]))
        (.error (.versionError (.devVersionRejected ⟨0xFF, 0x00⟩))))
    itBool "E9 08 02 00 rejected unsupportedMajor"
      (eqExcept (peekHeader (ByteArray.mk #[0xE9, 0x08, 0x02, 0x00]))
        (.error (.versionError (.unsupportedMajor ⟨0x02, 0x00⟩))))
    itBool "core nibble C0 not top-level"
      (eqExcept (peekHeader (ByteArray.mk #[0xC0])) (.error (.notTopLevelTag 0xC0)))
    itBool "core nibble D0 not top-level"
      (eqExcept (peekHeader (ByteArray.mk #[0xD0])) (.error (.notTopLevelTag 0xD0)))

  LSpec.describe "validator IDs and SecurityLevel" do
    itBool "active validator IDs accepted"
      (([0, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List UInt8).all fun v => (validateValidatorId v).isOk)
    itBool "retired and reserved validator IDs rejected"
      (([1, 2, 6, 7, 8, 9, 18, 255] : List UInt8).all fun v => !(validateValidatorId v).isOk)
    itBool "SecurityLevel.qrom128HashOnly.code == 0x80" (SecurityLevel.qrom128HashOnly.code == 0x80)
    itBool "SecurityLevel.qrom100HashOnly.code == 0x64" (SecurityLevel.qrom100HashOnly.code == 0x64)
    itBool "SecurityLevel.conjecturedQrom128Lattice.code == 0x70" (SecurityLevel.conjecturedQrom128Lattice.code == 0x70)
    itBool "SecurityLevel.cat5LatticeSig.code == 0x71" (SecurityLevel.cat5LatticeSig.code == 0x71)
    itBool "SecurityLevel.legacyAkitaCat1.code == 0x21" (SecurityLevel.legacyAkitaCat1.code == 0x21)
    itBool "SecurityLevel.legacyAkitaCat1.isProductionAllowed == false"
      (SecurityLevel.legacyAkitaCat1.isProductionAllowed == false)
    itBool "SecurityLevel.qrom128HashOnly.isProductionAllowed == true"
      (SecurityLevel.qrom128HashOnly.isProductionAllowed == true)
    itBool "SecurityLevel.conjecturedQrom128Lattice.isProductionAllowed == true"
      (SecurityLevel.conjecturedQrom128Lattice.isProductionAllowed == true)

  LSpec.describe "retired Protocol v6 wire tags" do
    itBool "isRetiredV6ProofTag detects IXSTARK6\\0"
      (isRetiredV6ProofTag retiredIxStark6Tag == true)
    itBool "isRetiredV6ProofTag detects IXAIUR2\\0"
      (isRetiredV6ProofTag retiredIxAiur2Tag == true)
    itBool "isRetiredV6ProofTag detects IXAGGR2\\0"
      (isRetiredV6ProofTag retiredIxAggr2Tag == true)
    itBool "isRetiredV6ProofTag detects F8 00 00 06"
      (isRetiredV6ProofTag retiredF8StarkTag == true)
    itBool "peekHeader rejects retired F8 00 00 06 while plain F8 00 decodes as compileProof"
      (eqExcept (peekHeader retiredF8StarkTag) (.error (.retiredTag 0xF8 (some 0x00))) &&
       eqExcept (peekHeader (ByteArray.mk #[0xF8, 0x00])) (.ok ⟨.compileProof, none, 2, none⟩))
    itBool "F9 04 00 06 and F9 05 00 06 decode as CertiWHIR v7-128 / v7-128-zk (qrom128HashOnly)"
      (eqExcept (peekHeader (ByteArray.mk #[0xF9, 0x04, 0x00, 0x06]))
        (.ok ⟨.certiWhirV7_128, some ⟨0x00, 0x06⟩, 4, some .qrom128HashOnly⟩) &&
       eqExcept (peekHeader (ByteArray.mk #[0xF9, 0x05, 0x00, 0x06]))
        (.ok ⟨.certiWhirV7_128Zk, some ⟨0x00, 0x06⟩, 4, some .qrom128HashOnly⟩))
    itBool "isRetiredV6ProofTag does not flag Pure v7 F9 00/02/04/05"
      (isRetiredV6ProofTag (ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]) == false &&
       isRetiredV6ProofTag (ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]) == false &&
       isRetiredV6ProofTag (ByteArray.mk #[0xF9, 0x04, 0x00, 0x06]) == false &&
       isRetiredV6ProofTag (ByteArray.mk #[0xF9, 0x05, 0x00, 0x06]) == false)

  LSpec.itThunk "runAll: all 107 tags distinct, round-trip encodeHeader/peekHeader, and reject 0.5/0.7/1.0"
    fun () => liftM (m := IO) runAll

end Tests.Ix.TagRegistry

#print axioms Ix.IxVersion.current_is_v0_6
#print axioms Ix.IxVersion.unsupported_major_rejected
#print axioms Ix.IxVersion.zero_x_minor_mismatch_rejected
#print axioms Ix.IxVersion.dev_always_rejected
#print axioms Ix.TagRegistry.all_wireBytes_distinct
#print axioms Ix.TagRegistry.accFfi_slots_ok
#print axioms Ix.TagRegistry.whirAcc_slots_ok
#print axioms Ix.TagRegistry.all_roundtrip_peekHeader
#print axioms Ix.TagRegistry.roleTable_deprecated_migration_only
#print axioms Ix.TagRegistry.wave5a_new_slots_ok
#print axioms Ix.TagRegistry.ixde07_new_slots_ok
#print axioms Ix.TagRegistry.securityLevelOf_exact
#print axioms Ix.TagRegistry.retired_v6_tags_reserved

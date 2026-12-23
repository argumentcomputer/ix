/-
  Tests for `Ix.Version` and `Ix.TagRegistry`:
  - `IxVersion = [0x00, 0x06]`, `0xFF.*` dev rejection, standard SemVer rules
    (`0.x` minor epochs incompatible; `1.x` minor bumps compatible).
  - All 89 allocated `TagN(4)` enum entries bijective through `encodeHeader` / `peekHeader`
    (88 non-test-only; 88 non-deprecated; 87 strict production slots).
  - Live drift fixes (`E8 0D..10`), Wave 5A slots (`E8 0C` `roleTableV6`, `E9 14..16`),
    legacy `E8 03` `roleTable` deprecated migration-only, typed report/pin slots (`E9 0F..13`).
  - Frozen `0x0..0xD` core nibbles (zero Gratzer `Sig`/`Body` split).
  - Pure total `securityLevelOf` and fail-closed rejection matrix.
  - Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

module

public import Ix.Version
public import Ix.TagRegistry

set_option autoImplicit false

public section

namespace Tests.Ix.TagRegistry

open _root_.Ix
open _root_.Ix.TagRegistry

-- Exact count of allocated Ix 1.0 enum entries (7 + 17 + 23 + 16 + 7 + 11 + 8 = 89).
example : ObjectTag.all.length = 89 := by decide
example : (ObjectTag.all.filter (!·.isTestOnly)).length = 88 := by decide
example : (ObjectTag.all.filter (!·.isDeprecatedMigrationOnly)).length = 88 := by decide
example : (ObjectTag.all.filter (·.isProductionAllowed)).length = 87 := by decide

-- Current version and alpha-stage exact-match compatibility (post-1.0 rules deferred).
example : IxVersion.current = ⟨0x00, 0x06⟩ := rfl
example : IxVersion.isCompatibleSemver ⟨0x00, 0x06⟩ ⟨0x00, 0x06⟩ = true := by decide
example : IxVersion.isCompatibleSemver ⟨0x00, 0x06⟩ ⟨0x00, 0x07⟩ = false := by decide
example : IxVersion.isCompatibleSemver ⟨0x00, 0x05⟩ ⟨0x00, 0x06⟩ = false := by decide
example : IxVersion.isCompatibleMinorBump ⟨0x01, 0x00⟩ ⟨0x01, 0x01⟩ = false := by decide
example : IxVersion.isCompatibleMinorBump ⟨0x01, 0x01⟩ ⟨0x01, 0x00⟩ = false := by decide
example : IxVersion.isCompatibleMinorBump ⟨0x02, 0x00⟩ ⟨0x02, 0x01⟩ = false := by decide
example : IxVersion.isCompatibleSemver ⟨0x01, 0x00⟩ ⟨0x02, 0x00⟩ = false := by decide
example : IxVersion.isCompatibleSemver ⟨0xFF, 0x00⟩ ⟨0xFF, 0x00⟩ = false := by decide

-- Fail-closed reject matrix for versions.
example : IxVersion.validateProduction ⟨0xFF, 0x00⟩ = .error (.devVersionRejected ⟨0xFF, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0xFF, 0xFF⟩ = .error (.devVersionRejected ⟨0xFF, 0xFF⟩) := rfl
example : IxVersion.validateProduction ⟨0x01, 0x00⟩ = .error (.unsupportedMajor ⟨0x01, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0x02, 0x00⟩ = .error (.unsupportedMajor ⟨0x02, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0x04, 0x00⟩ = .error (.unsupportedMajor ⟨0x04, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0x00, 0x05⟩ = .error (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩) := rfl
example : IxVersion.validateProduction ⟨0x00, 0x07⟩ = .error (.versionMismatch IxVersion.current ⟨0x00, 0x07⟩) := rfl
example : IxVersion.validateSupported ⟨0x00, 0x05⟩ 0x06 = .error (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩) := rfl
example : IxVersion.validateSupported ⟨0x00, 0x07⟩ 0x06 = .error (.unsupportedMinor ⟨0x00, 0x07⟩ 0x06) := rfl

-- Fail-closed reject matrix for headers (retired, legacy, core nibbles, dev, unallocated, truncated).
example : peekHeader (ByteArray.mk #[]) = .error .emptyInput := rfl
example : peekHeader (ByteArray.mk #[0xE9]) = .error (.truncated 2 1) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x00, 0x00]) = .error (.versionError (.truncated 1)) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x01]) = .error (.retiredTag 0xE8 (some 0x01)) := rfl
example : peekHeader (ByteArray.mk #[0xF6]) = .error (.retiredTag 0xF6 none) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x06]) = .error (.legacyContainerSlot 0x06) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x0C]) = .ok ⟨.roleTableV6, none, 2, none⟩ := rfl
example : peekHeaderProduction (ByteArray.mk #[0xE8, 0x03]) = .error (.deprecatedMigrationOnlyTag .roleTable) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x03]) = .ok ⟨.roleTable, none, 2, none⟩ := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x14, 0x00, 0x06]) = .ok ⟨.tensorBlob, some ⟨0x00, 0x06⟩, 4, none⟩ := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x15, 0x00, 0x06]) = .ok ⟨.ixhBinderHints, some ⟨0x00, 0x06⟩, 4, none⟩ := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x16, 0x00, 0x06]) = .ok ⟨.ixsplitPlan, some ⟨0x00, 0x06⟩, 4, none⟩ := rfl
example : peekHeader (ByteArray.mk #[0xE0]) = .error (.unallocatedTag 0xE0 none) := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) = .error (.testOnlyTagRejected .legacyAkitaCat1) := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) (allowTestOnly := true) =
  .ok ⟨.legacyAkitaCat1, some ⟨0x00, 0x06⟩, 4, some .legacyAkitaCat1⟩ := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x23, 0x00, 0x06]) = .error (.unallocatedTag 0xF9 (some 0x23)) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x08, 0x00, 0x05]) = .error (.versionError (.versionMismatch IxVersion.current ⟨0x00, 0x05⟩)) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x08, 0x00, 0x07]) = .error (.versionError (.versionMismatch IxVersion.current ⟨0x00, 0x07⟩)) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x08, 0x01, 0x00]) = .error (.versionError (.unsupportedMajor ⟨0x01, 0x00⟩)) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x08, 0xFF, 0x00]) = .error (.versionError (.devVersionRejected ⟨0xFF, 0x00⟩)) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x08, 0x02, 0x00]) = .error (.versionError (.unsupportedMajor ⟨0x02, 0x00⟩)) := rfl
example : peekHeader (ByteArray.mk #[0xC0]) = .error (.notTopLevelTag 0xC0) := rfl
example : peekHeader (ByteArray.mk #[0xD0]) = .error (.notTopLevelTag 0xD0) := rfl

-- Active vs retired/reserved validator IDs.
example : ([0, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List UInt8).all
  (fun v => (validateValidatorId v).isOk) = true := by decide
example : ([1, 2, 6, 7, 8, 9, 18, 255] : List UInt8).all
  (fun v => !(validateValidatorId v).isOk) = true := by decide

-- SecurityLevel codes & production-allowed guard.
example : SecurityLevel.qrom128HashOnly.code = 0x80 := rfl
example : SecurityLevel.qrom100HashOnly.code = 0x64 := rfl
example : SecurityLevel.conjecturedQrom128Lattice.code = 0x70 := rfl
example : SecurityLevel.cat5LatticeSig.code = 0x71 := rfl
example : SecurityLevel.legacyAkitaCat1.code = 0x21 := rfl
example : SecurityLevel.legacyAkitaCat1.isProductionAllowed = false := rfl
example : SecurityLevel.qrom128HashOnly.isProductionAllowed = true := rfl
example : SecurityLevel.conjecturedQrom128Lattice.isProductionAllowed = true := rfl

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

end Tests.Ix.TagRegistry

#print axioms Ix.IxVersion.current_is_v0_6
#print axioms Ix.IxVersion.unsupported_major_rejected
#print axioms Ix.IxVersion.zero_x_minor_mismatch_rejected
#print axioms Ix.IxVersion.dev_always_rejected
#print axioms Ix.TagRegistry.all_wireBytes_distinct
#print axioms Ix.TagRegistry.all_roundtrip_peekHeader
#print axioms Ix.TagRegistry.roleTable_deprecated_migration_only
#print axioms Ix.TagRegistry.wave5a_new_slots_ok
#print axioms Ix.TagRegistry.securityLevelOf_exact

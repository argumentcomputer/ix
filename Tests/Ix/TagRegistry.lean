/-
  Tests for `Ix.Version` and `Ix.TagRegistry`:
  - `IxVersion = [0x01, 0x00]`, `0xFF.*` dev rejection, `minor`-bump rules.
  - All 85 active `TagN(4)` slots bijective through `encodeHeader` / `peekHeader`.
  - Live drift fixes (`E8 0D..10`), typed report/pin slots (`E9 0F..13`).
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

-- Exact count of allocated Ix 1.0 tags (7 + 16 + 20 + 16 + 7 + 11 + 8 = 85).
example : ObjectTag.all.length = 85 := by decide

-- Current version and minor-bump compatibility.
example : IxVersion.current = ⟨0x01, 0x00⟩ := rfl
example : IxVersion.isCompatibleMinorBump ⟨0x01, 0x00⟩ ⟨0x01, 0x01⟩ = true := by decide
example : IxVersion.isCompatibleMinorBump ⟨0x01, 0x01⟩ ⟨0x01, 0x00⟩ = false := by decide
example : IxVersion.isCompatibleMinorBump ⟨0x02, 0x00⟩ ⟨0x02, 0x01⟩ = false := by decide

-- Fail-closed reject matrix for versions.
example : IxVersion.validateProduction ⟨0xFF, 0x00⟩ = .error (.devVersionRejected ⟨0xFF, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0xFF, 0xFF⟩ = .error (.devVersionRejected ⟨0xFF, 0xFF⟩) := rfl
example : IxVersion.validateProduction ⟨0x02, 0x00⟩ = .error (.unsupportedMajor ⟨0x02, 0x00⟩) := rfl
example : IxVersion.validateProduction ⟨0x04, 0x00⟩ = .error (.unsupportedMajor ⟨0x04, 0x00⟩) := rfl
example : IxVersion.validateSupported ⟨0x01, 0x01⟩ 0x00 = .error (.unsupportedMinor ⟨0x01, 0x01⟩ 0x00) := rfl

-- Fail-closed reject matrix for headers (retired, legacy, core nibbles, dev, unallocated, truncated).
example : peekHeader (ByteArray.mk #[]) = .error .emptyInput := rfl
example : peekHeader (ByteArray.mk #[0xE9]) = .error (.truncated 2 1) := rfl
example : peekHeader (ByteArray.mk #[0xE9, 0x00, 0x01]) = .error (.versionError (.truncated 1)) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x01]) = .error (.retiredTag 0xE8 (some 0x01)) := rfl
example : peekHeader (ByteArray.mk #[0xF6]) = .error (.retiredTag 0xF6 none) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x06]) = .error (.legacyContainerSlot 0x06) := rfl
example : peekHeader (ByteArray.mk #[0xE8, 0x0C]) = .error (.legacyContainerSlot 0x0C) := rfl
example : peekHeader (ByteArray.mk #[0xE0]) = .error (.unallocatedTag 0xE0 none) := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x11, 0x01, 0x00]) = .error (.testOnlyTagRejected .legacyAkitaCat1) := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x11, 0x01, 0x00]) (allowTestOnly := true) =
  .ok ⟨.legacyAkitaCat1, some ⟨0x01, 0x00⟩, 4, some .legacyAkitaCat1⟩ := rfl
example : peekHeader (ByteArray.mk #[0xF9, 0x23, 0x01, 0x00]) = .error (.unallocatedTag 0xF9 (some 0x23)) := rfl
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
  -- Also confirm `minor` bump header `[0x01, 0x01]` is valid under production check
  -- and rejected under `maxMinor? = some 0x00`.
  let bumped := encodeHeader .b2m16Outboard ⟨0x01, 0x01⟩
  match peekHeader bumped with
  | .ok h =>
    if h.version? != some ⟨0x01, 0x01⟩ then
      throw <| IO.userError "TagRegistry: minor bump version mismatch"
  | .error e =>
    throw <| IO.userError s!"TagRegistry: minor bump rejected unexpectedly: {repr e}"
  match peekHeader bumped (maxMinor? := some 0x00) with
  | .error (.versionError (.unsupportedMinor ⟨0x01, 0x01⟩ 0x00)) => pure ()
  | other =>
    throw <| IO.userError s!"TagRegistry: strict maxMinor=0 failed to reject 1.1: {repr other}"
  IO.println s!"OK Tests.Ix.TagRegistry: {ObjectTag.all.length} tags verified"

end Tests.Ix.TagRegistry

#print axioms Ix.IxVersion.dev_always_rejected
#print axioms Ix.TagRegistry.all_wireBytes_distinct
#print axioms Ix.TagRegistry.all_roundtrip_peekHeader
#print axioms Ix.TagRegistry.securityLevelOf_exact

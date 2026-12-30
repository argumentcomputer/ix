/-
  Ix 0.6.0 "Bourbaki" Wire Version (`IxVersion = [major, minor]`).

  Standard SemVer policy:
  - During `0.x` (`major = 0x00`), each `0.minor` (`0.5`, `0.6`, `0.7`, ...)
    is its own breaking epoch (allowed to change `IxON`, `Address`, and verifier
    keys); `0.minor.patch` (`0.6.x`) is strictly off-wire and non-breaking.
  - Starting at `1.0` (`major >= 0x01`, reserved until production-ready),
    `major` is the breaking epoch and `minor <= maxSupported` is backward-compatible.
  - `0xFF.*` is permanently reserved for local dev/experimental branches and is
    rejected fail-closed by production policies.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix

/-- Outer 2-byte `Ix` wire version `[major, minor]`. -/
structure IxVersion where
  major : UInt8
  minor : UInt8
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace IxVersion

/-- Current production major epoch byte (`0x00` during `0.x`). -/
def MAJOR_CURRENT : UInt8 := 0x00

/-- Current production minor version byte (`0x06` for `Ix 0.6.0` "Bourbaki"). -/
def MINOR_CURRENT : UInt8 := 0x06

/-- Release codename for the current wire version. -/
def CODENAME : String := "Bourbaki"

/-- Future `Ix 1.0` major epoch byte (reserved until production-ready). -/
def MAJOR_V1 : UInt8 := 0x01

/-- Reserved major byte prefix (`0xFF.*`) for local dev / experimental objects. -/
def MAJOR_DEV : UInt8 := 0xFF

/-- Current canonical `Ix 0.6.0` ("Bourbaki") wire version (`[0x00, 0x06]`). -/
def current : IxVersion := ⟨MAJOR_CURRENT, MINOR_CURRENT⟩

/-- Byte length of an encoded `IxVersion`. -/
def wireSize : Nat := 2

/-- Structured validation failure for `IxVersion`. -/
inductive VersionError where
  | devVersionRejected (v : IxVersion)
  | unsupportedMajor (v : IxVersion)
  | unsupportedMinor (v : IxVersion) (maxSupported : UInt8)
  | versionMismatch (expected actual : IxVersion)
  | truncated (available : Nat)
  deriving BEq, DecidableEq, Repr

namespace VersionError

def toMessage : VersionError → String
  | .devVersionRejected v =>
    s!"IxVersion: dev/experimental version [{v.major}, {v.minor}] (0xFF.*) rejected in production"
  | .unsupportedMajor v =>
    s!"IxVersion: unsupported major epoch {v.major} (expected {MAJOR_CURRENT})"
  | .unsupportedMinor v maxMinor =>
    s!"IxVersion: unsupported minor version {v.minor} (max supported {maxMinor})"
  | .versionMismatch expected actual =>
    s!"IxVersion: expected [{expected.major}, {expected.minor}], got [{actual.major}, {actual.minor}]"
  | .truncated available =>
    s!"IxVersion: EOF, need 2 bytes, got {available}"

end VersionError

/-- Encode `IxVersion` as exact 2 bytes `[major, minor]`. -/
@[inline] def toBytes (v : IxVersion) : ByteArray :=
  (ByteArray.emptyWithCapacity 2).push v.major |>.push v.minor

/-- Decode `IxVersion` from bytes at `offset` without advancing any outer cursor. -/
def ofBytesAt? (bytes : ByteArray) (offset : Nat := 0) : Except VersionError IxVersion :=
  if h : offset + 1 < bytes.size then
    .ok ⟨bytes[offset]'(by omega), bytes[offset + 1]'h⟩
  else
    .error (.truncated (if offset ≤ bytes.size then bytes.size - offset else 0))

/-- True iff `v` falls in the permanently reserved dev range `0xFF.*`. -/
@[inline] def isDev (v : IxVersion) : Bool :=
  v.major == MAJOR_DEV

/-- Validate that `v` matches the current production SemVer epoch, failing closed
on `0xFF.*` dev versions, wrong major epochs (`0x01.*`, `0x02.*`, legacy `0x04.*`),
and (during `0.x`) any minor other than `MINOR_CURRENT` (`0x05`, `0x07`, ...). -/
def validateProduction (v : IxVersion) : Except VersionError IxVersion :=
  if v.major == MAJOR_DEV then
    .error (.devVersionRejected v)
  else if v.major != MAJOR_CURRENT then
    .error (.unsupportedMajor v)
  else if MAJOR_CURRENT == 0x00 && v.minor != MINOR_CURRENT then
    .error (.versionMismatch current v)
  else
    .ok v

/-- Validate `v` belongs to `MAJOR_CURRENT.*`, satisfies `v.minor ≤ maxMinor`,
and (during `0.x`) rejects older minor epochs (`v.minor < MINOR_CURRENT`). -/
def validateSupported (v : IxVersion) (maxMinor : UInt8 := current.minor) :
    Except VersionError IxVersion :=
  if v.major == MAJOR_DEV then
    .error (.devVersionRejected v)
  else if v.major != MAJOR_CURRENT then
    .error (.unsupportedMajor v)
  else if v.minor > maxMinor then
    .error (.unsupportedMinor v maxMinor)
  else if MAJOR_CURRENT == 0x00 && v.minor < MINOR_CURRENT then
    .error (.versionMismatch current v)
  else
    .ok v

/-- Validate exact equality with `expected`. -/
def validateExact (v : IxVersion) (expected : IxVersion := current) :
    Except VersionError IxVersion :=
  if v.major == MAJOR_DEV then
    .error (.devVersionRejected v)
  else if v == expected then
    .ok v
  else if v.major != expected.major then
    .error (.unsupportedMajor v)
  else
    .error (.versionMismatch expected v)

/-- Alpha-stage wire compatibility (`0.x`): strict exact-match only
(`fromVer == toVer` and non-dev `0xFF.*`). Post-`1.0` cross-version compatibility
rules are deferred until `1.0`. -/
@[inline] def isCompatibleSemver (fromVer toVer : IxVersion) : Bool :=
  !fromVer.isDev && fromVer == toVer

/-- Alias for `isCompatibleSemver` (exact-match only during `0.x` alpha). -/
@[inline] def isCompatibleMinorBump (fromVer toVer : IxVersion) : Bool :=
  isCompatibleSemver fromVer toVer

/-! ## Core Version Properties (Pure Total Proofs) -/

theorem current_is_v0_6 : current = ⟨0x00, 0x06⟩ := rfl

theorem current_toBytes : current.toBytes.data.toList = [0x00, 0x06] := by
  decide

theorem current_valid_production : validateProduction current = .ok current := by
  rfl

theorem dev_always_rejected (m : UInt8) :
    validateProduction ⟨0xFF, m⟩ = .error (.devVersionRejected ⟨0xFF, m⟩) := by
  simp [validateProduction, MAJOR_DEV]

theorem unsupported_major_rejected (maj min : UInt8) (hdev : maj ≠ 0xFF) (hcur : maj ≠ 0x00) :
    validateProduction ⟨maj, min⟩ = .error (.unsupportedMajor ⟨maj, min⟩) := by
  simp [validateProduction, MAJOR_DEV, MAJOR_CURRENT, hdev, hcur]

theorem zero_x_minor_mismatch_rejected (m : UInt8) (hm : m ≠ 0x06) :
    validateProduction ⟨0x00, m⟩ = .error (.versionMismatch current ⟨0x00, m⟩) := by
  simp [validateProduction, MAJOR_DEV, MAJOR_CURRENT, MINOR_CURRENT, hm]

theorem toBytes_size (v : IxVersion) : v.toBytes.size = 2 := by
  simp [toBytes, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

theorem ofBytesAt_toBytes (v : IxVersion) :
    ofBytesAt? v.toBytes 0 = .ok v := by
  cases v with
  | mk maj min =>
    unfold ofBytesAt? toBytes
    have hsz : (((ByteArray.emptyWithCapacity 2).push maj).push min).size = 2 := by
      simp [ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]
    have hlt : 0 + 1 < (((ByteArray.emptyWithCapacity 2).push maj).push min).size := by omega
    simp only [hlt, ↓reduceDIte]
    rfl

theorem toBytes_injective {a b : IxVersion} (h : a.toBytes = b.toBytes) : a = b := by
  have ha := ofBytesAt_toBytes a
  rw [h, ofBytesAt_toBytes b] at ha
  exact (Except.ok.inj ha).symm

end IxVersion

end Ix

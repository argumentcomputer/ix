/-
  Ix 1.0 Unified Wire Version (`IxVersion = [major, minor]`).

  Layer 2 of the three-layer versioning architecture:
  - `patch` (`1.0.x`) is strictly off-wire and 100% hash-preserving.
  - `minor` (`0x00..`) bumps only when wire framing or newly added object/suite
    schemas change newly emitted hashes; Layer 1 RFC 7693 `personal` tags omit
    `minor`, so unchanged canonical objects keep bit-identical 64-byte digests.
  - `major` (`0x01`) is the hard cryptographic epoch mandating 64-byte
    `BLAKE2b-512` `B2M16` addresses and the unified 4-bank `Ix.TagRegistry`.
  - `0xFF.*` is permanently reserved for local dev/experimental branches and is
    rejected fail-closed by production policies.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix

/-- Outer 2-byte `Ix 1.0` wire version `[major, minor]`. -/
structure IxVersion where
  major : UInt8
  minor : UInt8
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace IxVersion

/-- Production `Ix 1.0` major epoch byte. -/
def MAJOR_V1 : UInt8 := 0x01

/-- Reserved major byte prefix (`0xFF.*`) for local dev / experimental objects. -/
def MAJOR_DEV : UInt8 := 0xFF

/-- Current canonical `Ix 1.0` wire version (`[0x01, 0x00]`). -/
def current : IxVersion := ⟨0x01, 0x00⟩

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
    s!"IxVersion: unsupported major epoch {v.major} (expected {MAJOR_V1})"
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

/-- Validate that `v` belongs to the production `0x01.*` epoch, failing closed
on `0xFF.*` dev versions and any major epoch other than `0x01`. -/
def validateProduction (v : IxVersion) : Except VersionError IxVersion :=
  if v.major == MAJOR_DEV then
    .error (.devVersionRejected v)
  else if v.major != MAJOR_V1 then
    .error (.unsupportedMajor v)
  else
    .ok v

/-- Validate `v` belongs to `0x01.*` and does not exceed `maxMinor`. -/
def validateSupported (v : IxVersion) (maxMinor : UInt8 := current.minor) :
    Except VersionError IxVersion := do
  let v ← validateProduction v
  if v.minor > maxMinor then
    .error (.unsupportedMinor v maxMinor)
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

/-- True iff transitioning from `fromVer` to `toVer` is a valid non-breaking
`minor` bump within the `0x01` epoch (hash-preserving for unchanged objects
because Layer 1 RFC 7693 `personal` tags omit `minor`). -/
@[inline] def isCompatibleMinorBump (fromVer toVer : IxVersion) : Bool :=
  fromVer.major == MAJOR_V1 && toVer.major == MAJOR_V1 && fromVer.minor ≤ toVer.minor

/-! ## Core Version Properties (Pure Total Proofs) -/

theorem current_is_v1_0 : current = ⟨0x01, 0x00⟩ := rfl

theorem current_toBytes : current.toBytes.data.toList = [0x01, 0x00] := by
  decide

theorem current_valid_production : validateProduction current = .ok current := by
  rfl

theorem dev_always_rejected (m : UInt8) :
    validateProduction ⟨0xFF, m⟩ = .error (.devVersionRejected ⟨0xFF, m⟩) := by
  simp [validateProduction, MAJOR_DEV]

theorem unsupported_major_rejected (maj min : UInt8) (hdev : maj ≠ 0xFF) (hv1 : maj ≠ 0x01) :
    validateProduction ⟨maj, min⟩ = .error (.unsupportedMajor ⟨maj, min⟩) := by
  simp [validateProduction, MAJOR_DEV, MAJOR_V1, hdev, hv1]

theorem minor_bump_valid_production (m : UInt8) :
    validateProduction ⟨0x01, m⟩ = .ok ⟨0x01, m⟩ := by
  simp [validateProduction, MAJOR_DEV, MAJOR_V1]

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

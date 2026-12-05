/-
  Endpoint 1 native `Fp^3` STARK shrinker FFI bindings and envelope prefix checks.
  Supports both `--stark-128` (transparent Protocol v6) and `--stark-128-zk`
  (Protocol v6-zk, hiding by design, not formally stated) with zero trusted setup.
  The hashes are 32-byte BLAKE3: about 85-bit post-quantum collision resistance.
-/
module
public import Ix.Cli.FormalKeys
public import Ix.FormalProver
public import Ix.Store

public section
namespace Ix.Cli.StarkShrinker

/-- 9-byte magic prefix of Endpoint 1 shrunk `Fp^3` STARK envelopes (`IXSTARK6\0`). -/
def magic : ByteArray := "IXSTARK6\x00".toUTF8

/-- Whether `proof` carries an Endpoint 1 `IXSTARK6\0` shrunk STARK envelope. -/
def isShrunk (proof : ByteArray) : Bool :=
  proof.extract 0 magic.size == magic

/-- Schema version of an `IXSTARK6\0` envelope (bytes `9..11` little-endian), or
`none` if `proof` does not start with the `IXSTARK6\0` magic or is truncated.
- Version `1`: standalone `.ixa` Aiur shrinker (`Catalog` roots).
- Version `2`: compact 1-circuit Plonkish `FixedRoot` (`B3_All`) shrinker.
- Version `3`: either native 16-row `Blake3Air` Plonkish `FixedRoot` shrinker
  (141-byte header) or Lean-compiled Aiur FRI-tailored shrinker (143-byte
  header, disambiguated by `isAiurWideEnvelope`). -/
def envelopeVersion (proof : ByteArray) : Option UInt16 :=
  if isShrunk proof then
    match proof.data[magic.size]?, proof.data[magic.size + 1]? with
    | some lo, some hi => some (lo.toUInt16 ||| (hi.toUInt16 <<< 8))
    | _, _ => none
  else
    none

/-- Mode byte of an `IXSTARK6\0` envelope (byte `15`: `1` = transparent `--stark-128`
Protocol `v6`, `2` = hiding `--stark-128-zk` Protocol `v6-zk`), or `none` if truncated
or not an `IXSTARK6\0` envelope. -/
def envelopeMode (proof : ByteArray) : Option UInt8 :=
  if isShrunk proof then proof.data[magic.size + 6]? else none

private def readU32LE? (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 <= b.size then
    some (
      (b.get! off).toNat +
      ((b.get! (off + 1)).toNat <<< 8) +
      ((b.get! (off + 2)).toNat <<< 16) +
      ((b.get! (off + 3)).toNat <<< 24))
  else
    none

private def readLenPrefixed (b : ByteArray) (off : Nat) : Except String (ByteArray × Nat) := do
  let some len := readU32LE? b off
    | throw "truncated derived EP1 key length prefix"
  let start := off + 4
  if start + len > b.size then
    throw "truncated derived EP1 key payload"
  pure (b.extract start (start + len), start + len)

/-- Trusted outer verifying key and expected header metadata derived for pure-Lean
verification of a transparent `--stark-128` Plonkish `IXSTARK6\0` v2/v3 envelope. -/
structure DerivedPlonkishV6Key where
  blake3Air : Bool
  compactEncoding : Bool
  hops : Nat
  outerCircuits : Nat
  shrinkerVkDigest : ByteArray
  innerVkDigest : ByteArray
  claimDigest : ByteArray
  outerVkBytes : ByteArray
  expectedClaimsBytes : ByteArray

def decodeDerivedPlonkishV6Key (b : ByteArray) : Except String DerivedPlonkishV6Key := do
  if b.size < 104 then throw "truncated derived Plonkish v6 key blob"
  if b.get! 0 != 1 then throw s!"unexpected derived Plonkish v6 key tag {b.get! 0}"
  let blake3Air := b.get! 1 != 0
  let compactEncoding := b.get! 2 != 0
  let hops := (b.get! 3).toNat
  let some outerCircuits := readU32LE? b 4
    | throw "truncated outer_circuits"
  let shrinkerVkDigest := b.extract 8 40
  let innerVkDigest := b.extract 40 72
  let claimDigest := b.extract 72 104
  let (outerVkBytes, off1) ← readLenPrefixed b 104
  let (expectedClaimsBytes, off2) ← readLenPrefixed b off1
  if off2 != b.size then throw "trailing bytes in derived Plonkish v6 key blob"
  pure {
    blake3Air, compactEncoding, hops, outerCircuits,
    shrinkerVkDigest, innerVkDigest, claimDigest,
    outerVkBytes, expectedClaimsBytes
  }

/-- Trusted outer verifying key and expected header metadata derived for pure-Lean
verification of a transparent `--stark-128` Aiur `IXSTARK6\0` v3 envelope. -/
structure DerivedAiurV3V6Key where
  hops : Nat
  lowering : Nat
  keyPolicy : Nat
  pinVerified : Bool
  totalCircuits : Nat
  shrinkerVkDigest : ByteArray
  outerVkBytes : ByteArray
  expectedClaimsBytes : ByteArray

def decodeDerivedAiurV3V6Key (b : ByteArray) : Except String DerivedAiurV3V6Key := do
  if b.size < 41 then throw "truncated derived Aiur v3 v6 key blob"
  if b.get! 0 != 2 then throw s!"unexpected derived Aiur v3 v6 key tag {b.get! 0}"
  let hops := (b.get! 1).toNat
  let lowering := (b.get! 2).toNat
  let keyPolicy := (b.get! 3).toNat
  let pinVerified := b.get! 4 != 0
  let some totalCircuits := readU32LE? b 5
    | throw "truncated total_circuits"
  let shrinkerVkDigest := b.extract 9 41
  let (outerVkBytes, off1) ← readLenPrefixed b 41
  let (expectedClaimsBytes, off2) ← readLenPrefixed b off1
  if off2 != b.size then throw "trailing bytes in derived Aiur v3 v6 key blob"
  pure {
    hops, lowering, keyPolicy, pinVerified, totalCircuits,
    shrinkerVkDigest, outerVkBytes, expectedClaimsBytes
  }

/-- Trusted outer verifying key and expected claims derived for pure-Lean
verification of a transparent `--stark-128` standalone Aiur `IXSTARK6\0` v1 envelope. -/
structure DerivedV1V6Key where
  shrinkerVkDigest : ByteArray
  outerVkBytes : ByteArray
  expectedClaimsBytes : ByteArray

def decodeDerivedV1V6Key (b : ByteArray) : Except String DerivedV1V6Key := do
  if b.size < 33 then throw "truncated derived v1 v6 key blob"
  if b.get! 0 != 3 then throw s!"unexpected derived v1 v6 key tag {b.get! 0}"
  let shrinkerVkDigest := b.extract 1 33
  let (outerVkBytes, off1) ← readLenPrefixed b 33
  let (expectedClaimsBytes, off2) ← readLenPrefixed b off1
  if off2 != b.size then throw "trailing bytes in derived v1 v6 key blob"
  pure { shrinkerVkDigest, outerVkBytes, expectedClaimsBytes }

private def readU64LE? (b : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 <= b.size then
    some (
      (b.get! off).toUInt64 |||
      ((b.get! (off + 1)).toUInt64 <<< 8) |||
      ((b.get! (off + 2)).toUInt64 <<< 16) |||
      ((b.get! (off + 3)).toUInt64 <<< 24) |||
      ((b.get! (off + 4)).toUInt64 <<< 32) |||
      ((b.get! (off + 5)).toUInt64 <<< 40) |||
      ((b.get! (off + 6)).toUInt64 <<< 48) |||
      ((b.get! (off + 7)).toUInt64 <<< 56))
  else
    none

/-- Disambiguate a version-`3` `IXSTARK6\0` envelope between the 143-byte
Lean-compiled Aiur FRI-tailored header (`true`) and the 141-byte Plonkish
`Blake3Air` header (`false`). -/
def isAiurWideEnvelope (proof : ByteArray) : Bool :=
  if envelopeVersion proof != some 3 then false
  else
    let aiurExact :=
      proof.size >= 143 &&
      (let l := proof.get! 19; l >= 1 && l <= 3) &&
      (proof.get! 134 <= 1) &&
      (readU64LE? proof 135 == some (proof.size - 143).toUInt64)
    if aiurExact then true
    else
      let plonkishExact :=
        proof.size >= 141 &&
        (readU64LE? proof 133 == some (proof.size - 141).toUInt64)
      if plonkishExact then false
      else
        proof.size >= 143 &&
        (let l := proof.get! 19; l >= 1 && l <= 3) &&
        (let lb := (proof.get! 20).toUInt16 ||| ((proof.get! 21).toUInt16 <<< 8); lb >= 1 && lb <= 4) &&
        (proof.get! 134 <= 1)

/-- Hop count of an Aiur v3 envelope (byte `18`), or `none` when `proof` is not
an Aiur v3 envelope or is truncated. -/
def aiurEnvelopeHops (proof : ByteArray) : Option UInt8 :=
  if isAiurWideEnvelope proof then proof.data[magic.size + 9]? else none

/-- Return the 32-byte BLAKE3 content digest pinned for `verifier` in
`tools/formal-aiur.keys`. -/
def pinnedVerifierDigest : IO ByteArray := do
  let pin ← FormalKeys.pinned "verifier"
  let some addr := Address.fromString pin.identity
    | throw (IO.userError s!"malformed verifier artifact pin in tools/formal-aiur.keys: {pin.identity}")
  return addr.hash

/-- `(wideExportBin, wideExportCache)` for Lean `WideExport` (`lean-wide-v1`)
lowering: `IX_WIDE_EXPORT` / `IX_WIDE_EXPORT_CACHE` when both are set, else
`repoRoot?`'s `MultiStark/.lake/build/bin/wide_export` with the cache
`.lake/aiur/wide-export-cache` when that binary exists, else `("", "")`
(standalone `.ixa` `compiled-trace-v1` lowering). Read only with `--dev-keys`. -/
def resolveWideExport (repoRoot? : Option System.FilePath := none) : IO (String × String) := do
  match (← IO.getEnv "IX_WIDE_EXPORT"), (← IO.getEnv "IX_WIDE_EXPORT_CACHE") with
  | some bin, some cache =>
    if !bin.isEmpty && !cache.isEmpty then
      return (bin, cache)
  | _, _ => pure ()
  if let some root := repoRoot? then
    let bin := root / "MultiStark" / ".lake" / "build" / "bin" / "wide_export"
    if ← bin.pathExists then
      let cache := root / ".lake" / "aiur" / "wide-export-cache"
      return (bin.toString, cache.toString)
  return ("", "")

private def nonEmptyEnv (name : String) : IO (Option String) := do
  match ← IO.getEnv name with
  | some s => return if s.isEmpty then none else some s
  | none => return none

/-- The one line `--dev-keys` prints on stderr. -/
def devKeysWarning : String :=
  "WARNING: --dev-keys: the shrinker verifying keys are not checked against \
    tools/formal-aiur.keys; proofs made this way are marked as development \
    proofs and only `ix verify --dev-keys` accepts them"

/-- `(outerArtifact, hop1Artifact, hop1Layout)` for the Aiur v3 shrinker with
development keys (`--dev-keys`). -/
def resolveAiurArtifacts (verifierPath : String) (twoHop : Bool) :
    IO (String × String × String) := do
  let shrinkEnv? ← nonEmptyEnv "IX_STARK_SHRINK_ARTIFACT"
  let wrapEnv? ← nonEmptyEnv "IX_COMPRESS_WRAP_ARTIFACT"
  let layoutEnv := (← nonEmptyEnv "IX_COMPRESS_WRAP_LAYOUT").getD ""
  let outerPath := match shrinkEnv?, wrapEnv? with
    | some p, _ => p
    | none, some p => p
    | none, none => verifierPath
  let (hop1Path, hop1Layout) := if twoHop then
      match wrapEnv?, shrinkEnv? with
      | some w, _ => (w, layoutEnv)
      | none, some s => (s, layoutEnv)
      | none, none => ("", "")
    else
      ("", "")
  return (outerPath, hop1Path, hop1Layout)

/-- The environment variables only development keys read. -/
def devKeysVariables : Array String :=
  #["IX_STARK_SHRINK_ARTIFACT", "IX_COMPRESS_WRAP_ARTIFACT", "IX_COMPRESS_WRAP_LAYOUT",
    "IX_WIDE_EXPORT", "IX_WIDE_EXPORT_CACHE"]

/-- Print one line naming the set `devKeysVariables`, which the pinned
configuration ignores. -/
def noteIgnoredDevVariables : IO Unit := do
  let set ← devKeysVariables.filterM fun name => return (← nonEmptyEnv name).isSome
  unless set.isEmpty do
    IO.eprintln s!"note: ignoring {", ".intercalate set.toList} without --dev-keys: \
      the shrinker runs in its pinned configuration"

/-- The text the shrinker pins are read from (`tools/formal-aiur.keys`). -/
def pinText : String := Ix.FormalAiurKeys.text

/-- Shrink an inner Protocol `v6` proof into a self-verified `IXSTARK6\0` v3
Aiur envelope (143-byte header) with the Lean-compiled Aiur shrinker. -/
@[extern "rs_stark_shrinker_shrink_aiur"]
opaque shrinkAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v3 Aiur envelope (143-byte header) in Rust.
Used for hiding `--stark-128-zk` (`v6-zk`, out of Release 0.5 formal scope); transparent
`--stark-128` uses `deriveAiurV6KeyRaw` + pure-Lean `CertiFri.Stark.Profile.verifyBytesPinned`. -/
@[extern "rs_stark_shrinker_verify_aiur"]
opaque verifyAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO String

/-- Derive the trusted outer transparent Protocol `v6` (`stage_1_pinning = 1`) verifying key
and expected claims for an `IXSTARK6\0` v3 Aiur envelope WITHOUT running Rust STARK
verification, so `ix verify` verifies the proof purely in Lean via
`CertiFri.Stark.Profile.verifyBytesPinned`. -/
@[extern "rs_stark_shrinker_derive_aiur_v6_key"]
opaque deriveAiurV6KeyRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- The `shrinker` lines of `tools/formal-aiur.keys`, derived from the
recursive verifier artifact `outerArtifact`. -/
@[extern "rs_stark_shrinker_aiur_pins"]
opaque aiurPinLines (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray) :
  IO String

/-- Shrink an inner Protocol `v6` proof into a self-verified `IXSTARK6\0` v1
envelope under `--stark-128` (`isZk = false`) or `--stark-128-zk` (`isZk = true`)
using the Aiur recursive verifier `.ixa` artifact. -/
@[extern "rs_stark_shrinker_shrink"]
opaque shrinkRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v1 envelope in Rust (used for hiding
`--stark-128-zk`, out of Release 0.5 formal scope; transparent `--stark-128` uses
`deriveV1V6KeyRaw` + pure-Lean `CertiFri.Stark.Profile.verifyBytesPinned`). -/
@[extern "rs_stark_shrinker_verify"]
opaque verifyRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray) : IO String

/-- Derive the trusted outer transparent Protocol `v6` (`stage_1_pinning = 1`) verifying key
and expected claims for an `IXSTARK6\0` v1 envelope WITHOUT running Rust STARK verification. -/
@[extern "rs_stark_shrinker_derive_v1_v6_key"]
opaque deriveV1V6KeyRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray) : IO ByteArray

/-- Shrink a normalized `FixedRoot` aggregate root (`CheckEnv`) into a compact
`~400 KiB` 1-circuit Plonkish `IXSTARK6\0` v2 envelope under `--stark-128`
(`isZk = false`) or `--stark-128-zk` (`isZk = true`). -/
@[extern "rs_stark_shrinker_shrink_fixed_root"]
opaque shrinkFixedRootRaw (innerVk layoutBytes innerProof expectedClaim : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32) : IO ByteArray

/-- Shrink a normalized `FixedRoot` aggregate root (`CheckEnv`) into a compact
`~400 KiB` 1-circuit Plonkish `IXSTARK6\0` v2 (`B3_All`) or v3 (`Blake3Air`)
envelope with explicit `blake3Air`, `compactRoot`, and `ProverKeyCache` options
(`cacheDir` / `cacheMode` fall back to `IX_EP1_CACHE_DIR` / `IX_EP1_CACHE_MODE`
when empty). -/
@[extern "rs_stark_shrinker_shrink_fixed_root_with_options"]
opaque shrinkFixedRootWithOptionsRaw
  (innerVk layoutBytes innerProof expectedClaim : @& ByteArray)
  (cacheDir cacheMode : @& String)
  (isZk compact blake3Air compactRoot hasDevice : Bool)
  (device : UInt32) : IO ByteArray

/-- Independently verify a compact 1-circuit Plonkish `IXSTARK6\0` v2/v3 envelope
against the trusted aggregate verifying key, release `FixedRoot` layout, and
expected statement bytes (no `.ixa` recursive verifier artifact required),
returning the formatted honest trust & ZK metadata banner. -/
@[extern "rs_stark_shrinker_verify_fixed_root"]
opaque verifyFixedRootRaw (innerVk layoutBytes envelope expectedClaim : @& ByteArray) : IO String

/-- Independently verify a compact 1-circuit Plonkish `IXSTARK6\0` v2 (`B3_All`)
or v3 (`Blake3Air`) envelope in Rust (used for hiding `--stark-128-zk`, out of Release 0.5
formal scope; transparent `--stark-128` uses `deriveFixedRootV6KeyWithSystemRaw` +
pure-Lean `CertiFri.Stark.Profile.verifyBytesPinned`). -/
@[extern "rs_stark_shrinker_verify_fixed_root_with_system"]
opaque verifyFixedRootWithSystemRaw (aggr : @& FormalProver.System)
  (innerVk layoutBytes envelope expectedClaim : @& ByteArray) : IO String

/-- Derive the trusted outer transparent Protocol `v6` (`stage_1_pinning = 1`) verifying key
and materialized claims for a compact 1-circuit Plonkish `IXSTARK6\0` v2/v3 envelope WITHOUT
running Rust STARK verification, so `ix verify` verifies the proof purely in Lean via
`CertiFri.Stark.Profile.verifyBytesPinned`. -/
@[extern "rs_stark_shrinker_derive_fixed_root_v6_key_with_system"]
opaque deriveFixedRootV6KeyWithSystemRaw (aggr : @& FormalProver.System)
  (innerVk layoutBytes envelope expectedClaim : @& ByteArray) : IO ByteArray

end Ix.Cli.StarkShrinker
end

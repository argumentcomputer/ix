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

/-- Independently verify an `IXSTARK6\0` v3 Aiur envelope (143-byte header). -/
@[extern "rs_stark_shrinker_verify_aiur"]
opaque verifyAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO String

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

/-- Independently verify an `IXSTARK6\0` v1 envelope against the pinned verifier
artifact, expected inner VK digest, and expected claim digest, returning the
formatted honest trust & ZK metadata banner. -/
@[extern "rs_stark_shrinker_verify"]
opaque verifyRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray) : IO String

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
or v3 (`Blake3Air`) envelope against the trusted `aggr` system, accepting both
standard binary normalized roots (`innerVk`) and compact 8-ary normalized roots
(whose verifying key is derived on demand from trusted `aggr` + `layoutBytes`). -/
@[extern "rs_stark_shrinker_verify_fixed_root_with_system"]
opaque verifyFixedRootWithSystemRaw (aggr : @& FormalProver.System)
  (innerVk layoutBytes envelope expectedClaim : @& ByteArray) : IO String

end Ix.Cli.StarkShrinker
end

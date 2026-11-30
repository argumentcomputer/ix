/-
  Endpoint 1 native `Fp^3` STARK shrinker FFI bindings and envelope prefix checks.
  Supports both `--stark-128` (transparent Protocol v6) and `--stark-128-zk`
  (Protocol v6-zk, hiding by design, not formally stated) with zero trusted setup.
  The hashes are 32-byte BLAKE3: about 85-bit post-quantum collision resistance.

  `CheckEnv` roots shrink by default into the 1-circuit Plonkish `IXSTARK6\0` v2
  envelope and `Catalog` roots into the standalone `.ixa` Aiur v1 envelope.
  `--aiur-shrinker` selects the opt-in Lean-compiled Aiur shrinker
  (`shrinkAiurRaw` / `verifyAiurRaw`, `IXSTARK6\0` v3).
-/
module
public import Ix.Cli.FormalKeys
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
- Version `1`: standalone `.ixa` Aiur shrinker.
- Version `2`: compact 1-circuit Plonkish `FixedRoot` shrinker (default for `CheckEnv`).
- Version `3`: Lean-compiled Aiur shrinker (`--aiur-shrinker`; `lean-wide-v1` or
  `compiled-trace-v1` lowering, 1 or 2 hops). -/
def envelopeVersion (proof : ByteArray) : Option UInt16 :=
  if isShrunk proof then
    match proof.data[magic.size]?, proof.data[magic.size + 1]? with
    | some lo, some hi => some (lo.toUInt16 ||| (hi.toUInt16 <<< 8))
    | _, _ => none
  else
    none

/-- Hop count of a v3 envelope (byte `18`: after the magic, the envelope,
protocol and extension versions, the mode, FRI batching and codec bytes), or
`none` when `proof` is not a v3 envelope or is truncated. -/
def aiurEnvelopeHops (proof : ByteArray) : Option UInt8 :=
  if envelopeVersion proof == some 3 then proof.data[magic.size + 9]? else none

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
(standalone `.ixa` `compiled-trace-v1` lowering). Prover and verifier must call
this with the same `repoRoot?` so they choose the same lowering. -/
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

/-- The 32-byte digest named by the 64-hex-digit environment variable `name`,
or the empty pin when it is unset. -/
private def envDigest (name : String) : IO ByteArray := do
  match ← nonEmptyEnv name with
  | none => return ByteArray.empty
  | some hex =>
    let some addr := Address.fromString hex
      | throw (IO.userError s!"{name} must be 64 hex digits (a BLAKE3 digest)")
    return addr.hash

/-- `(outerArtifact, outerDigest, hop1Artifact, hop1Digest, hop1Layout)` for the
Aiur v3 shrinker:
- The outer package is `IX_STARK_SHRINK_ARTIFACT` (the `StarkShrink` `.ixa`),
  else `IX_COMPRESS_WRAP_ARTIFACT`, each pinned by the matching `*_DIGEST`
  variable when set; otherwise `verifierPath`, pinned by `pinnedDigest`.
- With `twoHop`, Hop 1 is `IX_COMPRESS_WRAP_ARTIFACT` (with optional
  `IX_COMPRESS_WRAP_LAYOUT`), else `IX_STARK_SHRINK_ARTIFACT`; with neither,
  the shrink runs in one hop over `verifierPath`.

An empty digest leaves that package unpinned; a non-empty one must match. -/
def resolveAiurArtifacts (verifierPath : String) (pinnedDigest : ByteArray)
    (twoHop : Bool) : IO (String × ByteArray × String × ByteArray × String) := do
  let shrinkEnv? ← nonEmptyEnv "IX_STARK_SHRINK_ARTIFACT"
  let wrapEnv? ← nonEmptyEnv "IX_COMPRESS_WRAP_ARTIFACT"
  let shrinkDigest ← envDigest "IX_STARK_SHRINK_ARTIFACT_DIGEST"
  let wrapDigest ← envDigest "IX_COMPRESS_WRAP_ARTIFACT_DIGEST"
  let layoutEnv := (← nonEmptyEnv "IX_COMPRESS_WRAP_LAYOUT").getD ""
  let (outerPath, outerDigest) := match shrinkEnv?, wrapEnv? with
    | some p, _ => (p, shrinkDigest)
    | none, some p => (p, wrapDigest)
    | none, none => (verifierPath, pinnedDigest)
  let (hop1Path, hop1Digest, hop1Layout) := if twoHop then
      match wrapEnv?, shrinkEnv? with
      | some w, _ => (w, wrapDigest, layoutEnv)
      | none, some s => (s, shrinkDigest, layoutEnv)
      | none, none => ("", ByteArray.empty, "")
    else
      ("", ByteArray.empty, "")
  return (outerPath, outerDigest, hop1Path, hop1Digest, hop1Layout)

/-- Shrink an inner Protocol `v6` proof (`CheckEnv` or `Catalog`) into a
self-verified `IXSTARK6\0` v3 envelope with the Lean-compiled Aiur shrinker:
one hop when `hop1Artifact = ""`, else two (`CompressWrap`, then `StarkShrink`),
under `OuterFriParams` (`lb=4, mla=3, lfp=8`) with `compact-v1` encoding. -/
@[extern "rs_stark_shrinker_shrink_aiur"]
opaque shrinkAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact : @& String) (expectedHop1Digest : @& ByteArray)
  (hop1LayoutPath : @& String)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32)
  (wideExportBin wideExportCache : @& String) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v3 Aiur envelope against trusted local
`.ixa` package(s), expected inner VK digest, and expected claim digest,
returning the formatted honest trust & ZK metadata banner. -/
@[extern "rs_stark_shrinker_verify_aiur"]
opaque verifyAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact : @& String) (expectedHop1Digest : @& ByteArray)
  (hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String) : IO String

/-- Shrink an inner Protocol `v6` proof into a self-verified `IXSTARK6\0` v1
envelope under `--stark-128` (`isZk = false`) or `--stark-128-zk` (`isZk = true`)
using the Aiur recursive verifier `.ixa` artifact. -/
@[extern "rs_stark_shrinker_shrink"]
opaque shrinkRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v1 (or v3) Aiur envelope against the
pinned verifier artifact, expected inner VK digest, and expected claim digest,
returning the formatted honest trust & ZK metadata banner. -/
@[extern "rs_stark_shrinker_verify"]
opaque verifyRaw (verifierArtifact : @& String) (expectedArtifactDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray) : IO String

/-- Shrink a normalized `FixedRoot` aggregate root (`CheckEnv`) into a compact
`~400 KiB` 1-circuit Plonkish `IXSTARK6\0` v2 envelope under `--stark-128`
(`isZk = false`) or `--stark-128-zk` (`isZk = true`). -/
@[extern "rs_stark_shrinker_shrink_fixed_root"]
opaque shrinkFixedRootRaw (innerVk layoutBytes innerProof expectedClaim : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32) : IO ByteArray

/-- Independently verify a compact 1-circuit Plonkish `IXSTARK6\0` v2 envelope
against the trusted aggregate verifying key, release `FixedRoot` layout, and
expected statement bytes (no `.ixa` recursive verifier artifact required),
returning the formatted honest trust & ZK metadata banner. -/
@[extern "rs_stark_shrinker_verify_fixed_root"]
opaque verifyFixedRootRaw (innerVk layoutBytes envelope expectedClaim : @& ByteArray) : IO String

end Ix.Cli.StarkShrinker
end

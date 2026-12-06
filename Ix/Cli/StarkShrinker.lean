/-
  Endpoint 1 native `Fp^3` STARK shrinker FFI bindings and envelope prefix checks.
  Supports both `--stark-128` (transparent Protocol v6) and `--stark-128-zk`
  (Protocol v6-zk, hiding by design, not formally stated) with zero trusted setup.
  The hashes are 32-byte BLAKE3: about 85-bit post-quantum collision resistance.

  `CheckEnv` and `Catalog` roots shrink with the Lean-compiled Aiur shrinker
  (`shrinkAiurRaw` / `verifyAiurRaw`, `IXSTARK6\0` v3). v3 keys
  are checked against the `shrinker` pins of `tools/formal-aiur.keys` unless
  `--dev-keys` is given.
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
- Version `1`: the retired standalone `.ixa` Aiur shrinker, which has no verifier.
- Version `2`: the Plonkish `FixedRoot` shrinker, which has no verifier.
- Version `3`: Lean-compiled Aiur shrinker (`CheckEnv` and `Catalog` roots; `lean-wide-v1` or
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

/-- Whether a v3 `IXSTARK6\0` envelope uses Protocol `v6-zk` (`mode_tag = 2`,
hiding) rather than transparent Protocol `v6` (`mode_tag = 1`), or `none` when
`proof` is not a v3 envelope, is truncated, or carries another mode tag. -/
def aiurEnvelopeIsZk (proof : ByteArray) : Option Bool :=
  if envelopeVersion proof == some 3 then
    match proof.data[magic.size + 6]? with
    | some 1 => some false
    | some 2 => some true
    | _ => none
  else
    none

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
(standalone `.ixa` `compiled-trace-v1` lowering). Read only with development keys
(`--dev-keys`); prover and verifier must call this with the same `repoRoot?`
so they choose the same lowering. -/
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
development keys (`--dev-keys`):
- The outer package is `IX_STARK_SHRINK_ARTIFACT` (the `StarkShrink` `.ixa`),
  else `IX_COMPRESS_WRAP_ARTIFACT`, else `verifierPath`.
- With `twoHop`, Hop 1 is `IX_COMPRESS_WRAP_ARTIFACT` (with optional
  `IX_COMPRESS_WRAP_LAYOUT`), else `IX_STARK_SHRINK_ARTIFACT`; with neither,
  the shrink runs in one hop over `verifierPath`.

Without development keys none of these variables is read: the shrinker runs
in its pinned configuration over the pinned recursive verifier artifact. -/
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

/-- Shrink an inner Protocol `v6` proof (`CheckEnv` or `Catalog`) into a
self-verified `IXSTARK6\0` v3 envelope with the Lean-compiled Aiur shrinker,
under `OuterFriParams` (`lb=4, mla=3, lfp=8`) with `compact-v1` encoding.
Without `devKeys` the shrink runs in the pinned configuration (one hop,
`compiled-trace-v1`) over `outerArtifact`, which must hash to
`expectedOuterDigest`; the derived key must equal its `shrinker` pin in
`pins`, and the Hop-1 and exporter arguments must be empty. With `devKeys`
the pins are not read, the envelope is marked as a development proof, and
the shrink runs in one hop when `hop1Artifact = ""`, else two
(`CompressWrap`, then `StarkShrink`). -/
@[extern "rs_stark_shrinker_shrink_aiur"]
opaque shrinkAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk compact hasDevice : Bool) (device : UInt32)
  (wideExportBin wideExportCache spillDir : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v3 Aiur envelope against trusted local
`.ixa` package(s), expected inner VK digest, and expected claim digest,
returning the formatted honest trust & ZK metadata banner. Without `devKeys`
the envelope must be a pinned-key proof whose key, and the key derived from
`outerArtifact`, equal the `shrinker` pin in `pins`. -/
@[extern "rs_stark_shrinker_verify_aiur"]
opaque verifyAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO String

/-- [`verifyAiurRaw`], returning the banner and what an independent verifier of the outer proof
reads (`OuterInputs.parse`). -/
@[extern "rs_stark_shrinker_verify_aiur_inputs"]
opaque verifyAiurInputsRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- What an independent verifier of an accepted `IXSTARK6\0` v3 outer proof reads: whether it
is hiding, the outer FRI profile's name (`balanced`, `fast`, `compact`), the outer verifying key
in CertiFRI's byte layout, derived by the Rust shrinker from the pinned package, the expected
claim (CertiFRI's claims encoding), the compact proof bytes of the envelope and the outer
system's fixed traces. -/
structure OuterInputs where
  zk : Bool
  profile : String
  key : ByteArray
  claims : ByteArray
  proof : ByteArray
  /-- The outer system's fixed traces, from the Rust shrinker
  (`stark_shrinker::fixed_trace_bytes`). -/
  fixed : ByteArray

private def readU32 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 4 ≤ b.size then
    some ((List.range 4).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

private def readPart (b : ByteArray) (pos : Nat) : Option (ByteArray × Nat) := do
  let len ← readU32 b pos
  if pos + 4 + len ≤ b.size then some (b.extract (pos + 4) (pos + 4 + len), pos + 4 + len)
  else none

/-- The banner and the inputs `verifyAiurInputsRaw` returns. -/
def OuterInputs.parse (b : ByteArray) : Option (String × OuterInputs) := do
  let (banner, p0) ← readPart b 0
  let zk ← if p0 < b.size then some (b.get! p0 != 0) else none
  let (profile, p1) ← readPart b (p0 + 1)
  let (key, p2) ← readPart b p1
  let (claims, p3) ← readPart b p2
  let (proof, p4) ← readPart b p3
  let (fixed, p5) ← readPart b p4
  if p5 != b.size then none
  let banner ← String.fromUTF8? banner
  let profile ← String.fromUTF8? profile
  return (banner, { zk, profile, key, claims, proof, fixed })

/-- The `shrinker` lines of `tools/formal-aiur.keys`, derived from the
recursive verifier artifact `outerArtifact` (which must hash to
`expectedOuterDigest`): one key of the pinned configuration per admitted
`(mode, profile)`. Builds each outer system on the CPU without proving. -/
@[extern "rs_stark_shrinker_aiur_pins"]
opaque aiurPinLines (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray) :
  IO String

end Ix.Cli.StarkShrinker
end

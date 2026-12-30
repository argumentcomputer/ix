import LSpec
import Tests.Ix.RecursiveKeyBinding
import Blake3.Rust
import MultiStark.Package
import Ix.Prover.FormalProver
import Ix.Cert.MultiStark.LookupsPlain
import Ix.Cert.MultiStark.Wire
import Ix.Cert.MultiStark.Transcript
import Ix.Cert.MultiStark.Preamble
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.StarkKey
import Ix.Cert.MultiStark.PinnedProductionVerifier

/-! # Protocol v6 ($\mathbb{F}_{p^3}$) Aiur Recursive Verifier Cross-Language Fixture Tests

Compiles the formal Aiur recursive verifier (`MultiStark.recursionProgram`, entry point
`MultiStark::verify_multi_stark_proof`) and executes it via `Ix.FormalProver` against
real Rust `multi-stark` Protocol `v6` ($\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - X - 1)$,
BLAKE3 `derive_key`, `FriBatching::Tensor`, `vk_digest`) binary fixtures covering:
1. Grouped preprocessed single-shard proof (`Tests/Fixtures/MultiStark/`)
2. Multi-shard proof with inactive fixed table (`Tests/Fixtures/MultiStark/two_shard/`)
3. Single-shard proof without preprocessed trace (`Tests/Fixtures/MultiStark/single_no_prep/`)
4. Two-shard proof with `MEMSEG = 16` cross-shard closure pairs (`Tests/Fixtures/MultiStark/memseg_two_shard/`)
5. Fixed-table circuit first (`Tests/Fixtures/MultiStark/prep_first/`), with mutants that put
   its fixed table at another height, each rejected

For every accepted fixture, verifies genuine proof acceptance AND rejection of tampered
proof tail, tampered proof header, tampered claims, truncated proof, the `v6` key layout, Protocol `v5` /
$\mathbb{F}_{p^2}$ / `FriBatching::Horner` header downgrade attacks, and a stage-1 pinning flag
other than `1`. Every accepted fixture is stage-1 pinned. The verifier also rejects a changed value at `z₀`, the key with its pinning flag cleared, and the
proof with its values at `z₀` stripped (under either flag).
-/

open LSpec
open Ix

namespace Tests.Ix.MultiStarkVerifier

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

private def setU16LE (bs : ByteArray) (offset : Nat) (val : UInt16) : ByteArray :=
  if offset + 1 < bs.size then
    let b0 := (val &&& 0xff).toUInt8
    let b1 := ((val >>> 8) &&& 0xff).toUInt8
    (bs.set! offset b0).set! (offset + 1) b1
  else
    bs

/-- Offset of the stage-1 pinning flag (the eighth `u16` header parameter) in a dense `v6` key. -/
private def pinFlagOffset : Nat := 52

private def pinFlag (sys : ByteArray) : Nat :=
  (sys.get! pinFlagOffset).toNat ||| ((sys.get! (pinFlagOffset + 1)).toNat <<< 8)

/-- The key with its stage-1 pinning flag replaced by `flag`. -/
private def withPinFlag (sys : ByteArray) (flag : UInt16) : ByteArray :=
  setU16LE sys pinFlagOffset flag

/-- The key in the layout of version `6`: version `6` and seven parameters, without the pinning
flag, as keys were written before layout `7`. -/
private def legacyV6Layout (sys : ByteArray) : ByteArray :=
  let v6 := setU16LE sys 0 6
  v6.extract 0 pinFlagOffset ++ v6.extract (pinFlagOffset + 2) v6.size

/-- The circuit count of a key (the `u16` after the eight parameters). -/
private def circuitCount (sys : ByteArray) : Nat :=
  (sys.get! (pinFlagOffset + 2)).toNat ||| ((sys.get! (pinFlagOffset + 3)).toNat <<< 8)

/-- The offset of the fixed-trace commitment's tag, before one `u16` index per circuit. -/
private def commitTagOffset (sys : ByteArray) : Nat := sys.size - 2 * circuitCount sys - 1

/-- Whether the key has no fixed-trace commitment (its commitment tag is `0`). -/
private def hasNoCommit (sys : ByteArray) : Bool := sys.get! (commitTagOffset sys) == 0

/-- A key without fixed traces given a one-root fixed-trace commitment: no circuit has a fixed
trace, so the commitment opens nothing. -/
private def withEmptyCommit (sys : ByteArray) : ByteArray :=
  let t := commitTagOffset sys
  sys.extract 0 t ++ ⟨#[1, 1, 0]⟩ ++ ⟨Array.replicate 32 7⟩ ++ sys.extract (t + 1) sys.size

private def readU64At (bs : ByteArray) (i : Nat) : Option Nat :=
  if i + 8 ≤ bs.size then
    some <| (List.range 8).foldl (fun acc k => acc ||| ((bs.get! (i + k)).toNat <<< (8 * k))) 0
  else none

/-- The end of a `Vec<Vec<Vec<EF>>>` of claimed values at `z₀` (bincode, `u64` lengths, an
extension element as three `u64`s) of `shards` shards starting at `i`, if it parses. -/
private def pinnedEnd (bs : ByteArray) (i shards : Nat) : Option Nat := do
  let n ← readU64At bs i
  guard (n == shards)
  let mut j := i + 8
  for _ in [0:n] do
    let m ← readU64At bs j
    guard (m ≤ 1024)
    j := j + 8
    for _ in [0:m] do
      let w ← readU64At bs j
      guard (w ≤ 1 <<< 16)
      j := j + 8 + 24 * w
  pure j

/-- Where the claimed values at `z₀` start in a pinned batch proof: the first offset from which
they parse to the end of the proof, with one entry per shard. -/
private def pinnedStart (prf : ByteArray) : Option Nat := do
  let shards ← readU64At prf 0
  (List.range prf.size).find? fun i => pinnedEnd prf i shards == some prf.size

private def pushUInt64LE (acc : ByteArray) (n : UInt64) : ByteArray := Id.run do
  let mut out := acc
  for i in [0:8] do
    out := out.push (n >>> (8 * i).toUInt64).toUInt8
  return out

private def packBlake3Digest (bs : ByteArray) : Array UInt64 := Id.run do
  let h := (Blake3.Rust.hash bs).val
  let mut words : Array UInt64 := Array.mkEmpty 8
  for i in [0:8] do
    let b0 := h.get! (4 * i) |>.toUInt64
    let b1 := h.get! (4 * i + 1) |>.toUInt64
    let b2 := h.get! (4 * i + 2) |>.toUInt64
    let b3 := h.get! (4 * i + 3) |>.toUInt64
    words := words.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return words

private def buildVerifyRequest (sys clm prf : ByteArray) : IO FormalProver.Request := do
  let args := packBlake3Digest sys ++ packBlake3Digest clm
  let mut layout := ByteArray.empty
  let mut bytes := ByteArray.empty
  for (chan, payload) in (#[(0, prf), (1, sys), (2, clm)] : Array (UInt64 × ByteArray)) do
    layout := pushUInt64LE layout chan
    layout := pushUInt64LE layout 0 -- byte stream
    layout := pushUInt64LE layout 1 -- key length = 1
    layout := pushUInt64LE layout 0 -- key = [0]
    layout := pushUInt64LE layout payload.size.toUInt64
    bytes := bytes ++ payload
  FormalProver.Request.buffers MultiStark.recursionEntry args layout bytes ByteArray.empty

private def checkProof (system : FormalProver.System) (sys clm prf : ByteArray) : IO Bool := do
  try
    let req ← buildVerifyRequest sys clm prf
    let out ← system.check req 0 false
    return out.status == 0
  catch _ =>
    return false

private def loadRecursionSystem : IO FormalProver.System := do
  let cacheDir : System.FilePath :=
    System.FilePath.mk ".lake/build/multistark-verifier-cache" / MultiStark.recursionDigest
  IO.FS.createDirAll cacheDir
  let pkgPath := cacheDir / "recursion.ixa"
  if !(← pkgPath.pathExists) then
    let bytes ← MultiStark.compilePackage (aggregate := false) (trace := true)
    IO.FS.writeBinFile pkgPath bytes
  let reg ← FormalProver.Registry.new
  let prog ← reg.load pkgPath.toString
  reg.system prog {}

private def fixtures : List (String × System.FilePath × Bool) := [
  ("grouped_prep_1shard", "Tests/Fixtures/MultiStark", false),
  ("two_shard", "Tests/Fixtures/MultiStark/two_shard", true),
  ("single_no_prep", "Tests/Fixtures/MultiStark/single_no_prep", false),
  ("memseg_two_shard", "Tests/Fixtures/MultiStark/memseg_two_shard", false),
  ("prep_first", "Tests/Fixtures/MultiStark/prep_first", false)
]

/-- Every committed fixture key, with its stage-1 pinning flag cleared, decodes under
`StarkSystem.fromBytes` and satisfies the full production static check
(`Ix.Cert.MultiStark.checkSystem`), matching the security floor and structural invariants
enforced in-circuit by `MultiStark.recursionProgram`. `StarkSystem.fromBytes` itself rejects a
key with the flag set. Every pinned fixture key also validates under `StarkKey.validateV6`
(enforcing `stage_1_pinning = 1` and the Release 0.5 security floor) and decodes under
`Cryptix.CertiFRI.P3.Wire.decodeKey` with `stage1Pinning = true`. -/
def admissibilitySuite : IO Spec := do
  let loaded ← fixtures.mapM fun (name, dir, _) => do
    let sys ← IO.FS.readBinFile (dir / "system.bin")
    return (name, sys)
  return do
    for (name, sys) in loaded do
      itBool s!"{name}: fixture carries stage-1 pinning" (pinFlag sys == 1)
      if pinFlag sys != 0 then
        itBool s!"{name}: StarkSystem.fromBytes rejects the pinned key"
          (Ix.Cert.MultiStark.StarkSystem.fromBytes sys).toBool.not
        match Ix.Cert.MultiStark.StarkKey.validateV6 sys with
        | .ok _ =>
          itBool s!"{name}: key passes StarkKey.validateV6 (stage_1_pinning = 1 + floor)" true
        | .error e =>
          itBool s!"{name}: StarkKey.validateV6 accepts the fixture key ({e})" false
        match Cryptix.CertiFRI.P3.Wire.decodeKey sys with
        | some k =>
          itBool s!"{name}: Cryptix.CertiFRI.P3.Wire.decodeKey sets stage1Pinning = true"
            k.params.stage1Pinning
        | none =>
          itBool s!"{name}: Cryptix.CertiFRI.P3.Wire.decodeKey accepts the fixture key" false
      match Ix.Cert.MultiStark.StarkSystem.fromBytes (withPinFlag sys 0) with
      | .ok s =>
        itBool s!"{name}: key decodes and satisfies checkSystem"
          (Ix.Cert.MultiStark.checkSystem s)
      | .error e =>
        itBool s!"{name}: StarkSystem.fromBytes accepts the key with the flag cleared ({e})" false

section DecoderParity

open Ix.Cert.MultiStark
open Cryptix.CertiFRI.P3

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def pushU16LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  buf.push ((n >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

private def floorParams : StarkParams := {
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20
}

private def makeSelfConsistent (params : StarkParams) (circuits : Array SysCircuit)
    (prepCommit : Option (Array D) := none)
    (prepIndices : Array (Option Nat) := Array.replicate circuits.size none) : StarkSystem :=
  { vkDigest := computeVkDigest circuits
    params := params
    circuits := circuits
    preprocessedCommit := prepCommit
    preprocessedIndices := prepIndices }

/-- Build raw wire bytes for a minimal 1-circuit verifying key with a single tag-1 (`ConstBig`)
node, optionally populating the canonical `vk_digest` when `rawVal` is a canonical Goldilocks
element. -/
private def rawSingleNodeConstBigKey (rawVal : Nat) (canonicalVk : Bool) : ByteArray := Id.run do
  let digest : D :=
    if canonicalVk then
      match Goldilocks.ofCanonical? (UInt64.ofNat rawVal) with
      | some v =>
        let c : SysCircuit := {
          mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
          maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0
          nodes := #[.const v], zeros := #[], lookups := #[]
        }
        computeVkDigest #[c]
      | none => default
    else
      default
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 7 -- key layout
  buf := pushU16LE buf 3
  buf := pushU16LE buf 1
  buf := buf ++ digest.toBytes
  buf := pushU16LE buf floorParams.logBlowup
  buf := pushU16LE buf floorParams.capHeight
  buf := pushU16LE buf floorParams.logFinalPolyLen
  buf := pushU16LE buf floorParams.maxLogArity
  buf := pushU16LE buf floorParams.numQueries
  buf := pushU16LE buf floorParams.commitPowBits
  buf := pushU16LE buf floorParams.queryPowBits
  buf := pushU16LE buf 0 -- stage-1 pinning flag
  buf := pushU16LE buf 1 -- circuit count
  buf := pushU16LE buf 1 -- mainWidth
  buf := pushU16LE buf 0 -- preprocessedWidth
  buf := pushU32LE buf 0 -- preprocessedHeight
  buf := pushU16LE buf 1 -- maxConstraintDegree
  buf := buf.push 1 -- lookupGroupSize
  buf := pushU16LE buf 1 -- nodeCount
  buf := pushU16LE buf 0 -- lookupPrefixLen
  buf := pushU64LE (buf.push 1) rawVal -- tag 1 (ConstBig) + u64 LE
  buf := pushU16LE buf 0 -- zeroCount
  buf := pushU16LE buf 0 -- lookupCount
  buf := buf.push 0 -- preprocessedCommit = none
  buf := pushU16LE buf 0xFFFF -- preprocessedIndices = #[none]
  return buf

private def expectErr {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error e => containsSubstr e needle
  | .ok _ => false

private def expectOkCheck (bytes : ByteArray) (pred : StarkSystem → Bool) : Bool :=
  match StarkSystem.fromBytes bytes with
  | .ok s => pred s
  | .error _ => false

/-- Parity and negative-control suite for the Lean verifying-key decoder (`StarkSystem.fromBytes`),
static system validator (`checkSystem` / `checkSystemWithFloor`), transcript shape binding
(`observeShape`), and executable `LookupsPlain` checker (`checkLookupsPlain`). -/
def decoderParitySuite : IO Spec := do
  let fixtureData ← fixtures.mapM fun (name, dir, hasInactivePrep) => do
    let sysBytes ← IO.FS.readBinFile (dir / "system.bin")
    let clmBytes ← IO.FS.readBinFile (dir / "claims.bin")
    let prfBytes ← IO.FS.readBinFile (dir / "proof.bin")
    return (name, hasInactivePrep, sysBytes, clmBytes, prfBytes)
  let baseRawBytes ← IO.FS.readBinFile (System.FilePath.mk "Tests/Fixtures/MultiStark" / "system.bin")
  let baseBytes := withPinFlag baseRawBytes 0
  let noPrepRawBytes ← IO.FS.readBinFile (System.FilePath.mk "Tests/Fixtures/MultiStark/single_no_prep" / "system.bin")
  let noPrepBytes := withPinFlag noPrepRawBytes 0
  return do
    -- 1. Positive checks on all 5 real Rust fixtures (including `prep_first`). Pinned keys run
    -- through the profile verifier (`PinnedVerifier.verifyBytesPinnedIx`, module
    -- `PinnedProductionVerifier`); `verifyBatchBytesWithFloor` runs on unpinned keys. The decoder
    -- checks read a key with its pinning flag cleared.
    for (name, hasInactivePrep, rawSys, clmBytes, prfBytes) in fixtureData do
      let pinned := pinFlag rawSys != 0
      if pinned then
        let hasUnsegMulti := match Cryptix.CertiFRI.P3.Wire.decodeKey rawSys, Cryptix.CertiFRI.P3.Wire.decodeBatchPinned prfBytes with
          | some k, some pb =>
            Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k && pb.batch.preamble.headers.size != 1
          | _, _ => false
        if hasUnsegMulti then
          itBool s!"{name}: PinnedVerifier.verifyBytesPinnedIx rejects multi-shard unsegmented ROM"
            (!Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedIx rawSys clmBytes prfBytes true hasInactivePrep)
          let rawOk := match Cryptix.CertiFRI.P3.Wire.decodeKey rawSys, Cryptix.CertiFRI.P3.Wire.pinnedBatchMessagesOf prfBytes with
            | some k, some msgs =>
              (Ix.Cert.MultiStark.PinnedVerifier.runtimeProfile k hasInactivePrep true).verifyBytesPinned
                rawSys clmBytes (Cryptix.CertiFRI.P3.Wire.encodeMessages msgs) prfBytes
            | _, _ => false
          itBool s!"{name}: CertiFri profile verifyBytesPinned accepts when inactive prep allowed" rawOk
        else
          itBool s!"{name}: PinnedVerifier.verifyBytesPinnedIx matches expected acceptance"
            (Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedIx rawSys clmBytes prfBytes true hasInactivePrep)
        if hasInactivePrep then
          itBool s!"{name}: PinnedVerifier strict active-preprocessed rejects inactive fixed table"
            (!Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedIx rawSys clmBytes prfBytes true false)
      let sysBytes := withPinFlag rawSys 0
      if !pinned then
        itBool s!"{name}: verifyBatchBytesWithFloor matches expected acceptance"
          (verifyBatchBytesWithFloor sysBytes clmBytes prfBytes none true hasInactivePrep)
        if hasInactivePrep then
          itBool s!"{name}: strict active-preprocessed rejects inactive fixed table"
            (!verifyBatchBytesWithFloor sysBytes clmBytes prfBytes none true false)
      match StarkSystem.fromBytes sysBytes with
      | .error e =>
        itBool s!"{name}: StarkSystem.fromBytes accepts the key with the flag cleared ({e})" false
      | .ok s =>
        itBool s!"{name}: toBytes round-trips byte-identically with the flag cleared"
          (s.toBytes == sysBytes)
        itBool s!"{name}: vkDigest matches recomputed computeVkDigest"
          (s.vkDigest == computeVkDigest s.circuits)
        itBool s!"{name}: passes checkSystemWithFloor(allowBelowFloor=true)"
          (checkSystemWithFloor s true)
        itBool s!"{name}: all circuits pass checkLookupsPlain"
          (s.circuits.all checkLookupsPlain)
        let sFloor := { s with params := floorParams }
        itBool s!"{name}: passes StarkSystem.fromBytes and checkSystem at production floor"
          (expectOkCheck sFloor.toBytes fun s2 => checkSystem s2 && s2 == sFloor)

    -- Load grouped_prep_1shard as base production-floor key for single-invariant mutations
    match StarkSystem.fromBytes baseBytes with
    | .error _ =>
      itBool "base fixture decode" false
    | .ok baseToy =>
      let base := { baseToy with params := floorParams }
      let baseFloorBytes := base.toBytes
      itBool "base production-floor key decodes and passes checkSystem"
        (expectOkCheck baseFloorBytes checkSystem)

      -- 2. Header downgrades, vk_digest mismatch, and transcript binding
      itBool "negative: Protocol v5 header rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (setU16LE baseFloorBytes 0 5)) "Protocol v6")
      itBool "negative: v6 key layout header (version 6) rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (setU16LE baseFloorBytes 0 6)) "key layout 7")
      itBool "negative: v6 key layout (no pinning flag) rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (legacyV6Layout baseFloorBytes)) "stage-1 pinning flag")
      match StarkSystem.fromBytes noPrepBytes with
      | .error _ =>
        itBool "single_no_prep fixture decode" false
      | .ok noPrepToy =>
        let noPrepFloorBytes := ({ noPrepToy with params := floorParams }).toBytes
        itBool "negative: fixed-trace commitment with no fixed trace rejected by fromBytes"
          (hasNoCommit noPrepFloorBytes &&
            expectErr (StarkSystem.fromBytes (withEmptyCommit noPrepFloorBytes))
              "commitment present with no preprocessed circuits")
      itBool "negative: Fp^2 extension_degree rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (setU16LE baseFloorBytes 2 2)) "cubic extension")
      itBool "negative: FriBatching::Horner tag rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (setU16LE baseFloorBytes 4 0)) "Tensor")
      itBool "negative: tampered vk_digest rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (flipByte baseFloorBytes 6)) "vk_digest")
      let badDigestSys := { base with vkDigest := default }
      itBool "negative: mismatched vkDigest rejected by checkSystem"
        (!checkSystem badDigestSys)
      itBool "transcript: observeShape absorbs recomputed vkDigest regardless of stale field"
        (observeShape (initialChallenger base.params) base ==
          observeShape (initialChallenger base.params) badDigestSys)
      let altCirc := { base.circuits[0]! with nodes := base.circuits[0]!.nodes.push (.const Goldilocks.one) }
      let altSys := { base with circuits := base.circuits.set! 0 altCirc }
      itBool "transcript: observeShape changes when circuit graph changes even with fixed vkDigest"
        (observeShape (initialChallenger base.params) base !=
          observeShape (initialChallenger base.params) altSys)

      -- 3. Lookup roots outside lookupPrefixLen
      let c0 := base.circuits[0]!
      let badPrefixC0 := { c0 with lookupPrefixLen := c0.lookupPrefixLen - 1 }
      let badPrefixSys := makeSelfConsistent floorParams (base.circuits.set! 0 badPrefixC0)
        base.preprocessedCommit base.preprocessedIndices
      itBool "negative: lookup root outside lookupPrefixLen rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badPrefixSys.toBytes) "lookup")
      itBool "negative: lookup root outside lookupPrefixLen rejected by checkSystem"
        (!checkSystem badPrefixSys)
      itBool "negative: lookup root outside lookupPrefixLen rejected by checkLookupsPlain"
        (!checkLookupsPlain badPrefixC0)
      let oobPrefixC0 := { c0 with lookupPrefixLen := c0.nodes.size + 1 }
      let oobPrefixSys := makeSelfConsistent floorParams (base.circuits.set! 0 oobPrefixC0)
        base.preprocessedCommit base.preprocessedIndices
      itBool "negative: lookupPrefixLen > nodes.size rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobPrefixSys.toBytes) "lookup_prefix_len")
      itBool "negative: lookupPrefixLen > nodes.size rejected by checkSystem"
        (!checkSystem oobPrefixSys)
      -- Separate multiplicity vs argument root outside lookupPrefixLen
      let badMultCirc : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 1
        nodes := #[.var .main .current 0, .const Goldilocks.one]
        zeros := #[], lookups := #[{ multiplicity := 1, args := #[0] }]
      }
      let badMultSys := makeSelfConsistent floorParams #[badMultCirc]
      itBool "negative: lookup multiplicity outside lookupPrefixLen rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badMultSys.toBytes) "multiplicity")
      itBool "negative: lookup multiplicity outside lookupPrefixLen rejected by checkLookupsPlain"
        (!checkLookupsPlain badMultCirc)

      -- 4. Derived maxConstraintDegree mismatch, blowup budget, and mul-DAG degree overflow
      let badDegHiC0 := { c0 with maxConstraintDegree := c0.maxConstraintDegree + 1 }
      let badDegHiSys := makeSelfConsistent floorParams (base.circuits.set! 0 badDegHiC0)
        base.preprocessedCommit base.preprocessedIndices
      itBool "negative: inflated maxConstraintDegree rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badDegHiSys.toBytes) "max_constraint_degree")
      itBool "negative: inflated maxConstraintDegree rejected by checkSystem"
        (!checkSystem badDegHiSys)
      let badDegLoC0 := { c0 with maxConstraintDegree := c0.maxConstraintDegree - 1 }
      let badDegLoSys := makeSelfConsistent floorParams (base.circuits.set! 0 badDegLoC0)
        base.preprocessedCommit base.preprocessedIndices
      itBool "negative: deflated maxConstraintDegree rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badDegLoSys.toBytes) "max_constraint_degree")
      itBool "negative: deflated maxConstraintDegree rejected by checkSystem"
        (!checkSystem badDegLoSys)
      let deg4Circ : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 4, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .main .current 0, .mul 0 0, .mul 1 1]
        zeros := #[2], lookups := #[]
      }
      let lowBlowupParams := { floorParams with logBlowup := 1, numQueries := 238 }
      let blowupExceedSys := makeSelfConsistent lowBlowupParams #[deg4Circ]
      let blowupOkSys := makeSelfConsistent floorParams #[deg4Circ]
      itBool "negative: degree exceeding blowup budget rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes blowupExceedSys.toBytes) "blowup")
      itBool "negative: degree exceeding blowup budget rejected by checkSystem"
        (!checkSystem blowupExceedSys)
      itBool "positive: degree within blowup budget accepted by fromBytes and checkSystem"
        (expectOkCheck blowupOkSys.toBytes checkSystem)
      let overflowNodes : Array GraphNode := Id.run do
        let mut ns : Array GraphNode := #[.var .main .current 0]
        for i in [0:32] do
          ns := ns.push (.mul i i)
        return ns
      let overflowCirc : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := overflowNodes, zeros := #[32], lookups := #[]
      }
      let overflowSys := makeSelfConsistent floorParams #[overflowCirc]
      itBool "negative: mul-DAG degree overflow rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes overflowSys.toBytes) "overflow")
      itBool "negative: mul-DAG degree overflow rejected by checkSystem"
        (!checkSystem overflowSys)

      -- 5. lookupGroupSize bounds (0 and 9 > MAX_LOOKUP_GROUP = 8; 8 accepted)
      let trivialCirc : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .main .current 0], zeros := #[0], lookups := #[]
      }
      let grp0Sys := makeSelfConsistent floorParams #[{ trivialCirc with lookupGroupSize := 0 }]
      let grp9Sys := makeSelfConsistent floorParams #[{ trivialCirc with lookupGroupSize := 9 }]
      let grp8Sys := makeSelfConsistent floorParams #[{ trivialCirc with lookupGroupSize := 8 }]
      itBool "negative: lookupGroupSize = 0 rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes grp0Sys.toBytes) "lookup group size")
      itBool "negative: lookupGroupSize = 0 rejected by checkSystem"
        (!checkSystem grp0Sys)
      itBool "negative: lookupGroupSize = 9 (> MAX_LOOKUP_GROUP) rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes grp9Sys.toBytes) "lookup group size")
      itBool "negative: lookupGroupSize = 9 (> MAX_LOOKUP_GROUP) rejected by checkSystem"
        (!checkSystem grp9Sys)
      itBool "positive: lookupGroupSize = 8 (MAX_LOOKUP_GROUP) accepted"
        (expectOkCheck grp8Sys.toBytes checkSystem)

      -- 6. Compiler-context parity (lookup prefix forbidden nodes & stage-2 reachable from zeros)
      let forbiddenPrefixNodes : List (String × GraphNode) := [
        ("Public(0)", .publicInput 0),
        ("IsFirstRow", .isFirstRow),
        ("IsLastRow", .isLastRow),
        ("IsTransition", .isTransition),
        ("Var(Stage2)", .var .stage2 .current 0)
      ]
      for (label, badNode) in forbiddenPrefixNodes do
        let rawBadCirc : SysCircuit := {
          mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
          maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 2
          nodes := #[.const Goldilocks.one, badNode]
          zeros := #[], lookups := #[{ multiplicity := 0, args := #[1] }]
        }
        let degs := sweepDegreesTotal rawBadCirc.nodes
        let expectedDeg := deriveLookupDegree degs rawBadCirc.lookups rawBadCirc.lookupGroupSize
        let badCirc := { rawBadCirc with maxConstraintDegree := expectedDeg }
        let badSys := makeSelfConsistent floorParams #[badCirc]
        itBool s!"negative: {label} in lookup prefix rejected by fromBytes"
          (expectErr (StarkSystem.fromBytes badSys.toBytes) "lookup prefix")
        itBool s!"negative: {label} in lookup prefix rejected by checkSystem"
          (!checkSystem badSys)
        itBool s!"negative: {label} in lookup prefix rejected by checkLookupsPlain"
          (!checkLookupsPlain badCirc)
      let s2ZeroDirect : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .stage2 .current 0], zeros := #[0], lookups := #[]
      }
      let s2DirectSys := makeSelfConsistent floorParams #[s2ZeroDirect]
      itBool "negative: stage-2 directly in zero constraint rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes s2DirectSys.toBytes) "stage-2")
      itBool "negative: stage-2 directly in zero constraint rejected by checkSystem"
        (!checkSystem s2DirectSys)
      let s2ZeroIndirect : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .stage2 .current 0, .mul 0 0, .neg 1], zeros := #[2], lookups := #[]
      }
      let s2IndirectSys := makeSelfConsistent floorParams #[s2ZeroIndirect]
      itBool "negative: stage-2 reachable from zero constraint rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes s2IndirectSys.toBytes) "stage-2")
      itBool "negative: stage-2 reachable from zero constraint rejected by checkSystem"
        (!checkSystem s2IndirectSys)
      let selZeroCirc : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .main .current 0, .isFirstRow, .mul 0 1]
        zeros := #[2], lookups := #[]
      }
      let selSys := makeSelfConsistent floorParams #[selZeroCirc]
      itBool "positive: selectors in zero constraints accepted"
        (expectOkCheck selSys.toBytes checkSystem)
      let selPubZeroCirc : SysCircuit := {
        mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0
        nodes := #[.var .main .current 0, .isFirstRow, .mul 0 1, .publicInput 0, .add 2 3]
        zeros := #[4], lookups := #[]
      }
      let selPubSys := makeSelfConsistent floorParams #[selPubZeroCirc]
      itBool "negative: public inputs in zero constraints rejected by fromBytes (constraintsPlainOk)"
        (expectErr (StarkSystem.fromBytes selPubSys.toBytes) "public")
      itBool "negative: public inputs in zero constraints rejected by checkSystem (constraintsPlainOk)"
        (!checkSystem selPubSys)

      -- 7. Preprocessed width/height consistency & power-of-two height
      let badPrepW : SysCircuit := { trivialCirc with preprocessedWidth := 1, preprocessedHeight := 0 }
      let badPrepWSys := makeSelfConsistent floorParams #[badPrepW]
      itBool "negative: preprocessedWidth > 0 with preprocessedHeight == 0 rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badPrepWSys.toBytes) "preprocessed_width")
      itBool "negative: preprocessedWidth > 0 with preprocessedHeight == 0 rejected by checkSystem"
        (!checkSystem badPrepWSys)
      let dummyRoot : D := base.vkDigest
      let badPrepH : SysCircuit := { trivialCirc with preprocessedWidth := 0, preprocessedHeight := 4 }
      let badPrepHSys := makeSelfConsistent floorParams #[badPrepH] (some #[dummyRoot]) #[some 0]
      itBool "negative: preprocessedWidth == 0 with preprocessedHeight > 0 rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badPrepHSys.toBytes) "preprocessed_width")
      itBool "negative: preprocessedWidth == 0 with preprocessedHeight > 0 rejected by checkSystem"
        (!checkSystem badPrepHSys)
      let nonPotPrepH : SysCircuit := { trivialCirc with preprocessedWidth := 1, preprocessedHeight := 3 }
      let nonPotSys := makeSelfConsistent floorParams #[nonPotPrepH] (some #[dummyRoot]) #[some 0]
      itBool "negative: non-power-of-two preprocessedHeight rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes nonPotSys.toBytes) "power of two")
      itBool "negative: non-power-of-two preprocessedHeight rejected by checkSystem"
        (!checkSystem nonPotSys)

      -- 8. Canonical ConstBig encodings
      for badVal in ([0, 1, 0xFFFF, Goldilocks.order, Goldilocks.order + 1, 0xFFFFFFFFFFFFFFFF] : List Nat) do
        let badBytes := rawSingleNodeConstBigKey badVal false
        itBool s!"negative: non-canonical ConstBig {badVal} rejected by fromBytes"
          (expectErr (StarkSystem.fromBytes badBytes) "non-canonical")
      for goodVal in ([0x10000, Goldilocks.order - 1] : List Nat) do
        let goodBytes := rawSingleNodeConstBigKey goodVal true
        itBool s!"positive: canonical ConstBig {goodVal} accepted and round-trips"
          (expectOkCheck goodBytes fun s => checkSystem s && s.toBytes == goodBytes)

      -- 9. Node index bounds, topological order, trailer, nonzero capHeight LDE check, PoW cap, EOF
      let oobPubSys := makeSelfConsistent floorParams
        #[{ trivialCirc with nodes := #[.publicInput 12], zeros := #[] }]
      itBool "negative: OOB Public(12) rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobPubSys.toBytes) "out of bounds")
      itBool "negative: OOB Public(12) rejected by checkSystem"
        (!checkSystem oobPubSys)
      let oobMainSys := makeSelfConsistent floorParams
        #[{ trivialCirc with nodes := #[.var .main .current 1], zeros := #[] }]
      itBool "negative: OOB Main var rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobMainSys.toBytes) "out of bounds")
      itBool "negative: OOB Main var rejected by checkSystem"
        (!checkSystem oobMainSys)
      let oobPrepSys := makeSelfConsistent floorParams
        #[{ trivialCirc with nodes := #[.var .preprocessed .current 0], zeros := #[] }]
      itBool "negative: OOB Preprocessed var rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobPrepSys.toBytes) "out of bounds")
      itBool "negative: OOB Preprocessed var rejected by checkSystem"
        (!checkSystem oobPrepSys)
      let oobS2Sys := makeSelfConsistent floorParams
        #[{ trivialCirc with nodes := #[.var .stage2 .current 3], zeros := #[] }]
      itBool "negative: OOB Stage2 var rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobS2Sys.toBytes) "out of bounds")
      itBool "negative: OOB Stage2 var rejected by checkSystem"
        (!checkSystem oobS2Sys)
      let oobZeroSys := makeSelfConsistent floorParams
        #[{ trivialCirc with zeros := #[5] }]
      itBool "negative: OOB zero root rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes oobZeroSys.toBytes) "out of bounds")
      itBool "negative: OOB zero root rejected by checkSystem"
        (!checkSystem oobZeroSys)
      let nonTopoSys := makeSelfConsistent floorParams
        #[{ trivialCirc with nodes := #[.neg 0], zeros := #[] }]
      itBool "negative: non-topological node rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes nonTopoSys.toBytes) "topological")
      itBool "negative: non-topological node rejected by checkSystem"
        (!checkSystem nonTopoSys)

      let missingCommitSys := { base with preprocessedCommit := none }
      itBool "negative: missing preprocessed commitment rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes missingCommitSys.toBytes) "missing preprocessed commitment")
      itBool "negative: missing preprocessed commitment rejected by checkSystem"
        (!checkSystem missingCommitSys)
      let extraCommitSys := makeSelfConsistent floorParams #[trivialCirc] (some #[dummyRoot]) #[none]
      itBool "negative: extraneous preprocessed commitment rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes extraCommitSys.toBytes) "no preprocessed circuits")
      itBool "negative: extraneous preprocessed commitment rejected by checkSystem"
        (!checkSystem extraCommitSys)
      let badRankSys := { base with preprocessedIndices := #[none, some 1] }
      itBool "negative: non-canonical preprocessed rank rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badRankSys.toBytes) "rank")
      itBool "negative: non-canonical preprocessed rank rejected by checkSystem"
        (!checkSystem badRankSys)
      let missingIdxSys := { base with preprocessedIndices := #[none, none] }
      itBool "negative: missing preprocessed index rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes missingIdxSys.toBytes) "preprocessed_height")
      itBool "negative: missing preprocessed index rejected by checkSystem"
        (!checkSystem missingIdxSys)
      for capN in ([0, 2, 3] : List Nat) do
        let badCapSys := { base with preprocessedCommit := some (Array.replicate capN dummyRoot) }
        itBool s!"negative: malformed preprocessed cap len {capN} rejected by fromBytes"
          (expectErr (StarkSystem.fromBytes badCapSys.toBytes) "roots")
        itBool s!"negative: malformed preprocessed cap len {capN} rejected by checkSystem"
          (!checkSystem badCapSys)

      -- Nonzero cap_height LDE root count check (height 2, logBlowup 2 => LDE log 3, capHeight 2 => 4 roots)
      let prep2Circ : SysCircuit := { trivialCirc with preprocessedWidth := 1, preprocessedHeight := 2 }
      let cap2Params := { floorParams with capHeight := 2 }
      let cap2GoodSys := makeSelfConsistent cap2Params #[prep2Circ] (some (Array.replicate 4 dummyRoot)) #[some 0]
      let cap2BadSys := makeSelfConsistent cap2Params #[prep2Circ] (some (Array.replicate 2 dummyRoot)) #[some 0]
      itBool "nonzero capHeight validates against preprocessed LDE height (4 roots ok, checkSystem rejects)"
        (expectOkCheck cap2GoodSys.toBytes fun s => !checkSystem s)
      itBool "negative: nonzero capHeight with unblown root count (2 roots) rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes cap2BadSys.toBytes) "roots")

      let badCommitPowSys := { base with params := { base.params with commitPowBits := 33 } }
      let badQueryPowSys := { base with params := { base.params with queryPowBits := 33 } }
      itBool "negative: commitPowBits > 32 rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badCommitPowSys.toBytes) "exceeds")
      itBool "negative: commitPowBits > 32 rejected by checkSystemWithFloor(true)"
        (!checkSystemWithFloor badCommitPowSys true)
      itBool "negative: queryPowBits > 32 rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes badQueryPowSys.toBytes) "exceeds")
      itBool "negative: queryPowBits > 32 rejected by checkSystemWithFloor(true)"
        (!checkSystemWithFloor badQueryPowSys true)
      itBool "negative: trailing byte rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (baseFloorBytes.push 0)) "trailing")
      itBool "negative: truncated key rejected by fromBytes"
        (expectErr (StarkSystem.fromBytes (baseFloorBytes.extract 0 (baseFloorBytes.size - 1))) "eof")

end DecoderParity

/-- The fixed-table circuit first (`prep_first/`), its log degree changed from 2
(a table of 4 rows) to each of these in the preamble header and the shard proof
(`prep_first/logdeg_<k>/proof.bin`, written by `crates/stark-verifier`'s fixture
test). A fixed table must be bound to its height (a historical soundness bug of
this verifier): with the fixed-table circuit first, the verifier meets the
height assertion of `StarkVerifier::ood_loop` before any other circuit's
out-of-domain check. -/
private def prepFirstHeightMutants : List Nat := [0, 1, 3, 4]

def suite : IO Spec := do
  let system ← loadRecursionSystem
  let loaded ← fixtures.mapM fun (name, dir, hasInactivePrep) => do
    let sys ← IO.FS.readBinFile (dir / "system.bin")
    let prf ← IO.FS.readBinFile (dir / "proof.bin")
    let clm ← IO.FS.readBinFile (dir / "claims.bin")
    return (name, hasInactivePrep, sys, prf, clm)
  let pfDir : System.FilePath := "Tests/Fixtures/MultiStark/prep_first"
  let pfSys ← IO.FS.readBinFile (pfDir / "system.bin")
  let pfClm ← IO.FS.readBinFile (pfDir / "claims.bin")
  let pfMutants ← prepFirstHeightMutants.mapM fun ld => do
    let bad ← IO.FS.readBinFile (pfDir / s!"logdeg_{ld}" / "proof.bin")
    return (ld, bad)
  let npDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep"
  let npSys ← IO.FS.readBinFile (npDir / "system.bin")
  let npClm ← IO.FS.readBinFile (npDir / "claims.bin")
  let badCpowPrf ← IO.FS.readBinFile (npDir / "nonzero_cpow" / "proof.bin")
  let lowDir : System.FilePath := npDir / "below_floor"
  let lowSys ← IO.FS.readBinFile (lowDir / "system.bin")
  let lowClm ← IO.FS.readBinFile (lowDir / "claims.bin")
  let lowPrf ← IO.FS.readBinFile (lowDir / "proof.bin")
  let upDir : System.FilePath := "Tests/Fixtures/MultiStark/unpinned_two_shard"
  let upSys ← IO.FS.readBinFile (upDir / "system.bin")
  let upClm ← IO.FS.readBinFile (upDir / "claims.bin")
  let upPrf ← IO.FS.readBinFile (upDir / "proof.bin")
  let upOnePrf ← IO.FS.readBinFile (upDir / "one_shard.bin")
  let admissibility ← admissibilitySuite
  let decoderParity ← decoderParitySuite
  return do
    it "the deployed key reader binds the canonical graph digest and lookup prefix" do
      Tests.Ix.RecursiveKeyBinding.check
    for (name, hasInactivePrep, sys, prf, clm) in loaded do
      if hasInactivePrep then
        -- Strict active-preprocessed invariant: `select_active_prep` rejects shards that
        -- deactivate a circuit with a fixed preprocessed table.
        it s!"{name}: strict active-preprocessed check rejects inactive fixed table" do
          expectFalse (← checkProof system sys clm prf)
      else
        it s!"{name}: valid Protocol v6 Fp^3 Rust proof accepted by Aiur verifier" do
          expect (← checkProof system sys clm prf)
        -- Negative control 1: flip a byte near the end of the proof (FRI/MMCS payload)
        it s!"{name}: tampered proof tail rejected" do
          let badPrf1 := flipByte prf (prf.size - 17)
          expectFalse (← checkProof system sys clm badPrf1)
        -- Negative control 2: flip a byte in the proof header/length prefix
        it s!"{name}: tampered proof header rejected" do
          let badPrf2 := flipByte prf (min 12 (prf.size - 1))
          expectFalse (← checkProof system sys clm badPrf2)
        -- Negative control 3: flip a byte in claims.bin
        it s!"{name}: tampered claims rejected" do
          let badClm := flipByte clm (clm.size - 1)
          expectFalse (← checkProof system sys badClm prf)
        -- Negative control 4: truncated proof rejected without panicking
        it s!"{name}: truncated proof rejected" do
          let truncPrf := prf.extract 0 (prf.size / 2)
          expectFalse (← checkProof system sys clm truncPrf)
        -- Negative control 5: Protocol v5 header downgrade rejected fail-closed
        it s!"{name}: Protocol v5 downgrade rejected fail-closed" do
          let v5Sys := setU16LE sys 0 5
          expectFalse (← checkProof system v5Sys clm prf)
        -- Negative control 5b: a key in the v6 layout, without the pinning flag, rejected
        it s!"{name}: v6 key layout rejected fail-closed" do
          expectFalse (← checkProof system (legacyV6Layout sys) clm prf)
        -- Negative control 5c: a fixed-trace commitment on a key with no fixed trace
        if hasNoCommit sys then
          it s!"{name}: fixed-trace commitment with no fixed trace rejected" do
            expectFalse (← checkProof system (withEmptyCommit sys) clm prf)
        -- Negative control 6: Fp^2 (extension_degree = 2) header downgrade rejected fail-closed
        it s!"{name}: Fp^2 (ext_degree=2) downgrade rejected fail-closed" do
          let fp2Sys := setU16LE sys 2 2
          expectFalse (← checkProof system fp2Sys clm prf)
        -- Negative control 7: FriBatching::Horner (tag 0) downgrade rejected fail-closed
        it s!"{name}: FriBatching::Horner downgrade rejected fail-closed" do
          let hornerSys := setU16LE sys 4 0
          expectFalse (← checkProof system hornerSys clm prf)
        -- Negative control 8: an eighth key parameter other than 0 or 1 is rejected.
        it s!"{name}: stage-1 pinning flag 2 rejected" do
          expectFalse (← checkProof system (withPinFlag sys 2) clm prf)
        if pinFlag sys != 0 then
          -- Negative controls 9-11 (stage-1 pinning): the claimed values at `z₀` close the
          -- proof. Clearing the flag (`stage_1_pinning = 0` downgrade) is rejected fail-closed.
          it s!"{name}: changed value at z0 rejected" do
            expectFalse (← checkProof system sys clm (flipByte prf (prf.size - 24)))
          it s!"{name}: cleared stage-1 pinning flag rejected" do
            expectFalse (← checkProof system (withPinFlag sys 0) clm prf)
          match pinnedStart prf with
          | none =>
            itBool s!"{name}: claimed values at z0 located in the proof" false
          | some start =>
            it s!"{name}: stripped values at z0 rejected" do
              expectFalse (← checkProof system sys clm (prf.extract 0 start))
            it s!"{name}: stripped values at z0 rejected with the flag cleared" do
              expectFalse (← checkProof system (withPinFlag sys 0) clm (prf.extract 0 start))
    -- Negative control 12: a fixed table at a height other than its own is rejected.
    for (ld, bad) in pfMutants do
      it s!"prep_first: fixed table of 4 rows at log degree {ld} rejected (height binding)" do
        expectFalse (← checkProof system pfSys pfClm bad)
    -- Negative control 13: non-zero commit PoW witness when commit_pow_bits == 0 is rejected.
    it "single_no_prep: nonzero commit PoW witness when commit_pow_bits == 0 rejected" do
      expectFalse (← checkProof system npSys npClm badCpowPrf)
    -- The unpinned key cannot enter recursion even with a valid one-shard proof.
    it "unpinned key: valid one-shard batch rejected" do
      expectFalse (← checkProof system upSys upClm upOnePrf)
    itBool "unpinned_two_shard: key without pinning flag set" (pinFlag upSys == 0)
    it "unpinned_two_shard: two shards without stage-1 pinning rejected" do
      expectFalse (← checkProof system upSys upClm upPrf)
    -- Negative control 14: natively valid below-floor proof rejected in-circuit.
    it "single_no_prep/below_floor: natively valid below-floor proof rejected in-circuit" do
      expectFalse (← checkProof system lowSys lowClm lowPrf)
    admissibility
    decoderParity

end Tests.Ix.MultiStarkVerifier

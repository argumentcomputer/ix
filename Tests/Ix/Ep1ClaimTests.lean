import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned

/-! # Claim-Binding Endpoint 1 Verifier Tests (`Tests.Ix.Ep1ClaimTests`)

Mathlib-free tests for the four claim-binding, key-pinning Endpoint 1 strict outer verifiers
and their shared claim/statement assembly functions:
- `Ix.Cert.MultiStark.Ep1Claim` (`ep1Allowed`, `ep1Statement`, `ep1OuterClaims` and `*32` twins),
- `Ix.Cert.MultiStark.OuterClaimPinned` (1-hop `"compact"` and `"balanced"`),
- `Ix.Cert.MultiStark.OuterClaimTiling2Pinned` (4-hop `lean-tiling2-v1` `"compact-lb5"` and
  `"balanced-lb5"`, `ep1Tiling2OuterClaims`, `ep1Tiling2OuterClaims32`).

Covers:
1. Compile-time checks on the four `verifyEp1Claim*_eq` equivalence theorem types.
2. Identity-blob, inner-statement, 1-hop outer-claim, and 4-hop terminal outer-claim byte sizes,
   `*32`-vs-reference parity, shape checks (`OuterCompact.outerClaimOkWideWithEntry` and
   `OuterCompact.outerClaimOkTiling2Checked`), and single-byte flip sensitivity.
3. Canonical frame round-trip (matching `OuterCompiled.encodeEp1Frame` / `decodeEp1Frame` as
   emitted by `Scripts/Ep1/MakeEp1Frame.lean` and `Scripts/Ep1/MakeEp1Tiling2Frame.lean`),
   malformed-frame rejection, wrong-VK / cross-profile / 1-hop-vs-4-hop / ZK-VK rejection, and
   pinned-VK-matching rejection of empty, bogus, and trailing-byte compact proofs — checking
   compiled-vs-spec parity on every case.
-/

set_option autoImplicit false

namespace Tests.Ix.Ep1ClaimTests

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompiled

/-- Compile-time sanity check that the 1-hop compact claim-binding equivalence theorem has the expected type. -/
example : ∀ bs : ByteArray,
    verifyEp1ClaimCompactPinned bs = verifyEp1ClaimCompactPinnedSpec bs :=
  verifyEp1ClaimCompactPinned_eq

/-- Compile-time sanity check that the 1-hop balanced claim-binding equivalence theorem has the expected type. -/
example : ∀ bs : ByteArray,
    verifyEp1ClaimBalancedPinned bs = verifyEp1ClaimBalancedPinnedSpec bs :=
  verifyEp1ClaimBalancedPinned_eq

/-- Compile-time sanity check that the 4-hop tiling2 compact claim-binding equivalence theorem has the expected type. -/
example : ∀ bs : ByteArray,
    verifyEp1ClaimTiling2CompactPinned bs = verifyEp1ClaimTiling2CompactPinnedSpec bs :=
  verifyEp1ClaimTiling2CompactPinned_eq

/-- Compile-time sanity check that the 4-hop tiling2 balanced claim-binding equivalence theorem has the expected type. -/
example : ∀ bs : ByteArray,
    verifyEp1ClaimTiling2BalancedPinned bs = verifyEp1ClaimTiling2BalancedPinnedSpec bs :=
  verifyEp1ClaimTiling2BalancedPinned_eq

private def tiling2Dir : System.FilePath := "tools/ep1-tiling2"
private def balancedUnpinnedDir : System.FilePath := "Tests/Fixtures/Ep1/balanced_unpinned"

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

private def appendZero (bs : ByteArray) : ByteArray :=
  bs.push 0x00

/-- Build the canonical `[u32 LE vkLen][vk][u32 LE claimLen][claim][u32 LE compactLen][compact]`
frame with native `ByteArray` appends, matching `OuterCompiled.encodeEp1Frame` without quadratic
byte-by-byte copying in the interpreter. -/
private def fastFrame (vk claim compact : ByteArray) : ByteArray :=
  let b := OuterCompiled.pushU32 ByteArray.empty vk.size ++ vk
  let b := OuterCompiled.pushU32 b claim.size ++ claim
  OuterCompiled.pushU32 b compact.size ++ compact

private def allByteFlipsDistinct (f : ByteArray → ByteArray) (bs : ByteArray) : Bool :=
  let base := f bs
  !bs.isEmpty && (List.range bs.size).all (fun i => f (flipByte bs i) != base)

private def wideClaimOk (c : ByteArray) : Bool :=
  let stmtDigest := (Cryptix.CertiFRI.P3.Blake3.hash (ep1Statement32 c)).toBytes
  OuterCompact.outerClaimOkWideWithEntry 0 (ep1OuterClaims32 c)
    Ep1Claim.pinnedAggrCVkDigest.toBytes stmtDigest

private def tiling2ClaimOk (c : ByteArray) : Bool :=
  let stmtDigest := (Cryptix.CertiFRI.P3.Blake3.hash (ep1Statement32 c)).toBytes
  OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
    OuterCompiled.ep1Tiling2HopPins (OuterCompiled.ep1Tiling2OuterClaims32 c)
    Ep1Claim.pinnedAggrCVkDigest.toBytes stmtDigest

private structure VerifierEntry where
  name : String
  compiled : ByteArray → Bool
  spec : ByteArray → Bool

private def vCompact : VerifierEntry :=
  { name := "ep1-claim-compact"
    compiled := verifyEp1ClaimCompactPinned
    spec := verifyEp1ClaimCompactPinnedSpec }

private def vBalanced : VerifierEntry :=
  { name := "ep1-claim-balanced"
    compiled := verifyEp1ClaimBalancedPinned
    spec := verifyEp1ClaimBalancedPinnedSpec }

private def vT2Compact : VerifierEntry :=
  { name := "ep1-claim-tiling2-compact"
    compiled := verifyEp1ClaimTiling2CompactPinned
    spec := verifyEp1ClaimTiling2CompactPinnedSpec }

private def vT2Balanced : VerifierEntry :=
  { name := "ep1-claim-tiling2-balanced"
    compiled := verifyEp1ClaimTiling2BalancedPinned
    spec := verifyEp1ClaimTiling2BalancedPinnedSpec }

private def allVerifiers : List VerifierEntry :=
  [vCompact, vBalanced, vT2Compact, vT2Balanced]

private def checkBool (label : String) (ok : Bool) (detail : String := "") : IO Bool := do
  let suffix := if detail.isEmpty then "" else s!": {detail}"
  IO.println s!"[{if ok then "PASS" else "FAIL"}] {label}{suffix}"
  return ok

private def checkVerifier (v : VerifierEntry) (label : String) (frame : ByteArray)
    (expected : Bool) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let gotCompiled ← IO.lazyPure fun _ => v.compiled frame
  let t1 ← IO.monoNanosNow
  let gotSpec ← IO.lazyPure fun _ => v.spec frame
  let t2 ← IO.monoNanosNow
  let msCompiled := (t1 - t0).toFloat / 1e6
  let msSpec := (t2 - t1).toFloat / 1e6
  let ok := gotCompiled == expected && gotSpec == expected && gotCompiled == gotSpec
  IO.println s!"[{if ok then "PASS" else "FAIL"}] [{v.name}] {label}: expected={expected} compiled={gotCompiled} ({msCompiled} ms) spec={gotSpec} ({msSpec} ms)"
  return ok

def run : IO UInt32 := do
  let mut failures : Array String := #[]

  let empty := ByteArray.empty
  let sample := "sample-claim".toUTF8
  let singleZero := ByteArray.mk #[0x00]
  let aggrVkBytes := Ep1Claim.pinnedAggrCVkDigest.toBytes
  let emptyStmtDigest := (Cryptix.CertiFRI.P3.Blake3.hash (ep1Statement32 empty)).toBytes
  let sampleStmtDigest := (Cryptix.CertiFRI.P3.Blake3.hash (ep1Statement32 sample)).toBytes

  -- 1. Claim/statement assembly, sizes, parity, and distinctness
  let claimChecks : List (String × Bool × String) := [
    ("ep1Allowed size=80 and ep1Allowed32 parity",
      ep1Allowed.size == 80 && ep1Allowed32 == ep1Allowed,
      s!"size={ep1Allowed.size}"),
    ("ep1Statement empty size=160 and ep1Statement32 parity",
      (ep1Statement empty).size == 160 && ep1Statement32 empty == ep1Statement empty,
      s!"size={(ep1Statement empty).size}"),
    ("ep1Statement sample size=160 and ep1Statement32 parity",
      (ep1Statement sample).size == 160 && ep1Statement32 sample == ep1Statement sample,
      s!"size={(ep1Statement sample).size}"),
    ("ep1Statement32 distinguishes empty vs sample",
      ep1Statement32 empty != ep1Statement32 sample, ""),
    ("ep1OuterClaims empty size=160 and ep1OuterClaims32 parity",
      (ep1OuterClaims empty).size == 160 && ep1OuterClaims32 empty == ep1OuterClaims empty,
      s!"size={(ep1OuterClaims empty).size}"),
    ("ep1OuterClaims sample size=160 and ep1OuterClaims32 parity",
      (ep1OuterClaims sample).size == 160 && ep1OuterClaims32 sample == ep1OuterClaims sample,
      s!"size={(ep1OuterClaims sample).size}"),
    ("ep1OuterClaims32 distinguishes empty vs sample",
      ep1OuterClaims32 empty != ep1OuterClaims32 sample, ""),
    ("ep1OuterClaims32 distinguishes empty vs single 0x00 byte",
      ep1OuterClaims32 empty != ep1OuterClaims32 singleZero, ""),
    ("outerClaimOkWideWithEntry 0 accepts ep1OuterClaims32 empty",
      wideClaimOk empty == true, ""),
    ("outerClaimOkWideWithEntry 0 accepts ep1OuterClaims32 sample",
      wideClaimOk sample == true, ""),
    ("outerClaimOkWideWithEntry rejects wrong entry index 1",
      OuterCompact.outerClaimOkWideWithEntry 1 (ep1OuterClaims32 sample) aggrVkBytes
        sampleStmtDigest == false, ""),
    ("outerClaimOkWideWithEntry rejects mismatched statement digest",
      OuterCompact.outerClaimOkWideWithEntry 0 (ep1OuterClaims32 empty) aggrVkBytes
        sampleStmtDigest == false, ""),
    ("outerClaimOkWideWithEntry rejects flipped outer-claim byte",
      OuterCompact.outerClaimOkWideWithEntry 0 (flipByte (ep1OuterClaims32 sample) 96)
        aggrVkBytes sampleStmtDigest == false, ""),
    ("ep1Tiling2OuterClaims32 empty size=176 and parity",
      (OuterCompiled.ep1Tiling2OuterClaims32 empty).size == 176 &&
        OuterCompiled.ep1Tiling2OuterClaims32 empty == OuterCompiled.ep1Tiling2OuterClaims empty,
      s!"size={(OuterCompiled.ep1Tiling2OuterClaims32 empty).size}"),
    ("ep1Tiling2OuterClaims32 sample size=176 and parity",
      (OuterCompiled.ep1Tiling2OuterClaims32 sample).size == 176 &&
        OuterCompiled.ep1Tiling2OuterClaims32 sample == OuterCompiled.ep1Tiling2OuterClaims sample,
      s!"size={(OuterCompiled.ep1Tiling2OuterClaims32 sample).size}"),
    ("ep1Tiling2OuterClaims? empty matches ep1Tiling2OuterClaims32",
      (match OuterCompiled.ep1Tiling2OuterClaims? empty with
      | some bs => bs == OuterCompiled.ep1Tiling2OuterClaims32 empty
      | none => false), ""),
    ("ep1Tiling2OuterClaims? sample matches ep1Tiling2OuterClaims32",
      (match OuterCompiled.ep1Tiling2OuterClaims? sample with
      | some bs => bs == OuterCompiled.ep1Tiling2OuterClaims32 sample
      | none => false), ""),
    ("ep1Tiling2OuterClaims32 distinguishes empty vs sample",
      OuterCompiled.ep1Tiling2OuterClaims32 empty != OuterCompiled.ep1Tiling2OuterClaims32 sample, ""),
    ("ep1Tiling2OuterClaims32 distinguishes empty vs single 0x00 byte",
      OuterCompiled.ep1Tiling2OuterClaims32 empty != OuterCompiled.ep1Tiling2OuterClaims32 singleZero, ""),
    ("outerClaimOkTiling2Checked accepts ep1Tiling2OuterClaims32 empty",
      tiling2ClaimOk empty == true, ""),
    ("outerClaimOkTiling2Checked accepts ep1Tiling2OuterClaims32 sample",
      tiling2ClaimOk sample == true, ""),
    ("outerClaimOkTiling2Checked rejects statementRoot=false",
      OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec false
        OuterCompiled.ep1Tiling2HopPins (OuterCompiled.ep1Tiling2OuterClaims32 sample)
        aggrVkBytes sampleStmtDigest == false, ""),
    ("outerClaimOkTiling2Checked rejects empty hopPins",
      OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
        [] (OuterCompiled.ep1Tiling2OuterClaims32 sample)
        aggrVkBytes sampleStmtDigest == false, ""),
    ("outerClaimOkTiling2Checked rejects mismatched statement digest",
      OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
        OuterCompiled.ep1Tiling2HopPins (OuterCompiled.ep1Tiling2OuterClaims32 empty)
        aggrVkBytes sampleStmtDigest == false, ""),
    ("outerClaimOkTiling2Checked rejects flipped inner VK digest",
      OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
        OuterCompiled.ep1Tiling2HopPins (OuterCompiled.ep1Tiling2OuterClaims32 sample)
        (flipByte aggrVkBytes 0) sampleStmtDigest == false, ""),
    ("outerClaimOkTiling2Checked rejects flipped terminal claim byte",
      OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
        OuterCompiled.ep1Tiling2HopPins (flipByte (OuterCompiled.ep1Tiling2OuterClaims32 sample) 88)
        aggrVkBytes sampleStmtDigest == false, ""),
    ("ep1Statement32 changes on every single-byte flip of sample",
      allByteFlipsDistinct ep1Statement32 sample,
      s!"bytes={sample.size}"),
    ("ep1OuterClaims32 changes on every single-byte flip of sample",
      allByteFlipsDistinct ep1OuterClaims32 sample,
      s!"bytes={sample.size}"),
    ("ep1Tiling2OuterClaims32 changes on every single-byte flip of sample",
      allByteFlipsDistinct OuterCompiled.ep1Tiling2OuterClaims32 sample,
      s!"bytes={sample.size}"),
    ("statement digests of empty and sample differ",
      emptyStmtDigest != sampleStmtDigest, "")
  ]
  for (label, ok, detail) in claimChecks do
    unless (← checkBool label ok detail) do
      failures := failures.push label

  -- 2. Frame round-trip and malformed-frame controls across all 4 verifiers
  let dummyVk : ByteArray := ⟨Array.replicate 32 0x42⟩
  let bogusCompact : ByteArray := ⟨Array.replicate 32 0xa5⟩
  let sampleFrame := fastFrame dummyVk sample bogusCompact
  let encodeParity := sampleFrame == OuterCompiled.encodeEp1Frame dummyVk sample bogusCompact
  unless (← checkBool "fastFrame matches OuterCompiled.encodeEp1Frame" encodeParity
      s!"frame={sampleFrame.size}B") do
    failures := failures.push "fastFrame matches OuterCompiled.encodeEp1Frame"

  match OuterCompiled.decodeEp1Frame sampleFrame with
  | some (vk', claim', compact') =>
    let ok := vk' == dummyVk && claim' == sample && compact' == bogusCompact
    unless (← checkBool "fastFrame decodeEp1Frame round-trip" ok
        s!"vk={vk'.size}B claim={claim'.size}B compact={compact'.size}B") do
      failures := failures.push "fastFrame decodeEp1Frame round-trip"
  | none =>
    IO.println "[FAIL] fastFrame decodeEp1Frame round-trip: decodeEp1Frame returned none"
    failures := failures.push "fastFrame decodeEp1Frame round-trip"

  let oversizedVkLen := OuterCompiled.pushU32 empty 0x100000 ++ dummyVk ++ sample ++ bogusCompact
  let maxVkLen := OuterCompiled.pushU32 empty 0xffffffff ++ dummyVk
  let oversizedClaimLen :=
    OuterCompiled.pushU32 (OuterCompiled.pushU32 empty 0) 0xffffffff ++ sample
  let oversizedCompactLen :=
    OuterCompiled.pushU32 (OuterCompiled.pushU32 (OuterCompiled.pushU32 empty 0) 0) 0xffffffff
  let missingCompactLen := OuterCompiled.pushU32 (OuterCompiled.pushU32 empty 0) 0

  let malformedCases : List (String × ByteArray) := [
    ("empty frame", empty),
    ("truncated 2-byte frame", sampleFrame.extract 0 2),
    ("truncated 4-byte frame", sampleFrame.extract 0 4),
    ("truncated valid frame (-1 byte)", sampleFrame.extract 0 (sampleFrame.size - 1)),
    ("trailing-byte frame", appendZero sampleFrame),
    ("oversized vkLen frame (0x100000)", oversizedVkLen),
    ("oversized vkLen frame (0xffffffff)", maxVkLen),
    ("oversized claimLen frame (0xffffffff)", oversizedClaimLen),
    ("oversized compactLen frame (0xffffffff)", oversizedCompactLen),
    ("missing compactLen header (8 zero bytes)", missingCompactLen),
    ("corrupted vkLen prefix", flipByte sampleFrame 0)
  ]
  for (label, frame) in malformedCases do
    for v in allVerifiers do
      unless (← checkVerifier v label frame false) do
        failures := failures.push s!"[{v.name}] {label}"

  -- 3. Wrong-VK, cross-profile, 1-hop-vs-4-hop, and unpinned-fixture controls
  let t2CompactVk ← IO.FS.readBinFile (tiling2Dir / "outer-stark-compact-lb5.vk")
  let t2BalancedVk ← IO.FS.readBinFile (tiling2Dir / "outer-stark-balanced-lb5.vk")
  let t2ZkCompactVk ← IO.FS.readBinFile (tiling2Dir / "outer-stark-zk-compact-lb5.vk")
  let unpinnedVk ← IO.FS.readBinFile (balancedUnpinnedDir / "outer_vk.bin")
  let unpinnedClaims ← IO.FS.readBinFile (balancedUnpinnedDir / "claims.bin")

  let t2CompactPinOk :=
    Cryptix.CertiFRI.P3.Blake3.hash t2CompactVk == OuterCompiled.pinnedTiling2CompactVkDigest &&
      OuterCompiled.blake3KeyDigest32 t2CompactVk == OuterCompiled.pinnedTiling2CompactVkDigest
  let t2BalancedPinOk :=
    Cryptix.CertiFRI.P3.Blake3.hash t2BalancedVk == OuterCompiled.pinnedTiling2BalancedVkDigest &&
      OuterCompiled.blake3KeyDigest32 t2BalancedVk == OuterCompiled.pinnedTiling2BalancedVkDigest
  let unpinnedDigest := Cryptix.CertiFRI.P3.Blake3.hash unpinnedVk
  let unpinnedDistinctOk :=
    unpinnedDigest != OuterCompiled.pinnedCompactVkDigest &&
      unpinnedDigest != OuterCompiled.pinnedBalancedVkDigest &&
      unpinnedDigest != OuterCompiled.pinnedTiling2CompactVkDigest &&
      unpinnedDigest != OuterCompiled.pinnedTiling2BalancedVkDigest

  let vkDigestChecks : List (String × Bool × String) := [
    ("committed outer-stark-compact-lb5.vk matches pinnedTiling2CompactVkDigest",
      t2CompactPinOk, s!"size={t2CompactVk.size}B"),
    ("committed outer-stark-balanced-lb5.vk matches pinnedTiling2BalancedVkDigest",
      t2BalancedPinOk, s!"size={t2BalancedVk.size}B"),
    ("balanced_unpinned/outer_vk.bin digest differs from all 4 pinned VK digests",
      unpinnedDistinctOk, s!"size={unpinnedVk.size}B")
  ]
  for (label, ok, detail) in vkDigestChecks do
    unless (← checkBool label ok detail) do
      failures := failures.push label

  let wrongVkAllCases : List (String × ByteArray) := [
    ("empty VK, empty claim, empty compact", fastFrame empty empty empty),
    ("empty VK, sample claim, bogus compact", fastFrame empty sample bogusCompact),
    ("dummy 32-byte VK, sample claim, bogus compact", sampleFrame),
    ("tiling2 ZK compact VK (transparent-only rejection)", fastFrame t2ZkCompactVk sample bogusCompact),
    ("balanced_unpinned outer_vk.bin with fixture claims", fastFrame unpinnedVk unpinnedClaims bogusCompact),
    ("balanced_unpinned outer_vk.bin with sample claim", fastFrame unpinnedVk sample bogusCompact),
    ("tampered outer-stark-compact-lb5.vk (byte 0 flipped)", fastFrame (flipByte t2CompactVk 0) sample bogusCompact)
  ]
  for (label, frame) in wrongVkAllCases do
    for v in allVerifiers do
      unless (← checkVerifier v label frame false) do
        failures := failures.push s!"[{v.name}] {label}"

  let t2CompactBogusFrame := fastFrame t2CompactVk sample bogusCompact
  let t2BalancedBogusFrame := fastFrame t2BalancedVk sample bogusCompact

  -- Cross-profile and 1-hop vs 4-hop VK mismatch controls
  let crossVkCases : List (VerifierEntry × String × ByteArray) := [
    (vCompact, "4-hop compact-lb5 VK passed to 1-hop compact", t2CompactBogusFrame),
    (vBalanced, "4-hop compact-lb5 VK passed to 1-hop balanced", t2CompactBogusFrame),
    (vT2Balanced, "4-hop compact-lb5 VK passed to 4-hop balanced-lb5", t2CompactBogusFrame),
    (vCompact, "4-hop balanced-lb5 VK passed to 1-hop compact", t2BalancedBogusFrame),
    (vBalanced, "4-hop balanced-lb5 VK passed to 1-hop balanced", t2BalancedBogusFrame),
    (vT2Compact, "4-hop balanced-lb5 VK passed to 4-hop compact-lb5", t2BalancedBogusFrame),
    (vT2Compact, "tampered outer-stark-compact-lb5.vk (last byte flipped)",
      fastFrame (flipByte t2CompactVk (t2CompactVk.size - 1)) sample bogusCompact),
    (vT2Balanced, "tampered outer-stark-balanced-lb5.vk (byte 0 flipped)",
      fastFrame (flipByte t2BalancedVk 0) sample bogusCompact)
  ]
  for (v, label, frame) in crossVkCases do
    unless (← checkVerifier v label frame false) do
      failures := failures.push s!"[{v.name}] {label}"

  -- 4. Pinned-VK-digest-matching 4-hop frames with empty, bogus, and trailing-byte compact proofs
  let preEncodedT2Sample := OuterCompiled.ep1Tiling2OuterClaims32 sample
  let pinnedVkNegativeCases : List (VerifierEntry × String × ByteArray) := [
    (vT2Compact, "pinned compact-lb5 VK + sample claim + empty compact",
      fastFrame t2CompactVk sample empty),
    (vT2Compact, "pinned compact-lb5 VK + sample claim + bogus compact",
      t2CompactBogusFrame),
    (vT2Compact, "pinned compact-lb5 VK + sample claim + trailing-byte bogus compact",
      fastFrame t2CompactVk sample (appendZero bogusCompact)),
    (vT2Compact, "pinned compact-lb5 VK + empty claim + bogus compact",
      fastFrame t2CompactVk empty bogusCompact),
    (vT2Compact, "pinned compact-lb5 VK + pre-encoded outer claims in claim slot + bogus compact",
      fastFrame t2CompactVk preEncodedT2Sample bogusCompact),
    (vT2Compact, "pinned compact-lb5 VK + trailing outer-frame byte",
      appendZero t2CompactBogusFrame),
    (vT2Balanced, "pinned balanced-lb5 VK + sample claim + empty compact",
      fastFrame t2BalancedVk sample empty),
    (vT2Balanced, "pinned balanced-lb5 VK + sample claim + bogus compact",
      t2BalancedBogusFrame),
    (vT2Balanced, "pinned balanced-lb5 VK + sample claim + trailing-byte bogus compact",
      fastFrame t2BalancedVk sample (appendZero bogusCompact)),
    (vT2Balanced, "pinned balanced-lb5 VK + empty claim + bogus compact",
      fastFrame t2BalancedVk empty bogusCompact),
    (vT2Balanced, "pinned balanced-lb5 VK + pre-encoded outer claims in claim slot + bogus compact",
      fastFrame t2BalancedVk preEncodedT2Sample bogusCompact),
    (vT2Balanced, "pinned balanced-lb5 VK + trailing outer-frame byte",
      appendZero t2BalancedBogusFrame)
  ]
  for (v, label, frame) in pinnedVkNegativeCases do
    unless (← checkVerifier v label frame false) do
      failures := failures.push s!"[{v.name}] {label}"

  if failures.isEmpty then
    IO.println "[Tests.Ix.Ep1ClaimTests] ALL CHECKS PASSED"
    return 0
  else
    IO.eprintln s!"[Tests.Ix.Ep1ClaimTests] FAILED ({failures.size}): {failures}"
    return 1

end Tests.Ix.Ep1ClaimTests

def main : IO Unit := do
  let rc ← Tests.Ix.Ep1ClaimTests.run
  if rc != 0 then
    IO.Process.exit rc.toUInt8

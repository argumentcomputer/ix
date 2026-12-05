import Ix.Cert.MultiStark.PinnedVerifier

/-! # Standalone Mathlib-Free Native Lean Protocol `v6` Pinned Verifier (`Scripts.VerifyMultiStark`)

Pure Lean 4 executable verifier for **Release 0.5 pinned Protocol `v6` batch proofs**
(`Goldilocks^3`, 32-byte `BLAKE3-256`, `FriBatching::Tensor`, `stage_1_pinning = 1`), wired
directly to `CertiFri.Stark.Profile.verifyBytesPinned` (`CertiFriP3/VerifyBytes.lean`) plus Ix's
`validate_preamble` policy on `CertiFri.P3.Wire.pinnedBatchMessagesOf`.

Supports both:
- **Inner binary `v6`** (`maxLogArity = 1`, `logFinalPolyLen = 0`: IxVM, recursion, aggregation), and
- **Multi-arity 8-ary EP1** (`maxLogArity = 3`, `logFinalPolyLen = 8`: transparent
  `compact400KBBalanced` and `compact400KBCompact`).

Imports **zero** Mathlib and calls **zero** Rust FFI (pure Lean BLAKE3 + Goldilocks +
`CertiFri` verifier). Note that hiding `v6-zk` proofs are rejected fail-closed (`zk := false`).

Usage:
- `verify-multistark <system.bin> <claims.bin> <proof.bin> [--allow-below-floor] [--allow-inactive-prep]`
- `verify-multistark --self-test` (verifies all 5 committed Rust pinned `v6` fixtures + tamper rejection)
-/

open Ix.Cert.MultiStark.PinnedVerifier
open CertiFri.P3.Wire

private def usage : String :=
  "usage: verify-multistark <system.bin> <claims.bin> <proof.bin> [--allow-below-floor] [--allow-inactive-prep]\n" ++
  "       verify-multistark --self-test"

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

private def verifyOne (sysPath claimsPath proofPath : System.FilePath)
    (allowBelowFloor allowInactivePrep : Bool) : IO UInt32 := do
  let sysBytes ← IO.FS.readBinFile sysPath
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let t0 ← IO.monoMsNow
  let ok := verifyBytesPinnedIx sysBytes claimsBytes proofBytes
    allowBelowFloor allowInactivePrep
  let dt := (← IO.monoMsNow) - t0
  if ok then
    IO.println s!"ACCEPT ({dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    return 0
  else
    IO.eprintln s!"REJECT ({dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    return 1

private def fixtures : List (String × System.FilePath × Bool) := [
  ("grouped_prep_1shard", "Tests/Fixtures/MultiStark", false),
  ("two_shard", "Tests/Fixtures/MultiStark/two_shard", true),
  ("single_no_prep", "Tests/Fixtures/MultiStark/single_no_prep", false),
  ("memseg_two_shard", "Tests/Fixtures/MultiStark/memseg_two_shard", false),
  ("prep_first", "Tests/Fixtures/MultiStark/prep_first", false)
]

private def runSelfTest : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  for (name, dir, hasInactivePrep) in fixtures do
    let sysBytes ← IO.FS.readBinFile (dir / "system.bin")
    let clmBytes ← IO.FS.readBinFile (dir / "claims.bin")
    let prfBytes ← IO.FS.readBinFile (dir / "proof.bin")
    let t0 ← IO.monoMsNow
    let acc := verifyBytesPinnedIx sysBytes clmBytes prfBytes false hasInactivePrep
    let rejPrf := !verifyBytesPinnedIx sysBytes clmBytes (flipByte prfBytes (prfBytes.size - 1))
      false hasInactivePrep
    let rejClm := !verifyBytesPinnedIx sysBytes (flipByte clmBytes (clmBytes.size - 1)) prfBytes
      false hasInactivePrep
    let rejVk := !verifyBytesPinnedIx (flipByte sysBytes 6) clmBytes prfBytes
      false hasInactivePrep
    let strictOk := !hasInactivePrep ||
      !verifyBytesPinnedIx sysBytes clmBytes prfBytes false false
    let capOk := match decodeKey sysBytes, decodeBatchPinned prfBytes with
      | some key, some pb => pb.batch.proofs.all (shardTensorChallengeCapOkPinned key)
      | _, _ => false
    let dt := (← IO.monoMsNow) - t0
    if acc && rejPrf && rejClm && rejVk && strictOk && capOk then
      passed := passed + 1
      IO.println s!"[PASS] {name} ({dt} ms): accept=true, capOk=true, tamper(proof/claims/vk)=reject"
    else
      failed := failed + 1
      IO.eprintln s!"[FAIL] {name}: acc={acc} rejPrf={rejPrf} rejClm={rejClm} rejVk={rejVk} strictOk={strictOk} capOk={capOk}"
  -- Negative control: below-floor fixture rejected by production default
  let lowDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep/below_floor"
  let lowSys ← IO.FS.readBinFile (lowDir / "system.bin")
  let lowClm ← IO.FS.readBinFile (lowDir / "claims.bin")
  let lowPrf ← IO.FS.readBinFile (lowDir / "proof.bin")
  let rejBelowFloor := !verifyBytesPinnedIx lowSys lowClm lowPrf false false
  let accBelowFloorWaiver := verifyBytesPinnedIx lowSys lowClm lowPrf true false
  -- Negative control: non-zero commit PoW witness when commit_pow_bits == 0 rejected
  let npDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep"
  let npSys ← IO.FS.readBinFile (npDir / "system.bin")
  let npClm ← IO.FS.readBinFile (npDir / "claims.bin")
  let badCpowPrf ← IO.FS.readBinFile (npDir / "nonzero_cpow" / "proof.bin")
  let rejNonzeroCpow := !verifyBytesPinnedIx npSys npClm badCpowPrf false false
  if rejBelowFloor && accBelowFloorWaiver && rejNonzeroCpow then
    passed := passed + 1
    IO.println "[PASS] negative_controls: below_floor=reject (waiver=accept), nonzero_cpow=reject"
  else
    failed := failed + 1
    IO.eprintln s!"[FAIL] negative_controls: rejBelowFloor={rejBelowFloor} accWaiver={accBelowFloorWaiver} rejNonzeroCpow={rejNonzeroCpow}"
  IO.println s!"Native Lean Multi-STARK pinned verifier self-test: {passed} passed, {failed} failed"
  return if failed == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => runSelfTest
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | sysPath :: claimsPath :: proofPath :: flags =>
    let mut allowBelowFloor := false
    let mut allowInactivePrep := false
    for f in flags do
      match f with
      | "--allow-below-floor" => allowBelowFloor := true
      | "--allow-inactive-prep" => allowInactivePrep := true
      | other =>
        IO.eprintln s!"unknown option: {other}\n{usage}"
        return 2
    verifyOne sysPath claimsPath proofPath allowBelowFloor allowInactivePrep
  | _ =>
    IO.eprintln usage
    return 2

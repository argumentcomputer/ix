import Ix.Cert.MultiStark.Verifier

/-! # Standalone Mathlib-Free Native Lean Inner Aiur Protocol `v6` Verifier (`Scripts.VerifyMultiStark`)

Pure Lean 4 executable verifier for **inner Aiur Protocol `v6` batch proofs**
(`Fp^3 = Fp[X] / (X^3 - X - 1)`, `FriBatching::Tensor`, BLAKE3 `derive_key` domain separation,
`logFinalPolyLen = 0`, `maxLogArity = 1`). On its default production CLI path it calls
`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped` directly: keys with stage-1 pinning go to
CertiFRI's pinned byte verifier under the key's Aiur profile (`Pinned.verifyBatchBytesPinned`),
keys without it to Ix's own verifier with the unpinned shard rule (one shard below `128`
unique-decoding bits). The explicit test-harness waivers `--allow-below-floor` and
`--allow-inactive-prep` apply to keys without pinning only; they route through
`verifyBatchWithFloor` while still enforcing `shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`)
and the shard rule.

Imports **zero** Mathlib and calls **zero** Rust FFI (pure Lean BLAKE3 + Goldilocks +
`CertiFri` verifier). In `Ix.Cert.MultiStark.VerifierRefinement`, `verifyBatch` /
`verifyBatchBytes` are proved to refine `CertiFri.Stark.verifyBatchTensor` with **C1
(`shapeOk`) and C6 (`verifyClaimsFromTensor`, `widthsOk`, `logMaxHeight ≤ 32`) discharged**
(requiring only the explicit Tier-2 arithmetic challenge cap `kCol + kOpen ≤ 32`), and the
capped wrappers `verifyBatchTensorCapped` / `verifyBatchBytesTensorCapped` refine
`CertiFri.Stark.verifyBatchTensor` with **zero** residual hypotheses
(`verifyBatchBytesTensorCappedUnpinned_refines_verifyBatchTensor`). On pinned keys the soundness
statement is `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_v6_569`.

Note: multi-arity Endpoint 1 shrunk proofs (`maxLogArity = 3`, `logFinalPolyLen = 8`) and
`v6-zk` hiding-PCS proofs require the multi-arity verifier extension and are outside the scope
of this binary Protocol `v6` batch verifier.

Usage:
- `verify-multistark <system.bin> <claims.bin> <proof.bin> [--allow-below-floor] [--allow-inactive-prep]`
- `verify-multistark --self-test` (the committed Rust `v6` fixtures: expected acceptance or
  rejection, and tamper rejection of the accepted ones)
-/

open Ix.Cert.MultiStark

private def usage : String :=
  "usage: verify-multistark <system.bin> <claims.bin> <proof.bin> [--allow-below-floor] [--allow-inactive-prep]\n" ++
  "       verify-multistark --self-test"

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

/-- Production default calls `verifyBatchBytesTensorCapped` directly (enforcing the
128-bit security floor, active-preprocessed parity, and the zero-residual Tier-2 tensor
challenge cap `kCol + kOpen ≤ 32`). Explicit test-harness waivers (`--allow-below-floor`,
`--allow-inactive-prep`) apply to keys without stage-1 pinning only and relax only their named
checks while retaining `shardTensorChallengeCapOk` and the unpinned shard rule. -/
private def verifyBatchBytesTensorCappedWithFloor (vkBytes claimsBytes proofBytes : ByteArray)
    (allowBelowFloor allowInactivePrep : Bool) : Bool :=
  if !allowBelowFloor && !allowInactivePrep then
    verifyBatchBytesTensorCapped vkBytes claimsBytes proofBytes none
  else
    match StarkSystem.fromBytes vkBytes, decodeClaims claimsBytes, BatchProof.fromBytes proofBytes with
    | .ok sys, .ok expectedClaims, .ok batch =>
      if !batch.proofs.all (shardTensorChallengeCapOk sys) then false
      else
        let maxLog := 32 - sys.params.logBlowup
        match verifyBatchWithFloor sys batch maxLog allowBelowFloor allowInactivePrep with
        | some foundClaims =>
          foundClaims == expectedClaims && unpinnedShardsOk sys.params batch.preamble.headers.size
        | none => false
    | _, _, _ => false

private def verifyOne (sysPath claimsPath proofPath : System.FilePath)
    (allowBelowFloor allowInactivePrep : Bool) : IO UInt32 := do
  let sysBytes ← IO.FS.readBinFile sysPath
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let t0 ← IO.monoMsNow
  let ok := verifyBatchBytesTensorCappedWithFloor sysBytes claimsBytes proofBytes
    allowBelowFloor allowInactivePrep
  let dt := (← IO.monoMsNow) - t0
  if ok then
    IO.println s!"ACCEPT ({dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    return 0
  else
    IO.eprintln s!"REJECT ({dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    return 1

/-- The committed fixtures and whether the production verifier accepts them. `two_shard` and
`unpinned_two_shard` leave a fixed table inactive in their second shard; `unpinned_two_shard`
also has two shards under a key without pinning below `128` unique-decoding bits. -/
private def fixtures : List (String × System.FilePath × Bool) := [
  ("grouped_prep_1shard", "Tests/Fixtures/MultiStark", true),
  ("two_shard", "Tests/Fixtures/MultiStark/two_shard", false),
  ("single_no_prep", "Tests/Fixtures/MultiStark/single_no_prep", true),
  ("memseg_two_shard", "Tests/Fixtures/MultiStark/memseg_two_shard", true),
  ("prep_first", "Tests/Fixtures/MultiStark/prep_first", true),
  ("unpinned_two_shard", "Tests/Fixtures/MultiStark/unpinned_two_shard", false)
]

private def runSelfTest : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  for (name, dir, expected) in fixtures do
    let sysBytes ← IO.FS.readBinFile (dir / "system.bin")
    let clmBytes ← IO.FS.readBinFile (dir / "claims.bin")
    let prfBytes ← IO.FS.readBinFile (dir / "proof.bin")
    let t0 ← IO.monoMsNow
    let verify := fun vk c p => verifyBatchBytesTensorCapped vk c p none
    let acc := verify sysBytes clmBytes prfBytes
    let rejPrf := !verify sysBytes clmBytes (flipByte prfBytes (prfBytes.size - 1))
    let rejClm := !verify sysBytes (flipByte clmBytes (clmBytes.size - 1)) prfBytes
    let rejVk := !verify (flipByte sysBytes 6) clmBytes prfBytes
    let dt := (← IO.monoMsNow) - t0
    if acc == expected && rejPrf && rejClm && rejVk then
      passed := passed + 1
      IO.println s!"[PASS] {name} ({dt} ms): accept={acc}, tamper(proof/claims/vk)=reject"
    else
      failed := failed + 1
      IO.eprintln s!"[FAIL] {name}: acc={acc} (expected {expected}) rejPrf={rejPrf} rejClm={rejClm} rejVk={rejVk}"
  IO.println s!"Native Lean Multi-STARK verifier self-test: {passed} passed, {failed} failed"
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

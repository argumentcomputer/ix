import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.PinnedProductionVerifier

/-! # Standalone Mathlib-Free Native Lean Protocol `v6` Verifier (`Scripts.VerifyMultiStark`)

Pure Lean 4 executable verifier for **inner Aiur Protocol `v6` batch proofs**
(`Fp^3 = Fp[X] / (X^3 - X - 1)`, `FriBatching::Tensor`, BLAKE3 `derive_key` domain separation,
`logFinalPolyLen = 0`, `maxLogArity = 1`). On its default production CLI path it calls
`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped` directly: keys with stage-1 pinning go to
CertiFRI's pinned byte verifier under the key's Aiur profile (`Pinned.verifyBatchBytesPinned`),
keys without it to Ix's own verifier with the unpinned shard rule (one shard below `128`
unique-decoding bits). No check-skipping waiver flags are supported: both the security floor and
active-preprocessed rule are enforced unconditionally.

With `--profile-verifier` it runs the second pure-Lean path instead,
`Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction` (module
`Ix.Cert.MultiStark.PinnedProductionVerifier`): CertiFRI's `Profile.verifyBytesPinned` under
`runtimeProfile` plus Ix's `validate_preamble` policy, for pinned keys only (`stage_1_pinning = 1`),
binary or multi-arity 8-ary Endpoint 1 (`maxLogArity = 3`, `logFinalPolyLen = 8`), strictly
enforcing the parameter floor and the active-preprocessed rule with no waivers.

This standalone executable verifies raw Multi-STARK proofs against a **caller-supplied** verifying
key: it does not check `tools/formal-aiur.keys` key pins and establishes no Ix claim or kernel
semantics.

Imports **zero** Mathlib and calls **zero** Rust FFI (pure Lean BLAKE3 + Goldilocks +
`CertiFri` verifier). In `Ix.Cert.MultiStark.VerifierRefinement`, `verifyBatch` /
`verifyBatchBytes` are proved to refine `CertiFri.Stark.verifyBatchTensor` with **C1
(`shapeOk`) and C6 (`verifyClaimsFromTensor`, `widthsOk`, `logMaxHeight ≤ 32`) discharged**
(requiring only the explicit Tier-2 arithmetic challenge cap `kCol + kOpen ≤ 32`), and the
capped wrappers `verifyBatchTensorCapped` / `verifyBatchBytesTensorCapped` refine
`CertiFri.Stark.verifyBatchTensor` with **zero** residual hypotheses
(`verifyBatchBytesTensorCappedUnpinned_refines_verifyBatchTensor`). On pinned keys the soundness
statement is `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_v6_569`. Hiding `v6-zk`
proofs are rejected fail-closed by both paths.

Usage:
- `verify-multistark <system.bin> <claims.bin> <proof.bin> [--profile-verifier]`
- `verify-multistark --self-test` (the committed Rust `v6` fixtures under both verifiers:
  expected acceptance or rejection, tamper rejection of the accepted ones, below-floor and
  non-zero proof-of-work rejection controls, and rejection of removed waiver flags)
-/

open Ix.Cert.MultiStark

private def usage : String :=
  "usage: verify-multistark <system.bin> <claims.bin> <proof.bin> [--profile-verifier]\n" ++
  "       verify-multistark --self-test"

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

/-- The second pure-Lean path: CertiFRI's `Profile.verifyBytesPinned` under `runtimeProfile`
with Ix's preamble policy (`PinnedVerifier.verifyBytesPinnedProduction`), strictly enforcing the
security floor and active-preprocessed rule with no waivers. -/
private def verifyProfile (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  PinnedVerifier.verifyBytesPinnedProduction vkBytes claimsBytes proofBytes

private def parseFlags (flags : List String) : Except String Bool := do
  let mut profile := false
  for f in flags do
    match f with
    | "--profile-verifier" => profile := true
    | other => throw other
  return profile

private def verifyOne (sysPath claimsPath proofPath : System.FilePath)
    (profile : Bool) : IO UInt32 := do
  let sysBytes ← IO.FS.readBinFile sysPath
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let t0 ← IO.monoMsNow
  let ok := if profile then
      verifyProfile sysBytes claimsBytes proofBytes
    else
      verifyBatchBytesTensorCapped sysBytes claimsBytes proofBytes none
  let dt := (← IO.monoMsNow) - t0
  let verifierLabel := if profile then "profile" else "batch"
  if ok then
    IO.println s!"RAW MULTISTARK OK (unpinned, caller-supplied VK; verifier={verifierLabel}, {dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    IO.println "note: raw unpinned Multi-STARK verification against a caller-supplied VK only — no key pin (tools/formal-aiur.keys not checked) and no Ix claim or kernel semantics"
    return 0
  else
    IO.eprintln s!"REJECT (raw Multi-STARK, verifier={verifierLabel}, {dt} ms): vk={sysBytes.size}B claims={claimsBytes.size}B proof={proofBytes.size}B"
    return 1

/-- The committed fixtures and whether the production verifiers accept them. `two_shard` and
`unpinned_two_shard` leave a fixed table inactive in their second shard; `unpinned_two_shard`
also has two shards under a key without pinning below `128` unique-decoding bits (the profile
verifier refuses every key without pinning). -/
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
  let verifiers : List (String × (ByteArray → ByteArray → ByteArray → Bool)) := [
    ("batch", fun vk c p => verifyBatchBytesTensorCapped vk c p none),
    ("profile", verifyProfile)
  ]
  for (vname, verify) in verifiers do
    for (name, dir, expected) in fixtures do
      let sysBytes ← IO.FS.readBinFile (dir / "system.bin")
      let clmBytes ← IO.FS.readBinFile (dir / "claims.bin")
      let prfBytes ← IO.FS.readBinFile (dir / "proof.bin")
      let t0 ← IO.monoMsNow
      let acc := verify sysBytes clmBytes prfBytes
      let rejPrf := !verify sysBytes clmBytes (flipByte prfBytes (prfBytes.size - 1))
      let rejClm := !verify sysBytes (flipByte clmBytes (clmBytes.size - 1)) prfBytes
      let rejVk := !verify (flipByte sysBytes 6) clmBytes prfBytes
      let dt := (← IO.monoMsNow) - t0
      if acc == expected && rejPrf && rejClm && rejVk then
        passed := passed + 1
        IO.println s!"[PASS] {vname}/{name} ({dt} ms): accept={acc}, tamper(proof/claims/vk)=reject"
      else
        failed := failed + 1
        IO.eprintln s!"[FAIL] {vname}/{name}: acc={acc} (expected {expected}) rejPrf={rejPrf} rejClm={rejClm} rejVk={rejVk}"
  -- Negative controls: the below-floor fixture and a non-zero commit proof-of-work witness at
  -- `commit_pow_bits = 0` are rejected by both verifiers unconditionally, and the removed waiver
  -- flags are rejected as unknown options.
  let lowDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep/below_floor"
  let lowSys ← IO.FS.readBinFile (lowDir / "system.bin")
  let lowClm ← IO.FS.readBinFile (lowDir / "claims.bin")
  let lowPrf ← IO.FS.readBinFile (lowDir / "proof.bin")
  let rejBelowFloor := !verifyBatchBytesTensorCapped lowSys lowClm lowPrf none
  let rejBelowFloorProfile := !verifyProfile lowSys lowClm lowPrf
  let npDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep"
  let npSys ← IO.FS.readBinFile (npDir / "system.bin")
  let npClm ← IO.FS.readBinFile (npDir / "claims.bin")
  let badCpowPrf ← IO.FS.readBinFile (npDir / "nonzero_cpow" / "proof.bin")
  let rejNonzeroCpow := !verifyBatchBytesTensorCapped npSys npClm badCpowPrf none
  let rejNonzeroCpowProfile := !verifyProfile npSys npClm badCpowPrf
  let rejFlagBelowFloor := match parseFlags ["--allow-below-floor"] with
    | .error "--allow-below-floor" => true | _ => false
  let rejFlagInactivePrep := match parseFlags ["--allow-inactive-prep"] with
    | .error "--allow-inactive-prep" => true | _ => false
  let okFlagProfile := match parseFlags ["--profile-verifier"] with
    | .ok true => true | _ => false
  let okFlagEmpty := match parseFlags [] with
    | .ok false => true | _ => false
  if rejBelowFloor && rejBelowFloorProfile && rejNonzeroCpow && rejNonzeroCpowProfile &&
      rejFlagBelowFloor && rejFlagInactivePrep && okFlagProfile && okFlagEmpty then
    passed := passed + 1
    IO.println "[PASS] negative_controls: below_floor=reject, nonzero_cpow=reject, waiver_flags=reject"
  else
    failed := failed + 1
    IO.eprintln s!"[FAIL] negative_controls: rejBelowFloor={rejBelowFloor} rejBelowFloorProfile={rejBelowFloorProfile} rejNonzeroCpow={rejNonzeroCpow} rejNonzeroCpowProfile={rejNonzeroCpowProfile} rejFlagBelowFloor={rejFlagBelowFloor} rejFlagInactivePrep={rejFlagInactivePrep} okFlagProfile={okFlagProfile} okFlagEmpty={okFlagEmpty}"
  IO.println s!"Native Lean Multi-STARK verifier self-test: {passed} passed, {failed} failed"
  return if failed == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => runSelfTest
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | sysPath :: claimsPath :: proofPath :: flags =>
    match parseFlags flags with
    | .ok profile => verifyOne sysPath claimsPath proofPath profile
    | .error other =>
      IO.eprintln s!"unknown option: {other}\n{usage}"
      return 2
  | _ =>
    IO.eprintln usage
    return 2

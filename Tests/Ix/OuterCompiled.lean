import Ix.Cert.MultiStark.OuterCompiled

/-! # Endpoint 1 Compiled Balanced Outer Verifier Tests (`Tests.Ix.OuterCompiled`)

Exercises `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled` (Path 1A
monomorphized IxCC-friendly verifier twin) and its reference specification
`verifyEp1BalancedSpec` (`Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"`)
on a real Rust-proved transparent unpinned `"balanced"` 3-circuit EP1 outer proof
fixture (`Tests/Fixtures/Ep1/balanced_unpinned/`) plus negative tamper, framing,
and cross-profile controls.
-/

namespace Tests.Ix.OuterCompiled

open Ix.Cert.MultiStark.OuterCompiled

/-- Compile-time sanity check that the semantic equivalence theorem has the expected type. -/
example : ∀ bs : ByteArray, verifyEp1BalancedCompiled bs = verifyEp1BalancedSpec bs :=
  verifyEp1BalancedCompiled_eq

private def balancedDir : System.FilePath := "Tests/Fixtures/Ep1/balanced_unpinned"
private def fastDir : System.FilePath := "Tests/Fixtures/Ep1/fast_aiur_v3"

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ 0x01) h
  else
    bs

private def appendZero (bs : ByteArray) : ByteArray :=
  bs.push 0x00

private def checkCase (label : String) (frame : ByteArray) (expected : Bool) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let gotCompiled ← IO.lazyPure fun _ => verifyEp1BalancedCompiled frame
  let t1 ← IO.monoNanosNow
  let gotSpec ← IO.lazyPure fun _ => verifyEp1BalancedSpec frame
  let t2 ← IO.monoNanosNow
  let msCompiled := (t1 - t0).toFloat / 1e6
  let msSpec := (t2 - t1).toFloat / 1e6
  let ok := gotCompiled == expected && gotSpec == expected && gotCompiled == gotSpec
  IO.println s!"[{if ok then "PASS" else "FAIL"}] {label}: expected={expected} compiled={gotCompiled} ({msCompiled} ms) spec={gotSpec} ({msSpec} ms)"
  return ok

def run : IO UInt32 := do
  let vk ← IO.FS.readBinFile (balancedDir / "outer_vk.bin")
  let claims ← IO.FS.readBinFile (balancedDir / "claims.bin")
  let compact ← IO.FS.readBinFile (balancedDir / "compact.bin")
  let validFrame := encodeEp1Frame vk claims compact

  let mut failures : Array String := #[]

  -- 0. Frame encode/decode round-trip check
  match decodeEp1Frame validFrame with
  | some (vk', claims', compact') =>
    if vk' == vk && claims' == claims && compact' == compact then
      IO.println s!"[PASS] frame round-trip: vk={vk.size}B claims={claims.size}B compact={compact.size}B frame={validFrame.size}B"
    else
      IO.println "[FAIL] frame round-trip: decoded bytes mismatch"
      failures := failures.push "frame round-trip mismatch"
  | none =>
    IO.println "[FAIL] frame round-trip: decodeEp1Frame returned none"
    failures := failures.push "frame round-trip none"

  let cases : List (String × ByteArray × Bool) := [
    ("balanced_unpinned valid proof", validFrame, true),
    ("tampered VK (header byte 0)", encodeEp1Frame (flipByte vk 0) claims compact, false),
    ("tampered VK (vk_digest byte 10)", encodeEp1Frame (flipByte vk 10) claims compact, false),
    ("tampered VK (stage_1_pinning=1 at byte 52)", encodeEp1Frame (flipByte vk 52) claims compact, false),
    ("tampered claims (claim payload byte)", encodeEp1Frame vk (flipByte claims (claims.size - 8)) compact, false),
    ("tampered compact proof (first byte)", encodeEp1Frame vk claims (flipByte compact 0), false),
    ("tampered compact proof (middle byte)", encodeEp1Frame vk claims (flipByte compact (compact.size / 2)), false),
    ("tampered compact proof (last byte)", encodeEp1Frame vk claims (flipByte compact (compact.size - 1)), false),
    ("trailing byte in compact proof", encodeEp1Frame vk claims (appendZero compact), false),
    ("trailing byte in outer frame", appendZero validFrame, false),
    ("empty frame", ByteArray.empty, false),
    ("truncated 4-byte frame", validFrame.extract 0 4, false),
    ("truncated valid frame (-1 byte)", validFrame.extract 0 (validFrame.size - 1), false),
    ("corrupted frame vkLen prefix", flipByte validFrame 0, false)
  ]

  for (label, frame, expected) in cases do
    unless (← checkCase label frame expected) do
      failures := failures.push label

  -- Cross-profile negative controls using committed fast_aiur_v3 fixture
  let fastVkUnpinned ← IO.FS.readBinFile (fastDir / "outer_vk_unpinned.bin")
  let fastVkPinned ← IO.FS.readBinFile (fastDir / "outer_vk.bin")
  let fastClaims ← IO.FS.readBinFile (fastDir / "claims.bin")
  let fastCompact ← IO.FS.readBinFile (fastDir / "unpinned_compact.bin")
  let crossCases : List (String × ByteArray × Bool) := [
    ("wrong-profile fast_aiur_v3 (unpinned VK)", encodeEp1Frame fastVkUnpinned fastClaims fastCompact, false),
    ("wrong-profile fast_aiur_v3 (pinned VK)", encodeEp1Frame fastVkPinned fastClaims fastCompact, false)
  ]
  for (label, frame, expected) in crossCases do
    unless (← checkCase label frame expected) do
      failures := failures.push label

  if failures.isEmpty then
    IO.println "[Tests.Ix.OuterCompiled] ALL CHECKS PASSED"
    return 0
  else
    IO.eprintln s!"[Tests.Ix.OuterCompiled] FAILED ({failures.size}): {failures}"
    return 1

end Tests.Ix.OuterCompiled

def main : IO Unit := do
  let rc ← Tests.Ix.OuterCompiled.run
  if rc != 0 then
    IO.Process.exit rc.toUInt8

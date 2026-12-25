import Ix.Cli.FormalKeys
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.Security.LookupWidths

/-! Reproduce the IX-20 key-only checks. Both pinned keys have fixed traces,
pass the field and weight gates, and fail the single-arity channel test.
The template-key families have a separated top width of 140 words.
Neither proof degrees nor statement multiplicities can be inferred from keys.

Usage:
  - Direct check on explicit `.ixa` and `.vk` paths:
    `check-pinned-profile IXVM.ixa IXVM.vk AGGR.ixa AGGR.vk`
  - Full driver (exports keys via `.lake/build/bin/formal-keys`, checks both
    pinned profiles, and verifies that all four single-slot substitutions of
    package/key digests are rejected):
    `check-pinned-profile [--self-test] [IXVM.ixa AGGREGATION.ixa]`
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3.GoldilocksExt3
  Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
  Ix.Cli.FormalKeys Ix.Cert.Security

private def readPinned (name pkgPath vkPath : String) : IO ByteArray := do
  let p ← pinned name
  let identity := keyDigest (← IO.FS.readBinFile pkgPath)
  unless p.identity == identity do
    throw (IO.userError s!"{name} package digest mismatch: {identity}")
  let vk ← IO.FS.readBinFile vkPath
  let digest := keyDigest vk
  unless p.key == digest do
    throw (IO.userError s!"{name} key digest mismatch: {digest}")
  IO.println s!"{name} package {identity}, key {digest}"
  return vk

private def checkProfile (name : String) (vk : ByteArray) (cut expectedWide : Nat) : IO Unit := do
  let some k := decodeKey vk | throw (IO.userError s!"{name} decoding failed")
  let some sys := k.toPinnedSystem | throw (IO.userError s!"{name} has no pinned system")
  let some fam := (templateKey k).toPinnedSystem
    | throw (IO.userError s!"{name} has no template-key system")
  let wide := fam.circuits.foldl (fun n c =>
    n + (c.graph.lookups.filter fun l => l.args.size == 140).size) 0
  IO.println s!"{name} template family has {wide} lookup sites of width 140, cutoff {cut}"
  let B := ixVmC2p23Bounds k
  let profile := (aiurProfile k).bounds
  -- Each pair from the Johnson list contributes once to the pinning term.
  let pinOk (bits listSize rows : Nat) :=
    decide (4 * 2 ^ bits * (listSize.choose 2 * rows) ≤ 3 * Goldilocks.order ^ 3)
  let tests := [
    ("keyOk", keyOk k, true),
    ("keyedBaseOk", keyedBaseOk k, true),
    ("keyedPlainOk", keyedPlainOk k, true),
    ("keyedWeightOk", keyedWeightOk k, true),
    ("statementChecks", (aiurProfile k).statementChecks, false),
    ("hpin(aiurProfile,128,L=5)", pinOk 128 5 profile.rows, true),
    ("hpin(aiurProfile,133,L=7)", pinOk 133 7 profile.rows, false),
    ("hpin(ixVmC2p23Bounds,133,L=7)", pinOk 133 7 B.rows, true),
    ("noFixedOk", noFixedOk k, false),
    ("keyIxVmC2p23ShapeOkB", keyIxVmC2p23ShapeOkB k, true),
    (s!"lookupWidthsOk({cut},140)", lookupWidthsOk fam cut 140, true),
    (s!"lookupWidthsOk({cut - 1},140)", lookupWidthsOk fam (cut - 1) 140, false),
    (s!"{expectedWide} width-140 lookup sites", wide == expectedWide, true),
    ("systemArityOk", systemArityOk (keyChans sys) sys, false),
    ("keyedBalanceOk", keyedBalanceOk k, false),
    ("balanceKeyOk(aiurProfile)", balanceKeyOk Goldilocks.order profile sys, false),
    ("balanceKeyOk(ixVmC2p23Bounds)", balanceKeyOk Goldilocks.order B sys, false)]
  for (label, got, want) in tests do
    IO.println s!"{name} {label} = {got}"
    unless got == want do
      throw (IO.userError s!"{name} expected {label} = {want}, review the key profile")
  IO.println s!"{name} circuits {sys.circuits.size}, width {maxWidthBound sys 3}, constraints {constraintBound sys 3}"
  IO.println s!"{name} zeta {zetaBound sys}, coset {cosetBound sys}, length {lenBound sys B.toBounds}"

private def verifyDirect (vm vmKey aggr aggrKey : String) : IO Unit := do
  let x ← readPinned compiledIxvmProgram vm vmKey
  let y ← readPinned compiledAggrProgram aggr aggrKey
  checkProfile compiledIxvmProgram x 70 8
  checkProfile compiledAggrProgram y 79 8
  IO.println "Pinned profile reproduced. Both keys fail the integer channel check."

private def rejectSwapped (self : System.FilePath) (expected : String)
    (vm vmKey aggr aggrKey : String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := self.toString
    args := #[vm, vmKey, aggr, aggrKey]
  }
  let combined := out.stdout ++ out.stderr
  if out.exitCode == 0 then
    throw (IO.userError s!"accepted a substitution, expected {expected}")
  let needle := s!"{expected} digest mismatch:"
  unless (combined.splitOn needle).length > 1 do
    throw (IO.userError s!"unexpected rejection output (expected {repr needle}):\n{combined}")

private def runFullDriver (vmPath? aggrPath? : Option String) : IO Unit := do
  let vm ← match vmPath? with
    | some p => pure (← IO.FS.realPath p).toString
    | none =>
      let p ← pinned compiledIxvmProgram
      pure s!".lake/aiur/ixvm-c-{p.identity}.ixa"
  let aggr ← match aggrPath? with
    | some p => pure (← IO.FS.realPath p).toString
    | none =>
      let p ← pinned compiledAggrProgram
      pure s!".lake/aiur/stark-export-fixed-ixvm-{p.identity}.ixa"
  let work ← IO.FS.createTempDir
  try
    let exportChild ← IO.Process.spawn {
      cmd := ".lake/build/bin/formal-keys"
      args := #["--export", work.toString, "--ixvm-c", vm, "--aggr-c", aggr]
      stdout := .inherit
      stderr := .inherit
    }
    let exportRc ← exportChild.wait
    unless exportRc == 0 do
      throw (IO.userError s!"formal-keys --export failed with exit code {exportRc}")
    let x := (work / "ixvm-c.rust.key.bin").toString
    let y := (work / "aggregation-c.rust.key.bin").toString
    verifyDirect vm x aggr y
    -- Use the other valid input in exactly one slot. A decode or file error must
    -- not count as a successful test of a digest check.
    let self ← IO.appPath
    rejectSwapped self "ixvm-c package" aggr x aggr y
    rejectSwapped self "ixvm-c key" vm y aggr y
    rejectSwapped self "aggregation-c package" vm x vm y
    rejectSwapped self "aggregation-c key" vm x aggr x
    IO.println "All four package and key substitutions rejected."
  finally
    try IO.FS.removeDirAll work catch _ => pure ()

def main (args : List String) : IO UInt32 := do
  unless (← IO.FS.readFile "tools/formal-aiur.keys") == Ix.FormalAiurKeys.text do
    throw (IO.userError "rebuild ix and formal-keys after changing tools/formal-aiur.keys")
  match args with
  | [vm, vmKey, aggr, aggrKey] =>
    verifyDirect vm vmKey aggr aggrKey
    return 0
  | [] | ["--self-test"] =>
    runFullDriver none none
    return 0
  | [vm, aggr] | ["--self-test", vm, aggr] =>
    runFullDriver (some vm) (some aggr)
    return 0
  | _ =>
    IO.eprintln "usage: check-pinned-profile [--self-test] [IXVM.ixa AGGREGATION.ixa]"
    IO.eprintln "       check-pinned-profile IXVM.ixa IXVM.vk AGGR.ixa AGGR.vk"
    return 2

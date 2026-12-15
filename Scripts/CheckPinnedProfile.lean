import Ix.Cli.FormalKeys
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.Security.LookupWidths

/-! Reproduce the IX-20 key-only checks. Both pinned keys have fixed traces,
pass the field and weight gates, and fail the single-arity channel test.
The template-key families have a separated top width of 140 words.
Neither proof degrees nor statement multiplicities can be inferred from keys. -/

open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark CertiFri.Stark.Model
  CertiFri.Qrom CertiFri.Exec.Stark CertiFri.P3.GoldilocksExt3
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

def main (args : List String) : IO Unit := do
  let [vm, vmKey, aggr, aggrKey] := args
    | throw (IO.userError "expected IXVM.ixa IXVM.vk AGGR.ixa AGGR.vk")
  unless (← IO.FS.readFile "tools/formal-aiur.keys") == Ix.FormalAiurKeys.text do
    throw (IO.userError "rebuild ix and formal-keys after changing tools/formal-aiur.keys")
  let x ← readPinned compiledIxvmProgram vm vmKey
  let y ← readPinned compiledAggrProgram aggr aggrKey
  checkProfile compiledIxvmProgram x 70 9
  checkProfile compiledAggrProgram y 79 8
  IO.println "Pinned profile reproduced. Both keys fail the integer channel check."

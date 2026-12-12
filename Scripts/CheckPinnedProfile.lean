import Ix.Cli.FormalKeys
import Ix.Cert.MultiStark.BatchLogDeg23

/-! Reproduce the IX-20 key-only checks. Both pinned keys have fixed traces,
pass the field and weight gates, and fail the single-arity channel test.
Neither proof degrees nor statement multiplicities can be inferred from keys. -/

open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark CertiFri.Stark.Model
  CertiFri.Qrom CertiFri.Exec.Stark CertiFri.P3.GoldilocksExt3
  Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
  Ix.Cli.FormalKeys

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

private def checkProfile (name : String) (vk : ByteArray) : IO Unit := do
  let some k := decodeKey vk | throw (IO.userError s!"{name} decoding failed")
  let some sys := k.toPinnedSystem | throw (IO.userError s!"{name} has no pinned system")
  let B := ixVmC2p23Bounds k
  let profile := (aiurProfile k).bounds
  let tests := [
    ("keyOk", keyOk k, true),
    ("keyedBaseOk", keyedBaseOk k, true),
    ("keyedPlainOk", keyedPlainOk k, true),
    ("keyedWeightOk", keyedWeightOk k, true),
    ("noFixedOk", noFixedOk k, false),
    ("keyIxVmC2p23ShapeOkB", keyIxVmC2p23ShapeOkB k, true),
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
  checkProfile compiledIxvmProgram x
  checkProfile compiledAggrProgram y
  IO.println "Pinned profile reproduced. Both keys fail the integer channel check."

import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.IxonSchedule

/-! Recreate the linked FIR used by the IxVM stream preset. Emit body literals
for kernel reduction against the simulation templates in CheckIxvmFir.lean.in.
Run the executable implementation checks, including every FIR caller of the
UTF-8 encoder. Runtime results are diagnostics. Kernel reduction here covers
the emitted FIR examples, leaving the import and linker certificate separate. -/

open IxCC IxCC.AiurBackend

private def pinned (pin : Lean.Json) (path field : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let digest ← IO.ofExcept ((pin.getObjVal? field).bind Lean.Json.getStr?)
  unless (Ixon.Address.blake3Pure bytes).toHex == digest do
    throw <| IO.userError s!"{path} does not match {field}"
  return bytes

def main (args : List String) : IO Unit := do
  let [path, eqPath, pinPath, template, output] := args
    | throw <| IO.userError "expected closure, equations, pin, template and output paths"
  let pin ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile pinPath))
  let bytes ← pinned pin path "closure_blake3"
  let equations ← pinned pin eqPath "equations_blake3"
  let some text := String.fromUTF8? equations | throw <| IO.userError "bad equations UTF-8"
  let json ← IO.ofExcept (Src.Hints.checkJsonText text >>= fun () => Lean.Json.parse text)
  let some (sched, _) ← IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    | throw <| IO.userError "missing embedded schedule"
  let ci := Driver.certifiedFrontInputs (some sched)
  let front ← IO.ofExcept (Driver.frontCertified bytes json ["IxCCAiur.IxVM.verify"]
    ci.noInlineAddrs ci.limits ci.frontOpts)
  unless front.userFir.exports == front.levels.fir.exports do
    throw <| IO.userError "driver and proof use different export lists"
  let linked ← IO.ofExcept (Driver.linkTypedWithEnv (some front.input.env) front.levels.src
    front.userFir 0 ci.sched (inlineFuse := true) (constFold := true) (certifiedLink := true)
    (compression := {linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim"})
    (fuelEraseMin := 2 ^ 62 - 1) (paramsEntry := true) (streamElim := true))
  unless linked.boundFunIds.length == 31 do
    throw <| IO.userError s!"unexpected number of bindings {linked.boundFunIds.length}"
  let some pre := linked.loweredPreFuse? | throw <| IO.userError "missing pre-fusion program"
  let fir := StructuredEntry.functionsOnly linked.firWork
  let some orig := linked.loweredRaw? | throw <| IO.userError "missing raw program"
  let some params := linked.paramsDesc? | throw <| IO.userError "missing witness descriptors"
  let cert := linked.lowered.cert
  let plan := linked.bigNatPlan
  let fns := pre.program.functions
  let source := linked.prepared.environment.source
  let w := StreamElimStageB.computeStageABWitnesses source orig fns params.byteListDesc
    (linked.boundFunIds.map Lower.funName)
  let some spec := w.2.2.2.2.1 | throw <| IO.userError "missing Stage A substitution"
  let checkHash := StreamHashWords.check fir cert plan params.byteListDesc spec 13
  let candidate := StreamHashWords.pinned
  unless StreamBindings.checkLinked linked do
    let checks : List (String × Bool) := [
      ("bound ids", linked.boundFunIds == StreamBindings.pinnedIds),
      ("bound definitions", linked.boundFunIds.all fun g =>
         orig.program.functions.any (fun f => f.name == Lower.funName g)),
      ("bytes library", BytesPrimLink.usesBytesPrimLibrary linked.lowered.program.functions),
      ("Unicode caller guard", ScalarGuard.checkProgram fir 911 (.src 9352)),
      ("string implementations", StreamBindings.StringCheck.checkSource source [linked.entry] fir cert plan fns),
      ("Stage A BLAKE3", linked.boundFunIds.contains 13 && checkHash candidate),
      ("Stage B codecs", StreamBindings.CodecCheck.checkAll fir cert plan params.byteListDesc w.2.2.2.2.2),
      ("integer implementations", StreamBindings.IntCheck.check fir cert plan fns),
      ("bitvec_to_nat", StreamBindings.BitVecCheck.check774 fir cert plan fns),
      ("bitvec_ult", StreamBindings.BitVecCheck.check775 fir cert plan fns),
      ("digest_words_eq", StreamBindings.ByteCheck.check fir cert plan fns 12),
      ("byte_crumbs4", StreamBindings.ByteCheck.check fir cert plan fns 217),
      ("hash_leaf33", StreamBindings.HashCallerCheck.check fir cert plan fns 131),
      ("hash_node65", StreamBindings.HashCallerCheck.check fir cert plan fns 132)]
    for (name, ok) in checks do
      unless ok do IO.eprintln s!"Failed {name}"
    throw <| IO.userError "linked implementation check failed"
  if StreamBindings.checkLinked { linked with boundFunIds := linked.boundFunIds.tail } then
    throw <| IO.userError "binding check accepted a missing function"
  if checkHash { candidate with round := 13 } ||
      checkHash { candidate with idxCons := candidate.idxNil } then
    throw <| IO.userError "BLAKE3 check accepted a mismatched callee or constructor"
  IO.println s!"Checked all 31 implementations and the scalar guard on {fir.funList.length} FIR functions"
  let mut generated := ""
  let mut checked : List Nat := []
  for line in (← IO.FS.readFile template).splitOn "\n" do
    if line.startsWith "-- check " then
      let ["--", "check", sid, name, arity] := line.splitOn " "
        | throw <| IO.userError s!"bad directive {line}"
      let some id := sid.toNat? | throw <| IO.userError line
      let some fd := linked.firWork.fun? id | throw <| IO.userError s!"missing {line}"
      let expected := if arity.contains ',' then (arity.splitOn ",").mapM String.toNat?
        else arity.toNat?.map List.range
      unless some (fd.params.map Prod.fst) == expected do
        throw <| IO.userError s!"parameter mismatch in {line} {repr (fd.params.map Prod.fst)}"
      let fs := linked.resolvedSched.forFun id (Driver.funAddress? front.levels.src fd)
      if name == "helper" then
        unless !linked.boundFunIds.contains id do throw <| IO.userError line
      else
        unless linked.boundFunIds.contains id && fs.intrinsic == some name do
          throw <| IO.userError s!"intrinsic mismatch in {line}"
        checked := id :: checked
      let code := (reprStr fd.body).replace "\n" "\n  "
      generated := generated ++ s!"def f{id} : IxCC.Fir.Code :=\n  {code}\n"
    else
      generated := generated ++ line ++ "\n"
  unless checked.length == 31 && linked.boundFunIds.all checked.contains do
    throw <| IO.userError "expected one check per linked binding"
  IO.FS.writeFile output generated
  IO.println s!"Emitted {checked.length} of 31 binding bodies for Lean to check"

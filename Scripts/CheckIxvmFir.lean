import IxCCAiur.Driver
import IxCCAiur.IxonSchedule

/-! Recreate the linked FIR used by the IxVM stream preset. Emit body literals
for kernel reduction against the simulation templates in CheckIxvmFir.lean.in.
This diagnostic tests code identities only. It does not prove the import,
linker, layouts, wrappers or the full artifact certificate. -/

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
  let some encoder := pre.program.functions.find? (·.name == Lower.funName 910)
    | throw <| IO.userError "missing UTF-8 wrapper"
  let cp := BigNatLower.varBigRep (StructuredEntry.functionsOnly linked.firWork)
    linked.lowered.cert linked.bigNatPlan 910 0
  IO.println s!"UTF-8 argument {repr cp}, wrapper {repr encoder.body}"
  IO.println "Body checks alone do not establish the Unicode scalar precondition."
  let mut generated := ""
  let mut checked : List Nat := []
  for line in (← IO.FS.readFile template).splitOn "\n" do
    if line.startsWith "-- check " then
      let ["--", "check", sid, name, arity] := line.splitOn " "
        | throw <| IO.userError s!"bad directive {line}"
      let some id := sid.toNat? | throw <| IO.userError line
      let some fd := linked.firWork.fun? id | throw <| IO.userError s!"missing {line}"
      unless fd.params.map Prod.fst == List.range fd.params.length &&
          some fd.params.length == arity.toNat? do
        throw <| IO.userError s!"parameter mismatch in {line}"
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

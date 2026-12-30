import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! The live Ix 0.6 shipped-link gate for the pinned `IxVM-C` artifact (`tools/ixvm-c.pin.json`,
`tools/ixvm-c.certified-bindings.json`, `tools/formal-aiur.keys`).

It links the pinned closure as the shipped artifact is built (`ixcc-aiur --preset ixvm
--certified-build --stream-elim` with the PGO profile `tools/ixvm-c-pgo.json`, hot/cold row
thresholds `160000`/`20000`, and at most `64` members per auto group) and evaluates, on that
one linked program:
- the live 29-binding `B2M16` gate (`StreamBindings.checkLinkedB2M16_29`, including
  `b2m16.compress64` and `ixvm.bytes.pack16_mod`, zero `blake3.*`),
- the certified cutover checks (`strictOk`, theorem and driver forms),
- the Pure Protocol `v7` per-chip build (`lb=3, Fp^5`), root checks (`rootChecksFields8B`),
  128-hex `B2M16` root/allowlist/VK pins, and 40-chip vectorization pin metadata
  (`ShippedLinkGate.v7LinkMetadataChecks` / `okV7Metadata`),
- negative controls rejecting dropped bindings and invalid 128-hex `B2M16` pins.

It then emits all 29 linked FIR binding bodies, arities, and canonical 128-hex `B2M16`
addresses for kernel reduction against `Scripts/CheckIxvmFir.lean.in`. -/

open IxCC IxCC.AiurBackend

private def pinned (pin : Lean.Json) (path field : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let digest ← IO.ofExcept ((pin.getObjVal? field).bind Lean.Json.getStr?)
  let ok :=
    if digest.length == 64 then Driver.blake3Hex bytes == digest
    else if digest.length == 128 then (Ixon.Address.blake3Pure bytes).toHex == digest
    else false
  unless ok do
    throw <| IO.userError s!"{path} does not match {field}"
  return bytes

private def sanitizeIdent (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '.' || c == '-' then '_' else c)

/-- The shipped build's grouping options beyond `--preset ixvm` (`ensure-ixvm-c`, `ci.yml`,
`Ix/Cli/FormalAiur.lean`). -/
def shippedHotRowThreshold : Nat := 160000
def shippedColdRowThreshold : Nat := 20000
def shippedAutoGroupMaxMembers : Nat := 64

def main (args : List String) : IO UInt32 := do
  let (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath) ←
    match args with
    | [path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath] =>
      pure (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath)
    | [path, _eqPath, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath] =>
      pure (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath)
    | _ =>
      throw <| IO.userError "expected closure, pin, template, output, PGO profile, \
        bindings allowlist, package and key pin paths"
  let pinText ← IO.FS.readFile pinPath
  let pin ← IO.ofExcept (Lean.Json.parse pinText)
  let bytes ← pinned pin path "closure_blake3"
  unless (pin.getObjVal? "equations_blake3").toOption == some .null do
    throw <| IO.userError s!"{pinPath}: expected equations_blake3 = null (auto-hints)"
  let some (sched, _) ← IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    | throw <| IO.userError "missing embedded schedule"
  let ci := Driver.certifiedFrontInputs (some sched)
  let front ← IO.ofExcept (ShippedLinkGate.front bytes ci)
  let alBytes ← IO.FS.readBinFile allowlistPath
  let some alText := String.fromUTF8? alBytes | throw <| IO.userError "bad allowlist UTF-8"
  let allowlist ← IO.ofExcept (CertifiedBuild.parseCertifiedBindingsAllowlistStrict alText)
  let (rows, shards?) ← IO.ofExcept (Driver.parseProfileShardsJson (← IO.FS.readFile profilePath))
  let profile : Driver.AutoGroupProfile := {
    rows? := some rows
    shardRows? := shards?.map (·.2)
    numShards := (shards?.map (·.1)).getD 0
    hotRowThreshold := shippedHotRowThreshold
    coldRowThreshold := shippedColdRowThreshold }
  let linked ← IO.ofExcept (ShippedLinkGate.link ci front rows)
  IO.println s!"linked with {rows.size} profile row counts: \
    {linked.lowered.program.functions.length} lowered functions, \
    {linked.boundFunIds.length} bound intrinsics, entry {linked.entry}"
  let fir := StructuredEntry.functionsOnly linked.firWork
  -- Negative controls on the live 29-binding B2M16 check and 128-hex digest guard.
  if StreamBindings.checkLinkedB2M16_29 front.levels.src
      { linked with boundFunIds := linked.boundFunIds.tail } then
    throw <| IO.userError "29-binding B2M16 check accepted a missing bound function"
  if ShippedLinkGate.isLowerHex128 "deadbeef" then
    throw <| IO.userError "128-hex B2M16 digest validator accepted a short hex string"
  -- Per-chip build under Pure Protocol v7 configuration (`lb=3`, quintic `Fp^5`).
  let entry := linked.entry
  let pCfg := ShippedLinkGate.v7PerChipConfig ci
  let specialized ← IO.ofExcept (Aiur.Generic.specialize linked.prepared.environment.source [entry])
  let inlined ← IO.ofExcept (Aiur.Inlining.prepareChecked specialized.program
    specialized.valid.1 specialized.inlineNames [entry])
  let cp ← IO.ofExcept (Aiur.Trace.compileAndReplayParProgram inlined.program inlined.valid.1
    [entry] pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk)
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare cp.artifact)
  let (groups, _) ← Driver.resolveCertifiedGroupsIO linked ci.sched cp.artifact physical
    true shippedAutoGroupMaxMembers none {} false 64 .balanced profile (quiet := true)
  let ⟨_, pc⟩ ← IO.ofExcept (Ix.Cert.ProgramBridge.buildExportedOfPerChip
    linked.prepared.environment.source entry groups pCfg)
  let ex ← IO.ofExcept (linked.prepared.environment.source.exportExecution [entry])
  let pins : ShippedLinkGate.Pins := {
    pin, pinText
    keysText := ← IO.FS.readFile keysPath
    allowlistBytes := alBytes
    allowlist
    packageBytes := ← IO.FS.readBinFile packagePath }
  let results := ShippedLinkGate.v7LinkMetadataChecks ci front linked pc ex pins
  for (name, ok) in results do
    IO.println s!"{name}: {ok}"
  unless ShippedLinkGate.allHold results do
    IO.eprintln "shipped-link gate: a live Ix 0.6 v7/B2M16 hypothesis failed on the shipped link"
    return 1
  IO.println s!"Shipped-link gate (Pure v7 / 29-binding B2M16): all {results.length} checks hold \
    across {fir.funList.length} FIR functions"
  let mut generated := ""
  let mut checked : List Nat := []
  for line in (← IO.FS.readFile template).splitOn "\n" do
    if line.startsWith "-- check-binding " then
      let ["--", "check-binding", name, arityStr] := line.splitOn " "
        | throw <| IO.userError s!"bad directive {line}"
      let some expectedArity := arityStr.toNat? | throw <| IO.userError line
      let some id := linked.boundFunIds.find? (fun g =>
        StreamBindings.boundFunIntrinsic? front.levels.src linked g == some name)
        | throw <| IO.userError s!"missing bound intrinsic {name} in linked.boundFunIds"
      let some fd := linked.firWork.fun? id
        | throw <| IO.userError s!"missing FIR fun {id} for {name}"
      unless fd.params.map Prod.fst == List.range expectedArity do
        throw <| IO.userError s!"parameter mismatch for {name} (fun {id}): got {repr (fd.params.map Prod.fst)}"
      let some addr := Driver.funAddress? front.levels.src fd
        | throw <| IO.userError s!"missing source address for {name} (fun {id})"
      let some kind := StreamBindings.shipped29B2M16KindOfSymbol name
        | throw <| IO.userError s!"unexpected non-allowlisted intrinsic {name}"
      unless CertifiedBuild.isCanonicalCertifiedBindingPin addr kind do
        throw <| IO.userError s!"128-hex B2M16 address mismatch for {name}: got {addr.toHex}"
      checked := id :: checked
      let ident := "bind_" ++ sanitizeIdent name
      let code := (reprStr fd.body).replace "\n" "\n  "
      generated := generated ++
        s!"def {ident} : IxCC.Fir.Code :=\n  {code}\n" ++
        s!"def {ident}_arity : Nat := {fd.params.length}\n" ++
        s!"def {ident}_addr : String := \"{addr.toHex}\"\n"
    else if line.startsWith "-- check " then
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
  unless checked.length == 29 && linked.boundFunIds.all checked.contains do
    throw <| IO.userError s!"expected 29 checked linked bindings, got {checked.length} (boundFunIds={linked.boundFunIds.length})"
  IO.FS.writeFile output generated
  IO.println s!"Emitted {checked.length} of 29 live B2M16 binding bodies for Lean to check"
  return 0

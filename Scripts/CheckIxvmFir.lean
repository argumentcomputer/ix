import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! The shipped-link gate for the pinned IxVM-C headline theorem
(`Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked`).

It links the pinned closure exactly as the shipped artifact is built (`ixcc-aiur --preset ixvm
--certified-build --stream-elim` with the PGO profile `tools/ixvm-c-pgo.json`, hot/cold row
thresholds `160000`/`20000` and at most `64` members per auto group, as in
`.github/actions/ensure-ixvm-c/action.yml`) and evaluates, on that one linked program, every
Boolean hypothesis of the theorem the driver can compute: the stream bindings (`checkLinked`),
the certified cut-over checks (`strictOk`, in the theorem's form and in the driver's), the per-chip
build, key and pin facts (`hb` … `hT`), and the literal dimensions (`hCount` … `hqpow`). The package
is checked byte for byte against the certificate built from this link and against
`tools/ixvm-c.pin.json` and `tools/formal-aiur.keys`. Any failure exits nonzero.

The front, the link, the checks and the verdict are the Lean functions of
`IxCC.AiurBackend.ShippedLinkGate` (`front`, `link`, `checks`, `ok`). This program runs them and
exits by the verdict; `Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run` and
`shipped_link_gate_two_run` prove that the verdict being `true` gives the conclusions of the
pinned headlines, from the equations this run exhibits (the front, link, per-chip build,
execution export and key it computed) and the hypotheses named below.

Not evaluated here: the translator binding (`hBind`, `hRunTrans`), which is a check on the
front half only; `Scripts/VerifyIxvmTranslateClosure.sh` evaluates it, and CI compares the
closure it reads with the one checked here.

It then emits the linked FIR bodies for kernel reduction against the simulation templates in
`CheckIxvmFir.lean.in`. -/

open IxCC IxCC.AiurBackend

private def pinned (pin : Lean.Json) (path field : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let digest ← IO.ofExcept ((pin.getObjVal? field).bind Lean.Json.getStr?)
  unless (Ixon.Address.blake3Pure bytes).toHex == digest do
    throw <| IO.userError s!"{path} does not match {field}"
  return bytes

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
  -- The certified bindings allowlist, as `run` loads it.
  let alBytes ← IO.FS.readBinFile allowlistPath
  let some alText := String.fromUTF8? alBytes | throw <| IO.userError "bad allowlist UTF-8"
  let allowlist ← IO.ofExcept (CertifiedBuild.parseCertifiedBindingsAllowlistStrict alText)
  -- The shipped link: the PGO profile's row counts reach the linker (`loadAutoGroupProfile`).
  let (rows, shards?) ← IO.ofExcept (Driver.parseProfileShardsJson (← IO.FS.readFile profilePath))
  let profile : Driver.AutoGroupProfile := {
    rows? := some rows
    shardRows? := shards?.map (·.2)
    numShards := (shards?.map (·.1)).getD 0
    hotRowThreshold := shippedHotRowThreshold
    coldRowThreshold := shippedColdRowThreshold }
  let linked ← IO.ofExcept (ShippedLinkGate.link ci front rows)
  IO.println s!"linked with {rows.size} profile row counts: \
    {linked.lowered.program.functions.length} lowered functions, entry {linked.entry}"
  -- The parts of `hLinked`, for the negative controls and for the report of a failure.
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
  let checkHash? := w.2.2.2.2.1.map fun spec =>
    StreamHashWords.check fir cert plan params.byteListDesc spec 13
  let candidate := StreamHashWords.pinned
  -- Negative controls on the binding and hash checks.
  if StreamBindings.checkLinked { linked with boundFunIds := linked.boundFunIds.tail } then
    throw <| IO.userError "binding check accepted a missing function"
  if let some checkHash := checkHash? then
    if checkHash { candidate with round := 13 } ||
        checkHash { candidate with idxCons := candidate.idxNil } then
      throw <| IO.userError "BLAKE3 check accepted a mismatched callee or constructor"
  -- The groups of the shipped build (`resolveCertifiedGroupsIO` over the compiled artifact).
  let entry := linked.entry
  let pCfg := ShippedLinkGate.perChipConfig ci
  let specialized ← IO.ofExcept (Aiur.Generic.specialize source [entry])
  let inlined ← IO.ofExcept (Aiur.Inlining.prepareChecked specialized.program
    specialized.valid.1 specialized.inlineNames [entry])
  let hcpRes := Aiur.Trace.compileAndReplayParProgram inlined.program inlined.valid.1
    [entry] pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk
  let (cp, compiled) ←
    match hcp : hcpRes with
    | .error err => throw <| IO.userError err
    | .ok cp =>
      let hvalid := (Aiur.Trace.compileAndReplayParProgram_valid hcp).2
      let compiled : Aiur.Optimized.GenericArtifact specialized :=
        ⟨inlined, cp.artifact, cp.artifact.config, hvalid⟩
      pure (cp, compiled)
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare cp.artifact)
  let (groups, _) ← Driver.resolveCertifiedGroupsIO linked ci.sched cp.artifact physical
    true shippedAutoGroupMaxMembers none {} false 64 .balanced profile (quiet := true)
  -- `hb`, `hex`, `hk`: the theorem's per-chip build of this link.
  let ex ← IO.ofExcept (source.exportExecution [entry])
  let ⟨id, cert⟩ ← IO.ofExcept
    (Ix.Cert.ProgramBridge.buildFromCompiled specialized compiled groups ex)
  let pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id :=
    { cert, replays := cp.replays, maxChosenDegree := cp.maxChosenDegree }
  let key ← IO.ofExcept
    (Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex ShippedLinkGate.entryIdx)
  -- The committed pins: `tools/ixvm-c.pin.json`, `tools/formal-aiur.keys`, the bindings allowlist
  -- and the shipped package.
  let pins : ShippedLinkGate.Pins := {
    pin, pinText
    keysText := ← IO.FS.readFile keysPath
    allowlistBytes := alBytes
    allowlist
    packageBytes := ← IO.FS.readBinFile packagePath }
  -- The checks and the verdict are `ShippedLinkGate.checks` and `ShippedLinkGate.ok`
  -- (`ok = allHold ∘ checks`, evaluated once).
  let results := ShippedLinkGate.checks ci front linked pc ex key pins
  unless results.lookup "hLinked: checkLinked" == some true do
    let checks : List (String × Bool) := [
      ("bound ids", linked.boundFunIds == StreamBindings.pinnedIds),
      ("bound definitions", linked.boundFunIds.all fun g =>
         orig.program.functions.any (fun f => f.name == Lower.funName g)),
      ("bytes library", BytesPrimLink.usesBytesPrimLibrary linked.lowered.program.functions),
      ("Unicode caller guard", ScalarGuard.checkProgram fir 900 (.src 9839)),
      ("string implementations", StreamBindings.StringCheck.checkSource source [linked.entry] fir cert plan fns),
      ("Stage A BLAKE3", linked.boundFunIds.contains 13 &&
         (checkHash?.map (· candidate)).getD false),
      ("Stage B codecs", StreamBindings.CodecCheck.checkAll fir cert plan params.byteListDesc w.2.2.2.2.2),
      ("integer implementations", StreamBindings.IntCheck.check fir cert plan fns),
      ("bitvec_to_nat", StreamBindings.BitVecCheck.check774 fir cert plan fns),
      ("bitvec_ult", StreamBindings.BitVecCheck.check775 fir cert plan fns),
      ("digest_words_eq", StreamBindings.ByteCheck.check fir cert plan fns 12),
      ("byte_crumbs4", StreamBindings.ByteCheck.check fir cert plan fns 187),
      ("hash_leaf33", StreamBindings.HashCallerCheck.check fir cert plan fns 123),
      ("hash_node65", StreamBindings.HashCallerCheck.check fir cert plan fns 124)]
    for (name, ok) in checks do
      IO.println s!"  checkLinked part {name}: {ok}"
  for (name, ok) in results do
    IO.println s!"{name}: {ok}"
  unless ShippedLinkGate.allHold results do
    IO.eprintln "shipped-link gate: a hypothesis of the pinned theorem fails on the shipped link"
    return 1
  IO.println s!"Shipped-link gate: all {results.length} checks hold; checked all 31 implementations \
    and the scalar guard on {fir.funList.length} FIR functions"
  IO.println "Verdict: IxCC.AiurBackend.ShippedLinkGate.ok = true, the hypothesis hOk of \
    Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run and shipped_link_gate_two_run"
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
  return 0

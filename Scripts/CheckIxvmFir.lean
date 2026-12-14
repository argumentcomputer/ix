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

/-- `encodeFixedSource` of `IxCCAiur/Main.lean` (the driver's executable, which this checker
cannot import): the canonical little-endian `u64` layout of a fixed source. -/
def encodeFixedSource (s : Ix.Cert.MultiStark.FixedTables.Source) : ByteArray := Id.run do
  let push (b : ByteArray) (n : Nat) : ByteArray :=
    (List.range 8).foldl (init := b) fun acc i => acc.push (UInt8.ofNat ((n >>> (8 * i)) % 256))
  let mut b := push ByteArray.empty s.tables.size
  for t in s.tables do
    b := push b t.size
    b := push b (t.getD 0 #[]).size
    for row in t do
      for cell in row do
        b := push b cell
  b := push b s.maps.size
  for (i, o) in s.maps do
    b := push b i
    b := push b o
  return b

def main (args : List String) : IO UInt32 := do
  let [path, eqPath, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath] :=
      args
    | throw <| IO.userError "expected closure, equations, pin, template, output, PGO profile, \
        bindings allowlist, package and key pin paths"
  let pinText ← IO.FS.readFile pinPath
  let pin ← IO.ofExcept (Lean.Json.parse pinText)
  let bytes ← pinned pin path "closure_blake3"
  let equations ← pinned pin eqPath "equations_blake3"
  let some text := String.fromUTF8? equations | throw <| IO.userError "bad equations UTF-8"
  let json ← IO.ofExcept (Src.Hints.checkJsonText text >>= fun () => Lean.Json.parse text)
  let some (sched, _) ← IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    | throw <| IO.userError "missing embedded schedule"
  let ci := Driver.certifiedFrontInputs (some sched)
  let front ← IO.ofExcept (Driver.frontCertified bytes json ["IxCCAiur.IxVM.verify"]
    ci.noInlineAddrs ci.limits ci.frontOpts)
  let mut results : Array (String × Bool) := #[]
  -- `front.userFir` (what the driver links) is `front.levels.fir` (what the theorem links).
  results := results.push ("front: no temporary roots (userFir = levels.fir)",
    front.origRootCount.isNone)
  -- The certified bindings allowlist, as `run` loads and checks it.
  let alBytes ← IO.FS.readBinFile allowlistPath
  let alDigest? := ((pin.getObjValAs? String "certified_bindings_allowlist_blake3").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "certified_bindings_allowlist_blake3" h).toOption)
  results := results.push ("allowlist: BLAKE3 equals the pin",
    alDigest?.isSome && (CertifiedBuild.checkAllowlistDigest alBytes alDigest?).toBool)
  let some alText := String.fromUTF8? alBytes | throw <| IO.userError "bad allowlist UTF-8"
  let allowlist ← IO.ofExcept (CertifiedBuild.parseCertifiedBindingsAllowlistStrict alText)
  results := results.push ("allowlist: schedule bindings authenticated",
    CertifiedBindings23.checkScheduleBindingsAllowlist ci.sched allowlist)
  results := results.push ("allowlist: validated against the front",
    (CertifiedBuild.validateAllowlistAgainstFront allowlist front.input.env front.levels.src
      front.userFir).toBool)
  -- The shipped link: the PGO profile's row counts reach the linker (`loadAutoGroupProfile`).
  let (rows, shards?) ← IO.ofExcept (Driver.parseProfileShardsJson (← IO.FS.readFile profilePath))
  let profile : Driver.AutoGroupProfile := {
    rows? := some rows
    shardRows? := shards?.map (·.2)
    numShards := (shards?.map (·.1)).getD 0
    hotRowThreshold := shippedHotRowThreshold
    coldRowThreshold := shippedColdRowThreshold }
  let linked ← IO.ofExcept (Driver.linkTypedWithEnv (some front.input.env) front.levels.src
    front.levels.fir 0 ci.sched (inlineFuse := true) (partialEval := false) (fieldLower := false)
    (compression := {linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim"})
    (fuelErase := true) (fuelEraseMin := 2 ^ 62 - 1) (deadFieldErase := true) (constFold := true)
    (partialEvalTargeted := false) (certifiedLink := true) (paramsEntry := true)
    (streamElim := true) (profileRows := rows))
  IO.println s!"linked with {rows.size} profile row counts: \
    {linked.lowered.program.functions.length} lowered functions, entry {linked.entry}"
  results := results.push ("fuel-erase: no rejects (--preset ixvm)",
    CertifiedBuild.checkFuelEraseNoExtRejects linked)
  -- `hStrict`, in the theorem's form, then as the driver evaluates it.
  let strictThm := (CertifiedBuild.evaluateCertifiedCutoverChecks linked (2 ^ 62 - 1) true 0
    (some front) none CertifiedBuild.expectedCertifiedRootName true true true true).strictOk
  results := results.push ("hStrict: strictOk (theorem form)", strictThm)
  let rootAddr? := ((pin.getObjValAs? String "root_address").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "root_address" h).toOption)
  let strictDrv := (CertifiedBuild.evaluateCertifiedCutoverChecks linked (2 ^ 62 - 1) true 0
    (some front) (some allowlist) CertifiedBuild.expectedCertifiedRootName true true true true
    rootAddr?).strictOk
  results := results.push ("strictOk (driver form: allowlist, pinned root address)",
    rootAddr?.isSome && strictDrv)
  -- `hLinked`.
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
  let linkedOk := StreamBindings.checkLinked linked
  results := results.push ("hLinked: checkLinked", linkedOk)
  unless linkedOk do
    let checks : List (String × Bool) := [
      ("bound ids", linked.boundFunIds == StreamBindings.pinnedIds),
      ("bound definitions", linked.boundFunIds.all fun g =>
         orig.program.functions.any (fun f => f.name == Lower.funName g)),
      ("bytes library", BytesPrimLink.usesBytesPrimLibrary linked.lowered.program.functions),
      ("Unicode caller guard", ScalarGuard.checkProgram fir 911 (.src 9352)),
      ("string implementations", StreamBindings.StringCheck.checkSource source [linked.entry] fir cert plan fns),
      ("Stage A BLAKE3", linked.boundFunIds.contains 13 &&
         (checkHash?.map (· candidate)).getD false),
      ("Stage B codecs", StreamBindings.CodecCheck.checkAll fir cert plan params.byteListDesc w.2.2.2.2.2),
      ("integer implementations", StreamBindings.IntCheck.check fir cert plan fns),
      ("bitvec_to_nat", StreamBindings.BitVecCheck.check774 fir cert plan fns),
      ("bitvec_ult", StreamBindings.BitVecCheck.check775 fir cert plan fns),
      ("digest_words_eq", StreamBindings.ByteCheck.check fir cert plan fns 12),
      ("byte_crumbs4", StreamBindings.ByteCheck.check fir cert plan fns 217),
      ("hash_leaf33", StreamBindings.HashCallerCheck.check fir cert plan fns 131),
      ("hash_node65", StreamBindings.HashCallerCheck.check fir cert plan fns 132)]
    for (name, ok) in checks do
      IO.println s!"  checkLinked part {name}: {ok}"
  -- Negative controls on the binding and hash checks.
  if StreamBindings.checkLinked { linked with boundFunIds := linked.boundFunIds.tail } then
    throw <| IO.userError "binding check accepted a missing function"
  if let some checkHash := checkHash? then
    if checkHash { candidate with round := 13 } ||
        checkHash { candidate with idxCons := candidate.idxNil } then
      throw <| IO.userError "BLAKE3 check accepted a mismatched callee or constructor"
  -- `hPtrSlope`, `hPtrSlack` (and the pin's record of them).
  let ptrSlope := CertifiedBuild.activePtrEqSlope fir cert linked.resolvedSched plan
  let ptrSlack := CertifiedBuild.activePtrEqSlack fir cert linked.resolvedSched plan
  results := results.push (s!"hPtrSlope: activePtrEqSlope = 1 (got {ptrSlope})", ptrSlope == 1)
  results := results.push (s!"hPtrSlack: activePtrEqSlack = 54 (got {ptrSlack})", ptrSlack == 54)
  results := results.push ("pin ptr_slope/ptr_slack equal the link's",
    (pin.getObjValAs? Nat "ptr_slope").toOption == some ptrSlope &&
      (pin.getObjValAs? Nat "ptr_slack").toOption == some ptrSlack)
  results := results.push ("hFuel, hFold: pin fuel_erase_min = 2^62-1, const_fold",
    (pin.getObjValAs? Nat "fuel_erase_min").toOption == some (2 ^ 62 - 1) &&
      (pin.getObjValAs? Bool "const_fold").toOption == some true)
  -- The groups of the shipped build (`resolveCertifiedGroupsIO` over a first compile).
  let entry := linked.entry
  let pCfg : Ix.Cert.ProgramBridge.PerChipConfig := {
    config := ci.sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := 2
    extDegree := Aiur.Optimized.DegreeBudget.v6ExtDegree
    isZk := false }
  let specialized ← IO.ofExcept (Aiur.Generic.specialize source [entry])
  let inlined ← IO.ofExcept (Aiur.Inlining.prepareChecked specialized.program
    specialized.valid.1 specialized.inlineNames [entry])
  let cp ← IO.ofExcept (Aiur.Trace.compileAndReplayParProgram inlined.program inlined.valid.1
    [entry] pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk)
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare cp.artifact)
  let (groups, _) ← Driver.resolveCertifiedGroupsIO linked ci.sched cp.artifact physical
    true shippedAutoGroupMaxMembers none {} false 64 .balanced profile (quiet := true)
  -- `hb`, `hex`, `hk`: the theorem's per-chip build of this link.
  let ⟨_, pc⟩ ← IO.ofExcept (Ix.Cert.ProgramBridge.buildExportedOfPerChip source entry groups pCfg)
  let ex ← IO.ofExcept (source.exportExecution [entry])
  let entryIdx := 0
  let key ← IO.ofExcept (Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx)
  let vkBytes := CertiFri.P3.Wire.encodeKey key
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
  let fixedSrc := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc
  let sourceBytes := encodeFixedSource fixedSrc
  let packageBytes ← IO.FS.readBinFile packagePath
  let pkgHex := (Ixon.Address.blake3Pure packageBytes).toHex
  let vkHex := (Ixon.Address.blake3Pure vkBytes).toHex
  -- The committed pins: `tools/ixvm-c.pin.json` and the `ixvm-c` lines of `tools/formal-aiur.keys`.
  let keysLines := (← IO.FS.readFile keysPath).splitOn "\n" |>.map (·.trimAscii.toString)
  let field (name : String) (i : Nat) : Option String :=
    match keysLines.filter (·.startsWith s!"{name} ") with
    | [line] => (line.splitOn " ")[i]?
    | _ => none
  let pinPkgHex := (pin.getObjValAs? String "package_blake3").toOption
  let keysPkgHex := field "ixvm-c" 1
  let keysVkHex := field "ixvm-c" 2
  let keysEntry := (field "ixvm-c" 3).bind String.toNat?
  let keysPinHex := field "ixvm-c-pin" 1
  let digestOf (hex? : Option String) : ByteArray :=
    match hex?.bind fun h => (CertifiedBuild.parseHexDigest64 "digest" h).toOption with
    | some a => a.hash
    | none => ByteArray.empty
  let pinnedPkgDigest := digestOf keysPkgHex
  let pinnedVkDigest := digestOf keysVkHex
  results := results.push (s!"package BLAKE3 {pkgHex} = pin package_blake3 = keys ixvm-c",
    pinPkgHex == some pkgHex && keysPkgHex == some pkgHex)
  results := results.push (s!"key BLAKE3 {vkHex} = keys ixvm-c", keysVkHex == some vkHex)
  results := results.push ("keys ixvm-c entry = pin entry_index = 0",
    keysEntry == some entryIdx && (pin.getObjValAs? Nat "entry_index").toOption == some entryIdx)
  results := results.push ("keys ixvm-c-pin = BLAKE3 of the pin file",
    keysPinHex == some (Ixon.Address.blake3Pure pinText.toUTF8).toHex)
  let sys? := key.toPinnedSystem
  results := results.push ("hsys: toPinnedSystem", sys?.isSome)
  results := results.push ("hdec: decodeKey (encodeKey key) re-encodes to the same bytes",
    match CertiFri.P3.Wire.decodeKey vkBytes with
    | some k => (CertiFri.P3.Wire.encodeKey k).data == vkBytes.data
    | none => false)
  results := results.push ("hkey: Pinned.keyOk", Ix.Cert.MultiStark.Pinned.keyOk key)
  results := results.push ("hbase: Pinned.keyedBaseOk", Ix.Cert.MultiStark.Pinned.keyedBaseOk key)
  results := results.push ("hplain: Pinned.keyedPlainOk",
    Ix.Cert.MultiStark.Pinned.keyedPlainOk key)
  results := results.push ("hfixed: Pinned.noFixedOk = false",
    !Ix.Cert.MultiStark.Pinned.noFixedOk key)
  results := results.push ("hroot: rootChecksFields8B",
    IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert
      (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx)
  results := results.push ("package bytes = encoding of this link's certificate",
    Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip pc ex packageBytes)
  results := results.push ("hpin: checkCompiledIxVMKeyPinPerChip",
    Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest)
  results := results.push ("hT: fixedTraceOk (fixedTraceOkExec, equal by fixedTraceOkExec_eq)",
    match sys? with
    | some sys => Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys fixedSrc.fixedTables)
    | none => false)
  let fnCount := pc.cert.compiled.inlined.program.functions.length
  let maxExpand := pc.cert.compiled.inlined.maxExpandDepth
  let rom := IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
    pc.cert.specialized.program.enums 1 (2 ^ 39)
  results := results.push (s!"hCount: 2438 inlined functions (got {fnCount})", fnCount == 2438)
  results := results.push (s!"hExpand: maxExpandDepth 5 (got {maxExpand})", maxExpand == 5)
  results := results.push (s!"hRom: effectiveRomDepthBound = 47127817145548800 (got {rom})",
    rom == 47127817145548800)
  results := results.push ("hbl, hqn, hqpow: logBlowup 2, numQueries ≥ 128, queryPowBits 20",
    key.params.logBlowup == 2 && decide (128 ≤ key.params.numQueries) &&
      key.params.queryPowBits == 20)
  let mut allOk := true
  for (name, ok) in results do
    IO.println s!"{name}: {ok}"
    allOk := allOk && ok
  unless allOk do
    IO.eprintln "shipped-link gate: a hypothesis of the pinned theorem fails on the shipped link"
    return 1
  IO.println s!"Shipped-link gate: all {results.size} checks hold; checked all 31 implementations \
    and the scalar guard on {fir.funList.length} FIR functions"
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

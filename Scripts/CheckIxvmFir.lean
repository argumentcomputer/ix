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
- the Pure Protocol `v7` per-chip metadata + 29-binding checks
  (`ShippedLinkGate.v7LinkMetadataChecks` / `okV7Metadata`: `lb=3, Fp^5` per-chip build,
  `rootChecksFields16B`, 128-hex `B2M16` root/allowlist/VK pin metadata, and 41-chip
  vectorization pin metadata — note that this per-chip check skips `VectorizedPlan`
  construction and does NOT by itself run full `ShippedLinkGate.shippedV7LinkGate`),
- when a Pure Protocol `v7` verifying-key blob is supplied via `--vk-v7 <path>` (or
  `$IX_IXVM_VK_V7`, or an exported sibling `.vk` file next to the package / `tools/ixvm-c.vk`),
  the **proved** `ShippedLinkGate.checkV7KeyPin` (`ShippedLinkGate.checkV7KeyPin_sound`),
  verifying `decodeV7Key`, CDHZ25 FRI parameters (`lb=3, mla=4, lfp=8, q≥187, qpow=28, cpow=0`),
  `pinningOkV7`, `admissibleHeightOkV7`, `v7MaxLogDegree = 25`, `!hasForbiddenMemseg`, and BOTH
  128-hex `B2M16` digests (`ixvm-c` raw `.vk` bytes AND `ixvm-c-vk64` header `vkDigest64`),
- positive and negative controls on `checkLinkedB2M16_29`, `isLowerHex128`, and
  `ShippedLinkGate.checkV7KeyPin` (rejecting dropped bindings, short hex digests, conflated
  `ixvm-c`/`ixvm-c-vk64` digests, sub-floor `q=186 < 187`, and empty VK bytes).

It then emits all 29 linked FIR binding bodies, arities, and canonical 128-hex `B2M16`
addresses for kernel reduction against `Scripts/CheckIxvmFir.lean.in`. -/

open IxCC IxCC.AiurBackend

/-- The closure file pin uses BLAKE3. The separate 64-byte Ixon root
uses B2M16, including through the historical Ixon.Address.blake3Pure alias. -/
private def matchesClosure (bytes : ByteArray) (digest : String) : Bool :=
  digest.length == 64 && Driver.blake3Hex bytes == digest

#guard matchesClosure ByteArray.empty "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard !(matchesClosure (ByteArray.mk #[0]) (Driver.blake3Hex ByteArray.empty))
#guard !(matchesClosure ByteArray.empty (Ixon.Address.b2m16Pure ByteArray.empty).toHex)

private def pinnedClosure (pin : Lean.Json) (path : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let digest ← IO.ofExcept (pin.getObjValAs? String "closure_blake3")
  unless matchesClosure bytes digest do
    throw <| IO.userError s!"{path} does not match closure_blake3"
  return bytes

private def sanitizeIdent (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '.' || c == '-' then '_' else c)

/-- The shipped build's grouping options beyond `--preset ixvm` (`ensure-ixvm-c`, `ci.yml`,
`Ix/Cli/FormalAiur.lean`). -/
def shippedHotRowThreshold : Nat := 160000
def shippedColdRowThreshold : Nat := 20000
def shippedAutoGroupMaxMembers : Nat := 64

private structure GateCliArgs where
  vkV7Path? : Option String := none
  positional : List String := []

private def parseGateArgs : List String → GateCliArgs → Except String GateCliArgs
  | [], acc => .ok acc
  | "--vk-v7" :: p :: rest, acc =>
    if acc.vkV7Path?.isSome then .error "duplicate --vk-v7 flag"
    else parseGateArgs rest { acc with vkV7Path? := some p }
  | ["--vk-v7"], _ => .error "missing path argument after --vk-v7"
  | arg :: rest, acc =>
    if arg.startsWith "--" then .error s!"unknown flag {arg}"
    else parseGateArgs rest { acc with positional := acc.positional ++ [arg] }

/-- Resolve the Pure Protocol `v7` verifying-key `.vk` path:
1. If `--vk-v7 <path>` was passed, require that exact file (fail closed if absent).
2. Else if `IX_IXVM_VK_V7` is set and non-empty, require that exact file (fail closed if absent).
3. Else probe standard sibling/default paths (`<pkg>.vk`, `<pkg-stem>.vk`, `<pkg-dir>/ixvm-c.vk`,
   `tools/ixvm-c.vk`) and return the first existing file, or `none` if absent. -/
private def resolveVkV7Path (explicit? : Option String) (packagePath : String) :
    IO (Option System.FilePath) := do
  if let some p := explicit? then
    let fp := System.FilePath.mk p
    unless ← fp.pathExists do
      throw <| IO.userError s!"--vk-v7 path does not exist: {p}"
    return some fp
  if let some p ← IO.getEnv "IX_IXVM_VK_V7" then
    if !p.isEmpty then
      let fp := System.FilePath.mk p
      unless ← fp.pathExists do
        throw <| IO.userError s!"IX_IXVM_VK_V7 path does not exist: {p}"
      return some fp
  let pkgFp := System.FilePath.mk packagePath
  let stemVk : System.FilePath :=
    if packagePath.endsWith ".ixa" then
      System.FilePath.mk ((packagePath.dropEnd 4).toString ++ ".vk")
    else
      System.FilePath.mk (packagePath ++ ".vk")
  let candidates : List System.FilePath := [
    System.FilePath.mk (packagePath ++ ".vk"),
    stemVk,
    (pkgFp.parent.getD (System.FilePath.mk ".")) / "ixvm-c.vk",
    System.FilePath.mk "tools/ixvm-c.vk"
  ]
  for cand in candidates do
    if ← cand.pathExists then
      return some cand
  return none

def main (args : List String) : IO UInt32 := do
  let parsed ← IO.ofExcept (parseGateArgs args {})
  let (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath) ←
    match parsed.positional with
    | [path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath] =>
      pure (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath)
    | [path, _eqPath, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath] =>
      pure (path, pinPath, template, output, profilePath, allowlistPath, packagePath, keysPath)
    | _ =>
      throw <| IO.userError "expected [--vk-v7 <IXVM-C.vk>] closure, pin, template, output, \
        PGO profile, bindings allowlist, package and key pin paths"
  let pinText ← IO.FS.readFile pinPath
  let pin ← IO.ofExcept (Lean.Json.parse pinText)
  let bytes ← pinnedClosure pin path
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
  -- Alter only the pre-fusion wrapper. The function ID, FIR body, pin and
  -- argument layout still match, so the adapter itself must reject it.
  let some packer := linked.boundFunIds.find? (fun g =>
    StreamBindings.boundFunIntrinsic? front.levels.src linked g == some "ixvm.bytes.pack16_mod")
    | throw <| IO.userError "missing ixvm.bytes.pack16_mod"
  let some pre := linked.loweredPreFuse?
    | throw <| IO.userError "missing pre-fusion program"
  let broken := pre.program.functions.map fun f =>
    if Lower.qualified f.name == Lower.qualified (Lower.funName packer) then
      { f with body := .literal 0 }
    else f
  if StreamBindings.Pack16.checkUnfused fir linked.lowered.cert linked.bigNatPlan broken packer then
    throw <| IO.userError "packing adapter accepted an altered pre-fusion function"
  -- Positive & negative controls on the live 29-binding B2M16 check, 128-hex digest guard, and
  -- the proved `ShippedLinkGate.checkV7KeyPin` gate (`ShippedLinkGate.checkV7KeyPin_sound`).
  if StreamBindings.checkLinkedB2M16_29 front.levels.src
      { linked with boundFunIds := linked.boundFunIds.tail } then
    throw <| IO.userError "29-binding B2M16 check accepted a missing bound function"
  if ShippedLinkGate.isLowerHex128 "deadbeef" then
    throw <| IO.userError "128-hex B2M16 digest validator accepted a short hex string"
  unless ShippedLinkGate.checkV7KeyPin
      ShippedLinkGate.sampleV7KeyBytes ShippedLinkGate.sampleV7KeysText "ixvm-c" do
    throw <| IO.userError "checkV7KeyPin rejected valid layout-8 sample v7 verifying key"
  if ShippedLinkGate.checkV7KeyPin
      ShippedLinkGate.sampleV7KeyBytes ShippedLinkGate.sampleV7KeysTextConflated "ixvm-c" then
    throw <| IO.userError "checkV7KeyPin accepted conflated ixvm-c / ixvm-c-vk64 digests"
  if ShippedLinkGate.checkV7KeyPin
      (Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 186 1)
      ShippedLinkGate.sampleV7KeysText "ixvm-c" then
    throw <| IO.userError "checkV7KeyPin accepted sub-floor CDHZ25 queries (186 < 187)"
  if ShippedLinkGate.checkV7KeyPin
      ByteArray.empty ShippedLinkGate.sampleV7KeysText "ixvm-c" then
    throw <| IO.userError "checkV7KeyPin accepted empty verifying-key bytes"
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
    IO.eprintln "shipped-link gate: a live Ix 0.6 v7/B2M16 metadata/binding check failed on the shipped link"
    return 1
  let vkV7Path? ← resolveVkV7Path parsed.vkV7Path? packagePath
  match vkV7Path? with
  | some vkFp =>
    let vkV7Bytes ← IO.FS.readBinFile vkFp
    let v7KeyOk := ShippedLinkGate.checkV7KeyPin vkV7Bytes pins.keysText "ixvm-c"
    IO.println s!"hV7Key (proved ShippedLinkGate.checkV7KeyPin on {vkFp}: decodeV7Key + \
      CDHZ25 lb=3 mla=4 lfp=8 q≥187 qpow=28 + pinningOkV7 + admissibleHeightOkV7 + \
      v7MaxLogDegree=25 + !hasForbiddenMemseg + dual ixvm-c & ixvm-c-vk64 B2M16 pins): {v7KeyOk}"
    unless v7KeyOk do
      IO.eprintln s!"shipped-link gate: proved ShippedLinkGate.checkV7KeyPin failed on {vkFp}"
      return 1
    IO.println s!"Shipped-link gate mode: metadata+29-binding-B2M16 (v7LinkMetadataChecks) + \
      proved checkV7KeyPin ({vkFp}) — all {results.length} metadata/binding checks + \
      checkV7KeyPin hold across {fir.funList.length} FIR functions \
      (per-chip build only; {ShippedLinkGate.v7VectorizedCount}-chip VectorizedPlan check requires full shippedV7LinkGate)"
  | none =>
    IO.println s!"Shipped-link gate mode: metadata+29-binding-B2M16 ONLY \
      (v7LinkMetadataChecks / okV7Metadata; no --vk-v7 / exported .vk file found) — \
      all {results.length} metadata/binding checks hold across {fir.funList.length} FIR functions \
      (note: proved checkV7KeyPin VK decode/dual-B2M16-pinning and {ShippedLinkGate.v7VectorizedCount}-chip VectorizedPlan \
      checks of full shippedV7LinkGate did NOT run)"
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

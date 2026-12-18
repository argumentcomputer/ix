import Ix.Cert.IxVMBridge.RootCheck
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.Retained
import Ix.Cert.ProgramBridge.OuterLinkCheck
import Ix.Cert.ProgramBridge.OuterZkLink
import Ix.Address.Pure
import MultiStark.FixedIxvmKey

set_option autoImplicit false

/-! # The root-message checks of the certified programs (`root-checks`)

`root-checks` (or `root-checks ixvm`) builds the certified compilation of `IxVM_A.source` the IxVM
key is computed from (`FormalKey.buildExported`), exports its execution, and evaluates the
root-message checks `Ix.Cert.IxVMBridge.rootChecksB` at the entry index, the runnable hypothesis
of `Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks`.

`root-checks aggregation` and `root-checks verifier` build the certified compilation of the
aggregation program or of the recursive verifier (`ProgramSpec.build`: `buildExportedOf`, the
execution export, `formalKeyOfCertOf` at the pinned entry index) and evaluate
`Ix.Cert.ProgramBridge.rootChecksOfB` at the entry index, the runnable hypotheses of
`aggrLink_formalKey_of_checks` and `recursionLink_formalKey_of_checks`; they print the BLAKE3
digest of the key's bytes and whether the key has a pinned system. They also evaluate
`retainedOkB` on `retainedNamesAggr` / `retainedNamesRec` (`Ix.Cert.ProgramBridge.Retained`) and
check that the list is exactly the list of functions the certificate retains.
`root-checks retained-names (aggregation | verifier) <out>` writes that list as a Lean literal.

`root-checks aggregation-c <ixvm-vk.bin> [--vk <aggr.vk.bin>] [--keys <pin-file>]` and
`root-checks aggregation-a <ixvm-vk.bin> [--vk <aggr.vk.bin>] [--keys <pin-file>]` require an
explicit `<ixvm-vk.bin>` path in both modes so the checked input key cannot silently diverge.
They first check that the input `IxVM` verifying key passes `CertiFri.P3.Wire.decodeKey`,
`Ix.Cert.MultiStark.Pinned.keyOk`, and `!Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom` (and,
with `--keys`, matches the pinned `ixvm-c` or `ixvm-a` BLAKE3 digest). They then build the
fixed-`IxVM`-VK aggregation program via `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`,
run the keyed checked compilation passes matching
`MultiStark.FixedIxvmKey.compileAggregateWithIxvmKeyPackage` (`Modules.prepareWithKey`,
`Generic.specializeWithKey`, `Inlining.prepareChecked`, `Prepared.exportExecutionFromInlined`,
`Trace.compileParallelChecked`), build the certificate via
`Ix.Cert.ProgramBridge.buildFromCompiled` under `MultiStark.FixedIxvmKey.fixedIxvmFunctionGroups`
(feeding `Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromCompiled`), derive the key via
`formalKeyOfCertOf` at `aggrEntryIndex`, and evaluate `rootChecksOfB` at widths `[8, 8]`,
`key.toPinnedSystem.isSome`, `Pinned.keyOk`, `!Pinned.keyHasUnsegmentedRom`,
`FixedTables.programKeyBoundsOk`, `KeyBounds.claimLenOk` at
`ConsumerKeyCheck.aggregationClaimLength` (`18`), and
`(Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true` (matching
`WireBridge.FixedAggrLink.fixedAggrKeyChecksB`, where `T` is
`FixedTables.fixedTrace pinnedSys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables`
and `vkBytes` is the `--vk` file when given or `encodeKey key` otherwise; fails closed if
`key.toPinnedSystem` is `none`). The retained
function count is printed without checking against `retainedNamesAggr`, since fixed-`IxVM`-VK
aggregation changes the retained `FixedIxvmKey::*` function set. With `--vk`, the derived
`encodeKey` bytes are checked for byte equality (printing both `Address.blake3Pure` digests).
With `--keys`, any `parameters` line, the derived BLAKE3 digest, and the pinned entry index are
checked against `aggregation-c` or `aggregation-a`.

All use the callable numbering `callableIndexFast`, the same function as `callableIndexOf`
(`callableIndexFast_eq`). Each conjunct is evaluated and timed separately before the whole
check. Exits with status 1 when a check fails, and status 2 on invalid arguments.

```
lake exe root-checks [ixvm | aggregation | verifier]
lake exe root-checks (aggregation-c | aggregation-a) <ixvm-vk.bin> [--vk <aggr.vk.bin>] [--keys <pin-file>]
lake exe root-checks shrinker-pins <pin-file>
lake exe root-checks retained-names (aggregation | verifier) <out>
```
-/

open Ix.Cert.MultiStark.FormalKey Ix.Cert.IxVMBridge

/-- Run `act`, print its value and time, and flush. -/
def stage {α : Type} [ToString α] (name : String) (act : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let v := act ()
  IO.println s!"{name} = {v}"
  let t' ← IO.monoMsNow
  IO.println s!"{name}: {t' - t} ms"
  (← IO.getStdout).flush
  return v

def hexBytes (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def ixvmMain : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match buildExported IxVM_A.functionGroups with
  | .error e => IO.eprintln s!"buildExported failed: {e}"; return 1
  | .ok ⟨_, cert⟩ =>
    let t1 ← IO.monoMsNow
    IO.println s!"buildExported: {t1 - t0} ms"
    (← IO.getStdout).flush
    match IxVM_A.source.exportExecution [IxVM_A.entry] with
    | .error e => IO.eprintln s!"exportExecution failed: {e}"; return 1
    | .ok ex =>
      let t2 ← IO.monoMsNow
      IO.println s!"exportExecution: {t2 - t1} ms"
      (← IO.getStdout).flush
      let idOf := callableIndexFast (certBytecode cert ex)
      let root := rootMessage cert zeroDigest
      let sys := Aiur.Optimized.Depth.system cert.cfg cert.prepared.system
      let chips := Aiur.Tiling.Grouped.allChips cert.plan
      let _ ← stage "callable count" fun _ => (callableNamesOf (certBytecode cert ex)).length
      let _ ← stage "chips" fun _ => chips.length
      let _ ← stage "sends" fun _ => (chips.flatMap Aiur.Circuit.Chip.sends).length
      let _ ← stage "map claims" fun _ => sys.mapClaims.length
      let _ ← stage "claim shape groups" fun _ =>
        (groupBy (K := String) Aiur.Circuit.Message.channel Aiur.Circuit.Erasure.messageShape
          sys.mapClaims).size
      let _ ← stage "channels" fun _ => (Aiur.Tiling.Bridge.channels sys chips root).length
      let _ ← stage "channel id groups" fun _ =>
        (groupBy (K := Nat) idOf id (Aiur.Tiling.Bridge.channels sys chips root)).size
      let _ ← stage "not recursive" fun _ => !cert.cfg.recursive IxVM_A.entry
      let _ ← stage "not a range name" fun _ => !cert.cfg.names.contains IxVM_A.entry
      let _ ← stage "entry signature" fun _ =>
        match cert.compiled.system.findChip? IxVM_A.entry with
        | some target => decide (Aiur.Circuit.Erasure.messageShape (entryMessage zeroDigest) =
            Aiur.Circuit.Erasure.signature target)
        | none => true
      let _ ← stage "shapedCheckFast" fun _ => shapedCheckFast sys chips idOf root (2 ^ 63)
      let _ ← stage "checkContext" fun _ =>
        match sys.checkContext (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root with
        | .ok () => true
        | .error _ => false
      let _ ← stage "entry index" fun _ => idOf IxVM_A.entry == entryIndex
      let ok ← stage "rootChecksB" fun _ =>
        rootChecksB cert (callableIndexFast (certBytecode cert ex)) entryIndex
      return if ok then 0 else 1

open Ix.Cert.ProgramBridge in
def programMain (s : ProgramSpec) (retainedLit : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let bc ← IO.lazyPure fun _ => s.build
  match bc with
  | .error e => IO.eprintln s!"build failed: {e}"; return 1
  | .ok (⟨_, cert⟩, ex, _, key) =>
    let t1 ← IO.monoMsNow
    IO.println s!"buildExportedOf, exportExecution, formalKeyOfCertOf: {t1 - t0} ms"
    let bytes := CertiFri.P3.Wire.encodeKey key
    IO.println s!"key: {bytes.size} bytes, blake3 {hexBytes (Address.blake3Pure bytes).hash}"
    IO.println s!"key.toPinnedSystem.isSome = {key.toPinnedSystem.isSome}"
    (← IO.getStdout).flush
    let idOf := callableIndexFast (certBytecodeOf cert ex)
    let zero := zeroPub s.widths
    let root := rootMessageOf cert zero
    let sys := Aiur.Optimized.Depth.system cert.cfg cert.prepared.system
    let chips := Aiur.Tiling.Grouped.allChips cert.plan
    let _ ← stage "entry callable number" fun _ => idOf s.entry
    let _ ← stage "chips" fun _ => chips.length
    let _ ← stage "map claims" fun _ => sys.mapClaims.length
    let _ ← stage "not recursive" fun _ => !cert.cfg.recursive s.entry
    let _ ← stage "not a range name" fun _ => !cert.cfg.names.contains s.entry
    let _ ← stage "entry signature" fun _ =>
      match cert.compiled.system.findChip? s.entry with
      | some target => decide (Aiur.Circuit.Erasure.messageShape (entryMessageOf s.entry zero) =
          Aiur.Circuit.Erasure.signature target)
      | none => true
    let _ ← stage "shapedCheckFast" fun _ => shapedCheckFast sys chips idOf root (2 ^ 63)
    let _ ← stage "checkContext" fun _ =>
      match sys.checkContext (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root with
      | .ok () => true
      | .error _ => false
    let ok ← stage "rootChecksOfB" fun _ => rootChecksOfB cert s.widths idOf s.entryIndex
    let _ ← stage "retained names" fun _ => retainedLit.length
    let retained ← stage "retainedOkB" fun _ => retainedOkB retainedLit cert
    let inl := cert.specialized.inlineNames
    let exact ← stage "retained names are the retained functions" fun _ =>
      retainedLit == (cert.compiled.inlined.program.functions.map (·.name)).filter
        fun n => !inl.contains n
    unless retained do
      let missing := retainedLit.filter fun f =>
        inl.contains f || (cert.compiled.inlined.program.findFunction? f).isNone
      IO.println s!"not retained: {missing.length} {missing.take 40}"
    let pinned := key.toPinnedSystem.isSome
    return if ok && retained && exact && pinned then 0 else 1

open Ix.Cert.ProgramBridge in
/-- The names the certificate of `s` retains (functions of the inlined program not in
`inlineNames`), as a Lean list literal written to `out`, and the check that every function of
the specialized program is inlined or among them. -/
def retainedNamesMain (s : ProgramSpec) (defName out : String) : IO UInt32 := do
  match ← IO.lazyPure fun _ => buildExportedOf s.source s.entry MultiStark.functionGroups with
  | .error e => IO.eprintln s!"build failed: {e}"; return 1
  | .ok ⟨_, cert⟩ =>
    let inl := cert.specialized.inlineNames
    let names := (cert.compiled.inlined.program.functions.map (·.name)).filter
      fun n => !inl.contains n
    let lit := ",\n  ".intercalate (names.map fun n => reprStr n)
    IO.FS.writeFile out s!"def {defName} : List String := [\n  {lit}]\n"
    let symbols := (names.filter fun n => n.startsWith "$").length
    let covered := cert.specialized.program.functions.all fun f =>
      inl.contains f.name || names.contains f.name
    IO.println s!"{defName}: {names.length} names, {symbols} instance symbols, \
      {inl.length} inlined; every specialized function inlined or listed: {covered}"
    return if covered then 0 else 1

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def parseShrinkerPins (text : String) :
    Except String (List ((String × String × Nat × String) × String)) := do
  let mut out : List ((String × String × Nat × String) × String) := []
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if !line.startsWith "shrinker " then continue
    match line.splitOn " " with
    | ["shrinker", mode, profile, hopsStr, lowering, digest] =>
      unless mode == "stark" || mode == "stark-zk" do
        throw s!"malformed shrinker pin mode in `{line}`"
      unless profile == "balanced" || profile == "fast" || profile == "compact" ||
          profile == "balanced-lb5" || profile == "fast-lb5" || profile == "compact-lb5" do
        throw s!"malformed shrinker pin profile in `{line}`"
      let some hops := hopsStr.toNat?
        | throw s!"malformed shrinker pin hop count in `{line}`"
      unless isLowerHex64 digest do
        throw s!"malformed shrinker pin digest in `{line}`"
      let k := (mode, profile, hops, lowering)
      if out.any fun (k', _) => k' == k then
        throw s!"duplicate shrinker pin for {mode} {profile} {hops} {lowering}"
      out := out ++ [(k, digest)]
    | _ => throw s!"malformed shrinker pin line `{line}`"
  return out

open Ix.Cert.ProgramBridge in
/-- Evaluate all 6 shrinker pins (`stark`/`stark-zk` × `balanced`/`fast`/`compact`), checking
Lean-derived `shrinker_vk_digest` against `pinFile` AND evaluating `outerLinkChecksB` /
`outerZkLinkChecksB` (`IX-3`). -/
def shrinkerPinsMain (pinFile : String) : IO UInt32 := do
  let text ← IO.FS.readFile pinFile
  let shrinkerPins ← IO.ofExcept (parseShrinkerPins text)
  let mut failed := false
  let s := Ix.Cert.ProgramBridge.recursionSpec
  let tBuild ← IO.monoMsNow
  let built ← IO.ofExcept (← IO.lazyPure fun _ =>
    buildExportedOf s.source s.entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (← IO.lazyPure fun _ => s.source.exportExecution [s.entry])
  let bc := certBytecodeOf built.2 ex
  let idOf := callableIndexFast bc
  IO.println s!"shrinker buildExportedOf + exportExecution: {(← IO.monoMsNow) - tBuild} ms"
  (← IO.getStdout).flush
  for prof in Ix.Cert.ProgramBridge.OuterProfile.all do
    let fri := prof.fri
    let t0 ← IO.monoMsNow
    let keyT ← IO.ofExcept (← IO.lazyPure fun _ =>
      outerKeyOfCertOf fri built.2 ex s.entryIndex)
    let linkOkT := outerLinkChecksB fri bc idOf built.2.plan keyT
    let derivedT := hexBytes ⟨(CertiFri.P3.Wire.encDigest (outerShrinkerVkDigest keyT s.entryIndex)).toArray⟩
    let some pinnedT := shrinkerPins.lookup ("stark", prof.name, 1, "compiled-trace-v1")
      | IO.eprintln s!"{pinFile} pins no stark {prof.name} 1 compiled-trace-v1 shrinker key"; return 1
    let matchT := derivedT == pinnedT
    IO.println s!"shrinker stark {prof.name} 1 compiled-trace-v1: digest_match={matchT} \
      outerLinkChecksB={linkOkT} ({(← IO.monoMsNow) - t0} ms)"
    (← IO.getStdout).flush
    unless matchT && linkOkT do
      IO.eprintln s!"FAILED shrinker stark {prof.name}: derived={derivedT} pinned={pinnedT} outerLinkChecksB={linkOkT}"
      failed := true
    let t1 ← IO.monoMsNow
    let keyZ ← IO.ofExcept (← IO.lazyPure fun _ =>
      outerZkKeyOfCertOf fri built.2 ex s.entryIndex)
    let linkOkZ := outerZkLinkChecksB fri keyT keyZ
    let derivedZ := hexBytes ⟨(CertiFri.P3.Wire.encDigest (outerZkShrinkerVkDigest keyZ s.entryIndex)).toArray⟩
    let some pinnedZ := shrinkerPins.lookup ("stark-zk", prof.name, 1, "compiled-trace-v1")
      | IO.eprintln s!"{pinFile} pins no stark-zk {prof.name} 1 compiled-trace-v1 shrinker key"; return 1
    let matchZ := derivedZ == pinnedZ
    IO.println s!"shrinker stark-zk {prof.name} 1 compiled-trace-v1: digest_match={matchZ} \
      outerZkLinkChecksB={linkOkZ} ({(← IO.monoMsNow) - t1} ms)"
    (← IO.getStdout).flush
    unless matchZ && linkOkZ do
      IO.eprintln s!"FAILED shrinker stark-zk {prof.name}: derived={derivedZ} pinned={pinnedZ} outerZkLinkChecksB={linkOkZ}"
      failed := true
  return if failed then 1 else 0

private structure FixedAggrOpts where
  vkFile? : Option String := none
  keysFile? : Option String := none

private def parseFixedAggrOpts (acc : FixedAggrOpts) : List String → Except String FixedAggrOpts
  | [] => .ok acc
  | "--vk" :: path :: rest =>
    if acc.vkFile?.isSome then .error "duplicate --vk option"
    else if path.startsWith "--" then .error "missing path after --vk"
    else parseFixedAggrOpts { acc with vkFile? := some path } rest
  | "--keys" :: path :: rest =>
    if acc.keysFile?.isSome then .error "duplicate --keys option"
    else if path.startsWith "--" then .error "missing path after --keys"
    else parseFixedAggrOpts { acc with keysFile? := some path } rest
  | flag :: _ => .error s!"unexpected argument `{flag}`"

/-- Look up the unique `<prog> <64-hex-id> <64-hex-vk> <entry-nat>` entry in a pin file
(`tools/formal-aiur.keys`), checking any `parameters` line against `batchKeyParams` and
rejecting malformed, duplicate, or missing entries. -/
private def lookupProgramPin (text prog : String) : Except String (String × Nat) := do
  let expectedParams :=
    s!"parameters log_blowup {batchKeyParams.logBlowup} num_queries {batchKeyParams.numQueries}"
  let mut seenParams := false
  let mut found : Option (String × Nat) := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    if line == "parameters" || line.startsWith "parameters " then
      if seenParams then throw "duplicate parameters line"
      unless line == expectedParams do
        throw s!"the pins state `{line}`, not `{expectedParams}`"
      seenParams := true
      continue
    match line.splitOn " " with
    | p :: rest =>
      if p == prog then
        match rest with
        | [identity, keyDigest, entryStr] =>
          unless isLowerHex64 identity && isLowerHex64 keyDigest do
            throw s!"malformed {prog} pin line `{line}`"
          let some entryIdx := entryStr.toNat?
            | throw s!"malformed {prog} pin entry index in `{line}`"
          if found.isSome then throw s!"duplicate pin line for {prog}"
          found := some (keyDigest, entryIdx)
        | _ =>
          throw s!"malformed {prog} pin line `{line}` \
            (expected `{prog} <64-hex-id> <64-hex-vk> <entry-nat>`)"
    | [] => pure ()
  match found with
  | some v => return v
  | none => throw s!"pin file pins no {prog} key"

private def readFixedAggrPins (keysPath ixvmProg aggrProg : String) :
    IO (Option ((String × Nat) × (String × Nat))) := do
  let text ← IO.FS.readFile keysPath
  let parsed : Except String ((String × Nat) × (String × Nat)) := do
    let ixvmPin ← lookupProgramPin text ixvmProg
    let aggrPin ← lookupProgramPin text aggrProg
    return (ixvmPin, aggrPin)
  match parsed with
  | .ok pair => return some pair
  | .error e =>
    IO.eprintln s!"FAILED: {keysPath}: {e}"
    return none

private def timedExcept {α : Type} (name : String) (act : Unit → Except String α) :
    IO (Option α) := do
  let t0 ← IO.monoMsNow
  match ← IO.lazyPure act with
  | .ok v =>
    IO.println s!"{name}: {(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
    return some v
  | .error e =>
    IO.eprintln s!"{name} failed: {e}"
    return none

/-- Compile an already-inlined specialized program with `Aiur.Trace.compileParallelChecked`
(matching `compileAggregateWithIxvmKeyPackage` and avoiding redundant table re-typechecking),
lifting its `ArtifactValid` proof via `Aiur.Trace.compileParallelChecked_eq`. -/
private def compileFixedArtifact
    {source : Aiur.Generic.Source Ix.Cert.MultiStark.Fp} {entry : String}
    (specialized : Aiur.Generic.Specialized source [entry])
    (inlined : Aiur.Inlining.Prepared specialized.program specialized.inlineNames [entry]) :
    Except String (Aiur.Optimized.GenericArtifact specialized) :=
  let cfg : Aiur.Optimized.Config := {}
  match hArt : Aiur.Trace.compileParallelChecked inlined.program inlined.valid.1 [entry] cfg with
  | .error e => .error e
  | .ok artifact =>
    have hCompile : Aiur.Optimized.compile inlined.program [entry] cfg = .ok artifact :=
      (Aiur.Trace.compileParallelChecked_eq inlined.program inlined.valid.1 [entry] cfg).symm.trans
        hArt
    .ok ⟨inlined, artifact, cfg, Aiur.Optimized.compile_valid hCompile⟩

open Ix.Cert.ProgramBridge in
/-- Build the fixed-`IxVM`-VK aggregation program (`aggregation-c` or `aggregation-a`) for
`ixvmVkPath`, validate admissibility of the input key and the derived key checks
(`toPinnedSystem.isSome`, `Pinned.keyOk`, `!Pinned.keyHasUnsegmentedRom`,
`FixedTables.programKeyBoundsOk`, 18-word `KeyBounds.claimLenOk`, and
`Profile.keyChecksPinnedImported` against the compiled fixed trace `T`), evaluate
`rootChecksOfB` at widths `[8, 8]` and `aggrEntryIndex`, and optionally compare against `--vk`
(byte-equal) and `--keys` (`ixvm-*` and `aggregation-*` BLAKE3 pins). -/
private def fixedAggrMain (aggrProg ixvmProg ixvmVkPath : String) (opts : FixedAggrOpts) :
    IO UInt32 := do
  let mut pins? : Option ((String × Nat) × (String × Nat)) := none
  if let some keysPath := opts.keysFile? then
    let some pair ← readFixedAggrPins keysPath ixvmProg aggrProg | return 1
    pins? := some pair
  let mut expectedVk? : Option (String × ByteArray) := none
  if let some vkPath := opts.vkFile? then
    let vkBytes ← IO.FS.readBinFile vkPath
    expectedVk? := some (vkPath, vkBytes)
  let ixvmVkBytes ← IO.FS.readBinFile ixvmVkPath
  let ixvmDigest := hexBytes (Address.blake3Pure ixvmVkBytes).hash
  IO.println s!"{ixvmProg} input key ({ixvmVkPath}): {ixvmVkBytes.size} bytes, blake3 {ixvmDigest}"
  let mut ixvmPinOk := true
  if let some ((pinnedIxvm, _), _) := pins? then
    ixvmPinOk := ixvmDigest == pinnedIxvm
    IO.println s!"{ixvmProg} pin match = {ixvmPinOk} (derived={ixvmDigest}, pinned={pinnedIxvm})"
    unless ixvmPinOk do
      IO.eprintln s!"FAILED: {ixvmProg} input key BLAKE3 {ixvmDigest} \
        does not match pinned {pinnedIxvm}"
  (← IO.getStdout).flush
  let ixvmKey? ← IO.lazyPure fun _ => CertiFri.P3.Wire.decodeKey ixvmVkBytes
  let some ixvmKey := ixvmKey?
    | IO.eprintln s!"FAILED: {ixvmProg} input key failed CertiFri.P3.Wire.decodeKey"; return 1
  let ixvmKeyOk ← stage s!"{ixvmProg} keyOk" fun _ => Ix.Cert.MultiStark.Pinned.keyOk ixvmKey
  let ixvmNoUnseg ← stage s!"{ixvmProg} !keyHasUnsegmentedRom" fun _ =>
    !Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom ixvmKey
  unless ixvmPinOk && ixvmKeyOk && ixvmNoUnseg do
    IO.eprintln s!"FAILED: {ixvmProg} input key rejected (pin={ixvmPinOk}, \
      keyOk={ixvmKeyOk}, !keyHasUnsegmentedRom={ixvmNoUnseg})"
    return 1
  let entry := aggrEntry
  let widths : List Nat := [8, 8]
  let groups := MultiStark.FixedIxvmKey.fixedIxvmFunctionGroups
  let some program ← timedExcept "aggregateProgramWithIxvmKeyPure"
      (fun _ => MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure ixvmVkBytes)
    | return 1
  let some prepared ← timedExcept "prepareWithKey"
      (fun _ => Aiur.Modules.prepareWithKey ZMod.val program [entry])
    | return 1
  unless prepared.entries == [entry] do
    IO.eprintln s!"FAILED: entry {entry} resolved to {prepared.entries}"
    return 1
  let source : Aiur.Generic.Source Ix.Cert.MultiStark.Fp := prepared.environment.source
  let some specialized ← timedExcept "specializeWithKey"
      (fun _ => Aiur.Generic.specializeWithKey ZMod.val source [entry])
    | return 1
  let some inlined ← timedExcept "prepareChecked"
      (fun _ => Aiur.Inlining.prepareChecked specialized.program specialized.valid.1
        specialized.inlineNames [entry])
    | return 1
  let some ex ← timedExcept "exportExecutionFromInlined"
      (fun _ => prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
    | return 1
  let some compiled ← timedExcept "compileParallelChecked"
      (fun _ => compileFixedArtifact specialized inlined)
    | return 1
  let some built ← timedExcept "buildFromCompiled"
      (fun _ => buildFromCompiled specialized compiled groups ex)
    | return 1
  let cert := built.2
  let some key ← timedExcept "formalKeyOfCertOf"
      (fun _ => formalKeyOfCertOf cert ex aggrEntryIndex)
    | return 1
  let bytes := CertiFri.P3.Wire.encodeKey key
  let derivedDigest := hexBytes (Address.blake3Pure bytes).hash
  IO.println s!"{aggrProg} key: {bytes.size} bytes, circuits {key.circuits.size}, \
    blake3 {derivedDigest}"
  (← IO.getStdout).flush
  let bc := certBytecodeOf cert ex
  let vkBytes := match expectedVk? with
    | some (_, expectedBytes) => expectedBytes
    | none => bytes
  let tPin ← IO.monoMsNow
  let pinnedSys? ← IO.lazyPure fun _ => key.toPinnedSystem
  let pinned := pinnedSys?.isSome
  IO.println s!"key.toPinnedSystem.isSome = {pinned}"
  IO.println s!"key.toPinnedSystem.isSome: {(← IO.monoMsNow) - tPin} ms"
  (← IO.getStdout).flush
  let derivedKeyOk ← stage s!"{aggrProg} keyOk" fun _ => Ix.Cert.MultiStark.Pinned.keyOk key
  let derivedNoUnseg ← stage s!"{aggrProg} !keyHasUnsegmentedRom" fun _ =>
    !Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key
  let boundsOk ← stage s!"{aggrProg} programKeyBoundsOk" fun _ =>
    Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vkBytes
  let claimLenOk ← stage s!"{aggrProg} claimLenOk" fun _ =>
    Ix.Cert.MultiStark.KeyBounds.claimLenOk key
      Ix.Cert.MultiStark.ConsumerKeyCheck.aggregationClaimLength
  let importedOk ← stage s!"{aggrProg} keyChecksPinnedImported" fun _ =>
    match pinnedSys? with
    | some pinnedSys =>
      let T := Ix.Cert.MultiStark.FixedTables.fixedTrace pinnedSys
        (fixedSourceOf ZMod.val bc).fixedTables
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedImported
        .binary vkBytes T false true
    | none => false
  if pinnedSys?.isNone then
    IO.eprintln s!"FAILED: {aggrProg} key has no pinned system; \
      cannot construct fixed trace T for keyChecksPinnedImported"
  let idOf := callableIndexFast bc
  let zero := zeroPub widths
  let root := rootMessageOf cert zero
  let sys := Aiur.Optimized.Depth.system cert.cfg cert.prepared.system
  let chips := Aiur.Tiling.Grouped.allChips cert.plan
  let _ ← stage "entry callable number" fun _ => idOf entry
  let _ ← stage "chips" fun _ => chips.length
  let _ ← stage "map claims" fun _ => sys.mapClaims.length
  let _ ← stage "not recursive" fun _ => !cert.cfg.recursive entry
  let _ ← stage "not a range name" fun _ => !cert.cfg.names.contains entry
  let _ ← stage "entry signature" fun _ =>
    match cert.compiled.system.findChip? entry with
    | some target => decide (Aiur.Circuit.Erasure.messageShape (entryMessageOf entry zero) =
        Aiur.Circuit.Erasure.signature target)
    | none => true
  let _ ← stage "shapedCheckFast" fun _ => shapedCheckFast sys chips idOf root (2 ^ 63)
  let _ ← stage "checkContext" fun _ =>
    match sys.checkContext (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root with
    | .ok () => true
    | .error _ => false
  let rootOk ← stage "rootChecksOfB" fun _ => rootChecksOfB cert widths idOf aggrEntryIndex
  let inl := cert.specialized.inlineNames
  let retainedNames := (cert.compiled.inlined.program.functions.map (·.name)).filter
    fun n => !inl.contains n
  let _ ← stage "retained functions (count only)" fun _ => retainedNames.length
  IO.println s!"inlined functions = {inl.length} \
    (not compared against retainedNamesAggr; fixed-IxVM-VK aggregation changes retained functions)"
  let mut vkMatch := true
  if let some (vkPath, expectedBytes) := expectedVk? then
    let fileDigest := hexBytes (Address.blake3Pure expectedBytes).hash
    let eqBytes := bytes == expectedBytes
    IO.println s!"--vk ({vkPath}): {expectedBytes.size} bytes, blake3 {fileDigest}, \
      byte_equal={eqBytes}"
    unless eqBytes do
      IO.eprintln s!"FAILED: derived {aggrProg} key ({bytes.size} bytes, \
        blake3 {derivedDigest}) does not match --vk {vkPath} \
        ({expectedBytes.size} bytes, blake3 {fileDigest})"
    vkMatch := eqBytes
  let mut keysAggrMatch := true
  if let some (_, (pinnedAggr, pinnedEntry)) := pins? then
    let digestOk := derivedDigest == pinnedAggr
    let entryOk := aggrEntryIndex == pinnedEntry
    IO.println s!"{aggrProg} pin match: digest_match={digestOk} \
      (derived={derivedDigest}, pinned={pinnedAggr}), \
      entry_match={entryOk} (derived={aggrEntryIndex}, pinned={pinnedEntry})"
    unless digestOk && entryOk do
      IO.eprintln s!"FAILED: {aggrProg} key does not match pin file \
        (digest_match={digestOk}, entry_match={entryOk})"
    keysAggrMatch := digestOk && entryOk
  (← IO.getStdout).flush
  let allOk := rootOk && pinned && derivedKeyOk && derivedNoUnseg && boundsOk && claimLenOk &&
    importedOk && vkMatch && keysAggrMatch
  unless allOk do
    IO.eprintln s!"FAILED: {aggrProg} root-checks (rootChecksOfB={rootOk}, \
      toPinnedSystem={pinned}, keyOk={derivedKeyOk}, !keyHasUnsegmentedRom={derivedNoUnseg}, \
      programKeyBoundsOk={boundsOk}, claimLenOk={claimLenOk}, \
      keyChecksPinnedImported={importedOk}, vk_match={vkMatch}, pin_match={keysAggrMatch})"
  return if allOk then 0 else 1

private def rootChecksUsage : String :=
  "usage: root-checks [ixvm | aggregation | verifier | \
    (aggregation-c | aggregation-a) <ixvm-vk.bin> [--vk <aggr.vk.bin>] [--keys <pin-file>] | \
    shrinker-pins <pin-file> | retained-names (aggregation | verifier) <out>]"

private def runFixedAggrCli (aggrProg ixvmProg ixvmVkPath : String) (rest : List String) :
    IO UInt32 := do
  if ixvmVkPath.startsWith "--" then
    IO.eprintln s!"{aggrProg}: missing <ixvm-vk.bin> path (got `{ixvmVkPath}`)"
    IO.eprintln rootChecksUsage
    return 2
  match parseFixedAggrOpts {} rest with
  | .error e =>
    IO.eprintln s!"{aggrProg}: {e}"
    IO.eprintln rootChecksUsage
    return 2
  | .ok opts => fixedAggrMain aggrProg ixvmProg ixvmVkPath opts

def main (args : List String) : IO UInt32 :=
  match args with
  | ["retained-names", "aggregation", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.aggrSpec "retainedNamesAggr" out
  | ["retained-names", "verifier", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.recursionSpec "retainedNamesRec" out
  | ["shrinker-pins", pinFile] =>
    shrinkerPinsMain pinFile
  | "aggregation-c" :: ixvmVkPath :: rest =>
    runFixedAggrCli "aggregation-c" "ixvm-c" ixvmVkPath rest
  | "aggregation-a" :: ixvmVkPath :: rest =>
    runFixedAggrCli "aggregation-a" "ixvm-a" ixvmVkPath rest
  | [] | ["ixvm"] => ixvmMain
  | ["aggregation"] =>
    programMain Ix.Cert.ProgramBridge.aggrSpec Ix.Cert.ProgramBridge.retainedNamesAggr
  | ["verifier"] =>
    programMain Ix.Cert.ProgramBridge.recursionSpec Ix.Cert.ProgramBridge.retainedNamesRec
  | _ => do
    IO.eprintln rootChecksUsage
    return 2

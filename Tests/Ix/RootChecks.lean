import Ix.Cert.IxVMBridge.RootCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.Retained
import Ix.Cert.ProgramBridge.OuterLinkCheck
import Ix.Cert.ProgramBridge.OuterZkLink
import Ix.Address.Pure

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

All use the callable numbering `callableIndexFast`, the same function as `callableIndexOf`
(`callableIndexFast_eq`). Each conjunct is evaluated and timed separately before the whole
check. Exits with status 1 when a check fails.

```
lake exe root-checks [ixvm | aggregation | verifier] [--pin-file <pin-file>]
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

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Extract the pinned verifying-key BLAKE3 digest (column 3) for `program` from
`tools/formal-aiur.keys` (`<program> <art_digest> <vk_digest> [<entry>]`). -/
private def parseProgramPin (text : String) (program : String) : Except String String := do
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let cols := line.splitOn " "
    if cols.head? != some program then continue
    let vk ← match cols with
      | [_, art, vk] =>
        unless isLowerHex64 art && isLowerHex64 vk do
          throw s!"malformed pin line `{line}`"
        pure vk
      | [_, art, vk, entry] =>
        unless isLowerHex64 art && isLowerHex64 vk && entry.toNat?.isSome do
          throw s!"malformed pin line `{line}`"
        pure vk
      | _ => throw s!"malformed pin line `{line}`"
    if found.isSome then
      throw s!"{program} is pinned twice"
    found := some vk
  match found with
  | some vk => return vk
  | none => throw s!"pin file pins no `{program}` key"

private def checkPinnedDigest (pinFile program derived : String) : IO Bool := do
  let text ← IO.FS.readFile pinFile
  match parseProgramPin text program with
  | .error e =>
    IO.eprintln s!"{pinFile}: {e}"
    return false
  | .ok pinned =>
    if derived == pinned then
      IO.println s!"{program}: the certificate key is the pinned key {pinned}"
      (← IO.getStdout).flush
      return true
    else
      IO.eprintln s!"{program}: the certificate key {derived} is not the pinned key {pinned}"
      return false

def ixvmMain (pinFile? : Option String := none) : IO UInt32 := do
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
      let pinOk ← match pinFile? with
        | none => pure true
        | some pinFile => do
          let tKey ← IO.monoMsNow
          match ← IO.lazyPure fun _ => formalKeyOfCert cert ex with
          | .error e =>
            IO.eprintln s!"formalKeyOfCert failed: {e}"
            pure false
          | .ok key =>
            let bytes := CertiFri.P3.Wire.encodeKey key
            let derived := hexBytes (Address.blake3Pure bytes).hash
            IO.println s!"key: {bytes.size} bytes, blake3 {derived} ({(← IO.monoMsNow) - tKey} ms)"
            IO.println s!"key.toPinnedSystem.isSome = {key.toPinnedSystem.isSome}"
            (← IO.getStdout).flush
            let matched ← checkPinnedDigest pinFile "ixvm-a" derived
            pure (matched && key.toPinnedSystem.isSome)
      return if ok && pinOk then 0 else 1

open Ix.Cert.ProgramBridge in
def programMain (s : ProgramSpec) (retainedLit : List String) (programName : String)
    (pinFile? : Option String := none) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let bc ← IO.lazyPure fun _ => s.build
  match bc with
  | .error e => IO.eprintln s!"build failed: {e}"; return 1
  | .ok (⟨_, cert⟩, ex, _, key) =>
    let t1 ← IO.monoMsNow
    IO.println s!"buildExportedOf, exportExecution, formalKeyOfCertOf: {t1 - t0} ms"
    let bytes := CertiFri.P3.Wire.encodeKey key
    let derived := hexBytes (Address.blake3Pure bytes).hash
    IO.println s!"key: {bytes.size} bytes, blake3 {derived}"
    IO.println s!"key.toPinnedSystem.isSome = {key.toPinnedSystem.isSome}"
    (← IO.getStdout).flush
    let pinOk ← match pinFile? with
      | none => pure true
      | some pinFile => checkPinnedDigest pinFile programName derived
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
    return if ok && retained && exact && pinned && pinOk then 0 else 1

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
`outerZkLinkChecksB` (`IX-3`). Profile/mode checks run concurrently with deterministic output. -/
def shrinkerPinsMain (pinFile : String) : IO UInt32 := do
  let text ← IO.FS.readFile pinFile
  let shrinkerPins ← IO.ofExcept (parseShrinkerPins text)
  let mut jobs : Array (Ix.Cert.ProgramBridge.OuterProfile × String × String) := #[]
  for prof in Ix.Cert.ProgramBridge.OuterProfile.all do
    let some pinnedT := shrinkerPins.lookup ("stark", prof.name, 1, "compiled-trace-v1")
      | IO.eprintln s!"{pinFile} pins no stark {prof.name} 1 compiled-trace-v1 shrinker key"; return 1
    let some pinnedZ := shrinkerPins.lookup ("stark-zk", prof.name, 1, "compiled-trace-v1")
      | IO.eprintln s!"{pinFile} pins no stark-zk {prof.name} 1 compiled-trace-v1 shrinker key"; return 1
    jobs := jobs.push (prof, pinnedT, pinnedZ)
  let s := Ix.Cert.ProgramBridge.recursionSpec
  let tBuild ← IO.monoMsNow
  let built ← IO.ofExcept (← IO.lazyPure fun _ =>
    buildExportedOf s.source s.entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (← IO.lazyPure fun _ => s.source.exportExecution [s.entry])
  let bc := certBytecodeOf built.2 ex
  let idOf := callableIndexFast bc
  IO.println s!"shrinker buildExportedOf + exportExecution: {(← IO.monoMsNow) - tBuild} ms"
  (← IO.getStdout).flush
  -- Spawn `stark` and `stark-zk` key derivations concurrently across all profiles;
  -- each `stark-zk` task awaits its profile's `stark` key only for `outerZkLinkChecksB`.
  let mut tasks := #[]
  for (prof, pinnedT, pinnedZ) in jobs do
    let fri := prof.fri
    let tStark ← IO.asTask (prio := .dedicated) do
      let t0 ← IO.monoMsNow
      let keyT ← IO.ofExcept (outerKeyOfCertOf fri built.2 ex s.entryIndex)
      let linkOkT := outerLinkChecksB fri bc idOf built.2.plan keyT
      let derivedT := hexBytes ⟨(CertiFri.P3.Wire.encDigest (outerShrinkerVkDigest keyT s.entryIndex)).toArray⟩
      let matchT := derivedT == pinnedT
      let dt := (← IO.monoMsNow) - t0
      let outLine := s!"shrinker stark {prof.name} 1 compiled-trace-v1: digest_match={matchT} \
        outerLinkChecksB={linkOkT} ({dt} ms)"
      let errLine? := if matchT && linkOkT then none
        else some s!"FAILED shrinker stark {prof.name}: derived={derivedT} pinned={pinnedT} outerLinkChecksB={linkOkT}"
      return (keyT, outLine, errLine?)
    let tZk ← IO.asTask (prio := .dedicated) do
      let t1 ← IO.monoMsNow
      let keyZ ← IO.ofExcept (outerZkKeyOfCertOf fri built.2 ex s.entryIndex)
      let (keyT, _, _) ← match tStark.get with
        | .ok v => pure v
        | .error e => throw e
      let linkOkZ := outerZkLinkChecksB fri keyT keyZ
      let derivedZ := hexBytes ⟨(CertiFri.P3.Wire.encDigest (outerZkShrinkerVkDigest keyZ s.entryIndex)).toArray⟩
      let matchZ := derivedZ == pinnedZ
      let dt := (← IO.monoMsNow) - t1
      let outLine := s!"shrinker stark-zk {prof.name} 1 compiled-trace-v1: digest_match={matchZ} \
        outerZkLinkChecksB={linkOkZ} ({dt} ms)"
      let errLine? := if matchZ && linkOkZ then none
        else some s!"FAILED shrinker stark-zk {prof.name}: derived={derivedZ} pinned={pinnedZ} outerZkLinkChecksB={linkOkZ}"
      return (outLine, errLine?)
    tasks := tasks.push (tStark, tZk)
  let mut failed := false
  for (tStark, tZk) in tasks do
    let (_, outT, errT?) ← match tStark.get with
      | .ok v => pure v
      | .error e => throw e
    IO.println outT
    (← IO.getStdout).flush
    if let some errT := errT? then
      IO.eprintln errT
      failed := true
    let (outZ, errZ?) ← match tZk.get with
      | .ok v => pure v
      | .error e => throw e
    IO.println outZ
    (← IO.getStdout).flush
    if let some errZ := errZ? then
      IO.eprintln errZ
      failed := true
  return if failed then 1 else 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["retained-names", "aggregation", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.aggrSpec "retainedNamesAggr" out
  | ["retained-names", "verifier", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.recursionSpec "retainedNamesRec" out
  | ["shrinker-pins", pinFile] =>
    shrinkerPinsMain pinFile
  | [] | ["ixvm"] => ixvmMain none
  | ["--pin-file", pinFile] | ["ixvm", "--pin-file", pinFile] =>
    ixvmMain (some pinFile)
  | ["aggregation"] =>
    programMain Ix.Cert.ProgramBridge.aggrSpec Ix.Cert.ProgramBridge.retainedNamesAggr "aggregation" none
  | ["aggregation", "--pin-file", pinFile] =>
    programMain Ix.Cert.ProgramBridge.aggrSpec Ix.Cert.ProgramBridge.retainedNamesAggr "aggregation" (some pinFile)
  | ["verifier"] =>
    programMain Ix.Cert.ProgramBridge.recursionSpec Ix.Cert.ProgramBridge.retainedNamesRec "verifier" none
  | ["verifier", "--pin-file", pinFile] =>
    programMain Ix.Cert.ProgramBridge.recursionSpec Ix.Cert.ProgramBridge.retainedNamesRec "verifier" (some pinFile)
  | _ => do
    IO.eprintln "usage: root-checks [ixvm [--pin-file <pin-file>] | \
      aggregation [--pin-file <pin-file>] | verifier [--pin-file <pin-file>] | \
      shrinker-pins <pin-file> | retained-names (aggregation | verifier) <out>]"
    return 2

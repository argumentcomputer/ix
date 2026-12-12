import Ix.Cert.IxVMBridge.RootCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.Retained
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
lake exe root-checks [ixvm | aggregation | verifier]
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

def main (args : List String) : IO UInt32 :=
  match args with
  | ["retained-names", "aggregation", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.aggrSpec "retainedNamesAggr" out
  | ["retained-names", "verifier", out] =>
    retainedNamesMain Ix.Cert.ProgramBridge.recursionSpec "retainedNamesRec" out
  | [] | ["ixvm"] => ixvmMain
  | ["aggregation"] =>
    programMain Ix.Cert.ProgramBridge.aggrSpec Ix.Cert.ProgramBridge.retainedNamesAggr
  | ["verifier"] =>
    programMain Ix.Cert.ProgramBridge.recursionSpec Ix.Cert.ProgramBridge.retainedNamesRec
  | _ => do
    IO.eprintln "usage: root-checks [ixvm | aggregation | verifier | \
      retained-names (aggregation | verifier) <out>]"
    return 2

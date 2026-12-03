import Ix.Cert.IxVMBridge.RootCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Address.Pure

/-! # The root-message checks of the certified programs (`root-checks`)

`root-checks` (or `root-checks ixvm`) builds the certified compilation of `IxVM.source` the IxVM
key is computed from (`FormalKey.buildExported`), exports its execution, and evaluates the
root-message checks `Ix.Cert.IxVMBridge.rootChecksB` at the entry index, the runnable hypothesis
of `Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks`.

`root-checks aggregation` and `root-checks verifier` build the certified compilation of the
aggregation program or of the recursive verifier (`ProgramSpec.build`: `buildExportedOf`, the
execution export, `formalKeyOfCertOf` at the pinned entry index) and evaluate
`Ix.Cert.ProgramBridge.rootChecksOfB` at the entry index, the runnable hypotheses of
`aggrLink_formalKey_of_checks` and `recursionLink_formalKey_of_checks`; they print the BLAKE3
digest of the key's bytes and whether the key has a pinned system.

All use the callable numbering `callableIndexFast`, the same function as `callableIndexOf`
(`callableIndexFast_eq`). Each conjunct is evaluated and timed separately before the whole
check. Exits with status 1 when a check fails.

```
lake exe root-checks [ixvm | aggregation | verifier]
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
  match buildExported IxVM.functionGroups with
  | .error e => IO.eprintln s!"buildExported failed: {e}"; return 1
  | .ok ⟨_, cert⟩ =>
    let t1 ← IO.monoMsNow
    IO.println s!"buildExported: {t1 - t0} ms"
    (← IO.getStdout).flush
    match IxVM.source.exportExecution [IxVM.entry] with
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
      let _ ← stage "not recursive" fun _ => !cert.cfg.recursive IxVM.entry
      let _ ← stage "not a range name" fun _ => !cert.cfg.names.contains IxVM.entry
      let _ ← stage "entry signature" fun _ =>
        match cert.compiled.system.findChip? IxVM.entry with
        | some target => decide (Aiur.Circuit.Erasure.messageShape (entryMessage zeroDigest) =
            Aiur.Circuit.Erasure.signature target)
        | none => true
      let _ ← stage "shapedCheckFast" fun _ => shapedCheckFast sys chips idOf root (2 ^ 63)
      let _ ← stage "checkContext" fun _ =>
        match sys.checkContext (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root with
        | .ok () => true
        | .error _ => false
      let _ ← stage "entry index" fun _ => idOf IxVM.entry == entryIndex
      let ok ← stage "rootChecksB" fun _ =>
        rootChecksB cert (callableIndexFast (certBytecode cert ex)) entryIndex
      return if ok then 0 else 1

open Ix.Cert.ProgramBridge in
def programMain (s : ProgramSpec) : IO UInt32 := do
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
    let _ ← stage "retained names" fun _ => s.retained.length
    let retained ← stage "retainedOkB" fun _ => retainedOkB s.retained cert
    unless retained do
      let inl := s.retained.filter fun f => cert.specialized.inlineNames.contains f
      let missing := s.retained.filter fun f =>
        (cert.compiled.inlined.program.findFunction? f).isNone
      IO.println s!"inlined: {inl.length} {inl.take 20}"
      IO.println s!"not in the inlined program: {missing.length} {missing.take 40}"
      for f in missing do
        let inst := (cert.compiled.inlined.program.functions.map (·.name)).filter fun n =>
          (n.splitOn f).length > 1
        let spec := (cert.specialized.program.functions.map (·.name)).filter fun n =>
          (n.splitOn f).length > 1
        IO.println s!"  {f}: inlined program {inst.take 4}, specialized {spec.take 4}"
    let pinned := key.toPinnedSystem.isSome
    return if ok && retained && pinned then 0 else 1

def main (args : List String) : IO UInt32 :=
  match args with
  | [] | ["ixvm"] => ixvmMain
  | ["aggregation"] => programMain Ix.Cert.ProgramBridge.aggrSpec
  | ["verifier"] => programMain Ix.Cert.ProgramBridge.recursionSpec
  | _ => do
    IO.eprintln "usage: root-checks [ixvm | aggregation | verifier]"
    return 2

import Ix.Cert.IxVMBridge.RootCheck

/-! # The root-message checks of the IxVM program (`root-checks`)

Builds the certified compilation of `IxVM.source` the IxVM key is computed from
(`FormalKey.buildExported`), exports its execution, and evaluates the root-message checks
`Ix.Cert.IxVMBridge.rootChecksB` at the entry index, the runnable hypothesis of
`Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks`, with the callable numbering
`callableIndexFast`, the same function as `callableIndexOf` (`callableIndexFast_eq`). Each
conjunct is evaluated and timed separately before the whole check. Exits with status 1 when a
check fails.

```
lake env lean --run Tests/Ix/RootChecks.lean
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

def main : IO UInt32 := do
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

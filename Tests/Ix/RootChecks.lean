import Ix.Cert.IxVMBridge.RootCheck

/-! # The root-message checks of the IxVM program (`root-checks`)

Builds the certified compilation of `IxVM.source` the IxVM key is computed from
(`FormalKey.buildExported`), exports its execution, and evaluates the root-message checks
`Ix.Cert.IxVMBridge.rootChecksB` at the entry index, the runnable hypothesis of
`Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks`, with the callable numbering `callableIndexFast`, the
same function as `callableIndexOf` (`callableIndexFast_eq`). Exits with status 1 when a check fails.

```
lake env lean --run Tests/Ix/RootChecks.lean
```
-/

open Ix.Cert.MultiStark.FormalKey Ix.Cert.IxVMBridge

def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match buildExported IxVM.functionGroups with
  | .error e => IO.eprintln s!"buildExported failed: {e}"; return 1
  | .ok ⟨_, cert⟩ =>
    let t1 ← IO.monoMsNow
    IO.println s!"buildExported {t1 - t0} ms"
    (← IO.getStdout).flush
    match IxVM.source.exportExecution [IxVM.entry] with
    | .error e => IO.eprintln s!"exportExecution failed: {e}"; return 1
    | .ok ex =>
      let t2 ← IO.monoMsNow
      IO.println s!"exportExecution {t2 - t1} ms"
      (← IO.getStdout).flush
      let idOf := callableIndexFast (certBytecode cert ex)
      let root := rootMessage cert zeroDigest
      let sys := Aiur.Optimized.Depth.system cert.cfg cert.prepared.system
      let ta ← IO.monoMsNow
      let shaped := Aiur.Tiling.Bridge.Shaped.check sys (Aiur.Tiling.Grouped.allChips cert.plan) idOf
        root (2 ^ 63)
      IO.println s!"Shaped.check = {shaped}"
      let tb ← IO.monoMsNow
      IO.println s!"Shaped.check {tb - ta} ms"
      (← IO.getStdout).flush
      let ctx := match sys.checkContext (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root with
        | .ok () => true
        | .error _ => false
      IO.println s!"checkContext = {ctx}"
      let tc ← IO.monoMsNow
      IO.println s!"checkContext {tc - tb} ms"
      (← IO.getStdout).flush
      let t2 ← IO.monoMsNow
      let ok := rootChecksB cert (callableIndexFast (certBytecode cert ex)) entryIndex
      let t3 ← IO.monoMsNow
      IO.println s!"rootChecksB = {ok}"
      IO.println s!"rootChecksB {t3 - t2} ms"
      return if ok then 0 else 1

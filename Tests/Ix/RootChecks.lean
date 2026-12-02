import Ix.Cert.IxVMBridge.RootCheck

/-! # The root-message checks of the IxVM program (`root-checks`)

Builds the certified compilation of `IxVM.source` the IxVM key is computed from
(`FormalKey.buildExported`), exports its execution, and evaluates the root-message checks
`Ix.Cert.IxVMBridge.rootChecksB` at the entry index, the runnable hypothesis of
`Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks`. Exits with status 1 when a check fails.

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
    match IxVM.source.exportExecution [IxVM.entry] with
    | .error e => IO.eprintln s!"exportExecution failed: {e}"; return 1
    | .ok ex =>
      let t2 ← IO.monoMsNow
      let ok := rootChecksB cert (callableIndexOf (certBytecode cert ex)) entryIndex
      let t3 ← IO.monoMsNow
      IO.println s!"rootChecksB = {ok}"
      IO.println s!"buildExported {t1 - t0} ms, exportExecution {t2 - t1} ms, rootChecksB {t3 - t2} ms"
      return if ok then 0 else 1

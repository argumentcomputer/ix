import IxCC.Incremental.PerFunc
import IxCC.Backend
import IxCC.Recheck.OptReplayCore
import IxCC.Cfg.Rc.Public

/-!
# Incremental Compilation Driver (`IxCC.Incremental.Driver`)

High-level producer-side entry points combining content-addressed per-function
`Lir.Opt` caching and per-function back-end caching (`Select` + `Alloc` + `Stacking`)
with deterministic final `Backend.lay` / `Backend.emit` / `Backend.finish`:

- `compileLirCached`: standalone cached `Lir.Program → Backend.Artifact × CacheStats`,
  100% bit-for-bit identical to `Backend.compileOpt` (when `opt = true`) or `Backend.compile`
  (when `opt = false`).
- `finishLoweredCached`: cached back half of `Recheck.NatCells.produceObject`, 100%
  bit-for-bit identical to uncached `NatCells.produceObject` across cold, warm 100%-hit,
  and 1-function-edited incremental rebuilds.

**Security invariant:** Strictly an untrusted producer accelerator. Never imported or
invoked by `Recheck.run`, `RcReplay.run*`, `Exe.Cert.verify*`, or `ixcc verify-exe`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Driver

open IxCC.Incremental.Key
open IxCC.Incremental.Store
open IxCC.Incremental.PerFunc

/-- Map a `BackendFuncError` to `Backend.Error`. -/
def backendErrorOfFunc : BackendFuncError → Backend.Error
  | .select e => .select s!"{e.form}: {e.reason}"
  | .alloc msg => .alloc msg

/-- Map a `BackendFuncError` to `Recheck.Err`. -/
def recheckErrOfFunc : BackendFuncError → Recheck.Err
  | .select e => Recheck.Err.ofSelect e
  | .alloc msg => { stage := .alloc, code := "alloc.fallback", message := msg }

/-- Standalone cached compilation of `p : Lir.Program` to an ELF64 `.o` (`Backend.Artifact`),
100% bit-for-bit identical to `Backend.compileOpt p bcfg` (when `opt = true`) or
`Backend.compile p bcfg` (when `opt = false`). -/
def compileLirCached (store? : Option CacheConfig) (p : Lir.Program) (bcfg : Backend.Config)
    (opt : Bool := true) (workers : Nat := 1) (deny : Lir.Opt.CopyDeny := .leaf)
    (natCells : Bool := true) (packedExports : Bool := false)
    (copyGate : Own.Plain.CopyGate.Gate := .leaf)
    (passParams : PassParams := {}) :
    IO (Except Backend.Error (Backend.Artifact × CacheStats)) := do
  let tTotal0 ← IO.monoMsNow
  let preparedStore? ← match store? with
    | none => pure none
    | some cfg => some <$> prepareCache cfg
  let flags : CompileFlags :=
    { isa := bcfg.isa
      opt
      allowRbp := bcfg.env.allowRbp
      packedExports
      natCells
      relaxShort := bcfg.layoutOpts.relaxShort
      alignLoops := bcfg.layoutOpts.alignLoops
      externsEnabled := false
      copyGateHash := copyGateHash copyGate
      denyHash := copyDenyHash deny
      passParams }
  let (optLir, lirSt) ←
    if opt then
      runLirOptCached preparedStore? flags workers p deny
    else
      pure (p, ({} : StageStats))
  match ← runBackendPerFuncCached preparedStore? flags workers bcfg.isa bcfg.env optLir none with
  | .error e => return .error (backendErrorOfFunc e)
  | .ok be =>
      let tEmit0 ← IO.monoMsNow
      let bcfg' : Backend.Config :=
        { bcfg with layouts := bcfg.layouts.orElse fun _ => some be.frames }
      match Backend.emitPar workers be.lprogram bcfg' with
      | .error e => return .error e
      | .ok art =>
          let tNow ← IO.monoMsNow
          let stats : CacheStats :=
            { lirOpt := lirSt
              xvSelect := be.selectStats
              xvAllocStack := be.allocStackStats
              backendCombined := be.combinedStats
              layFinishMs := tNow - tEmit0
              totalMs := tNow - tTotal0 }
          return .ok (art, stats)

/-- Cached back half of `Recheck.NatCells.produceObject`: runs `Lir.Gc.compactExports`,
`runLirOptCached`, `Lir.Gc.compactExports`, `runBackendPerFuncCached` (combined fast path when
`externTable.isEmpty`, split extern-aware path otherwise), `Backend.lay`, and `Backend.finish`.
Returns `(Backend.Artifact, CacheStats)` with 100% bit-for-bit identical `.o` bytes to uncached
`NatCells.produceObject`. -/
def finishLoweredCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (isa? : Option Xv.Select.IsaTarget) (rawEnv : Xv.Xl.Env)
    (lowered : Cfg.Rc.Public.Lowered)
    (reps : Lir.FunId → Option (List Xv.Stacking.ArgRep))
    (provenance : X86.ELF.Provenance)
    (externTable : X86.ExternTable)
    (src : Src.Program) (fir : Fir.Program)
    (addrNames : Std.HashMap Ixon.Address (List String))
    (frontMs : Nat := 0)
    (deny : Lir.Opt.CopyDeny := .leaf)
    (frontBreakdown : Array (String × Nat) := #[])
    (traceStages : Bool := false) :
    IO (Except Recheck.Err (Backend.Artifact × CacheStats)) := do
  let tBack0 ← IO.monoMsNow
  let mut prof := frontBreakdown
  let logStage (lbl : String) (ms : Nat) (extra : String := "") : IO Unit := do
    if traceStages then
      let sfx := if extra.isEmpty then "" else s!" ({extra})"
      IO.eprintln s!"[stage] {lbl}: {ms} ms{sfx}"
      (← IO.getStderr).flush
  let preparedStore? ← match store? with
    | none => pure none
    | some cfg => some <$> prepareCache cfg
  let effFlags : CompileFlags := { flags with denyHash := copyDenyHash deny }
  let tGc1 ← IO.monoMsNow
  let (preLir, preMap) ← IO.lazyPure fun _ => Lir.Gc.compactExports lowered.runtime.program
  let dtGc1 := (← IO.monoMsNow) - tGc1
  logStage "lirGc1" dtGc1 s!"funcs={preLir.funcs.size}"
  prof := prof.push ("lirGc1", dtGc1)
  let (optLir, lirSt, lirProf) ←
    runLirOptCachedTimed preparedStore? effFlags workers preLir deny traceStages
  prof := prof ++ lirProf
  let tGc2 ← IO.monoMsNow
  let (compactLir, postMap) ← IO.lazyPure fun _ => Lir.Gc.compactExports optLir
  let gcMap := preMap.map fun m => m.bind fun mid => (postMap[mid]?).join
  let env := Recheck.OptReplay.remapXlEnv gcMap rawEnv
  let dtGc2 := (← IO.monoMsNow) - tGc2
  logStage "lirGc2" dtGc2 s!"funcs={compactLir.funcs.size}"
  prof := prof.push ("lirGc2", dtGc2)
  let extCtx? : Option ExternLowerCtx :=
    if externTable.isEmpty then none
    else some { externTable, src, fir, gcMap, addrNames }
  match ← runBackendPerFuncCached preparedStore? effFlags workers isa? env compactLir extCtx? with
  | .error e => return .error (recheckErrOfFunc e)
  | .ok be =>
      let beMs := be.combinedStats.wallMs + be.selectStats.wallMs + be.allocStackStats.wallMs
      logStage "backendFn" beMs s!"hits={be.combinedStats.hits + be.selectStats.hits} misses={be.combinedStats.misses + be.selectStats.misses}"
      prof := prof ++ (if be.stageBreakdown.isEmpty then #[("backendFn", beMs)] else be.stageBreakdown)
      let tLay0 ← IO.monoMsNow
      let bcfg : Backend.Config :=
        { lowered.runtime.config provenance with
          layouts := some be.frames
          reps := Lir.Gc.remapReps gcMap reps
          env }
      let layRes ← IO.lazyPure fun _ => Backend.layPar workers be.lprogram bcfg
      let dtLay := (← IO.monoMsNow) - tLay0
      logStage "lay" dtLay
      prof := prof.push ("lay", dtLay)
      match layRes with
      | .error e => return .error (Recheck.Err.ofBackend e)
      | .ok (stacked, program, exports) =>
          let tFin0 ← IO.monoMsNow
          let finRes ← IO.lazyPure fun _ =>
            Backend.finishPar workers be.lprogram.main stacked program exports provenance
          let dtFin := (← IO.monoMsNow) - tFin0
          logStage "finish" dtFin s!"blocks={program.blocks.size}"
          prof := prof.push ("finish", dtFin)
          match finRes with
          | .error e => return .error (Recheck.Err.ofBackend e)
          | .ok backend =>
              let tNow ← IO.monoMsNow
              let stats : CacheStats :=
                { lirOpt := lirSt
                  xvSelect := be.selectStats
                  xvAllocStack := be.allocStackStats
                  backendCombined := be.combinedStats
                  frontMs
                  layFinishMs := tNow - tLay0
                  totalMs := frontMs + (tNow - tBack0)
                  stageBreakdown := prof }
              return .ok (backend, stats)

end IxCC.Incremental.Driver

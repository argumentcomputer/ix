import Lean
import IxCC.Backend
import IxCC.Incremental.Driver
import IxCC.Incremental.NatCellsCached
import IxCC.Recheck.NatCells
import IxCC.Cli
import IxCC.Lir.WellFormed

/-!
# End-to-End Parallel & Incremental Compilation Verification Suite (`IxCCTests.ParIncE2ETests`)

Verifies all three IxCC 0.7 parallel & incremental compilation pillars wired together
end-to-end:
1. **Compile-time axiom fences**: every end-to-end parallel & incremental theorem across
   `Backend`, `Recheck.NatCells`, `Cli`, `Own.Plain`, `Lir.Opt`, `Xv.{Select,Alloc,Stacking}`,
   and `Incremental.{Codec,Key}` depends strictly on `[propext, Classical.choice, Quot.sound]`.
2. **1,000-function loop-heavy SSA closure end-to-end gate & benchmark**:
   - Sequential `Backend.compileOpt` vs `Backend.compileOptPar 8` vs
     `compileLirCached none` (`1T`, `4T`, `8T`) vs
     `compileLirCached (some cache)` (`8T` cold, `8T` warm 100%-hit, `8T` warm 1-fn edit,
     `8T` warm 64-fn batch edit) — **100% bit-exact SHA-256 `.o` parity (`cmp=0`)**!
3. **Real `.ixe` closure end-to-end gate (`NatCells.produceObject` + `produceObjectCached`)**:
   - Verifies `1T == 4T == 8T` (uncached `produceObject`), `1T == 8T` (`produceObjectCached none`),
     and `8T cold cached == 8T warm cached == 1T uncached` bit-for-bit SHA-256 `.o` parity!
4. **Producer-only cache refusal invariant**:
   - Verifies `verify-exe`, `check-cert`, and `compile --cert` refuse `--cache-dir` and
     `--no-cache` fail-closed (exit code 2).
-/

set_option autoImplicit false

namespace IxCCTests.ParIncE2ETests

open System
open IxCC
open IxCC.Incremental.Store
open IxCC.Incremental.Driver

/-! ## 1. Compile-Time Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Backend.compilePar_eq_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Backend.compilePar_eq_compile

/-- info: 'IxCC.Backend.compileOptPar_eq_compileOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Backend.compileOptPar_eq_compileOpt

/-- info: 'IxCC.Backend.emitPar_eq_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Backend.emitPar_eq_emit

/-- info: 'IxCC.Backend.layPar_eq_lay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Backend.layPar_eq_lay

/-- info: 'IxCC.Backend.finishPar_eq_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Backend.finishPar_eq_finish

/-- info: 'IxCC.Recheck.NatCells.produceFirPar_workers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.NatCells.produceFirPar_workers_eq

/-- info: 'IxCC.Recheck.NatCells.cellsFrontPar_workers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.NatCells.cellsFrontPar_workers_eq

/-- info: 'IxCC.Recheck.NatCells.lowerCellsFromFrontPar_eq_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.NatCells.lowerCellsFromFrontPar_eq_seq

/-- info: 'IxCC.Recheck.NatCells.finishLoweredPar_eq_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.NatCells.finishLoweredPar_eq_seq

/-- info: 'IxCC.Recheck.NatCells.produceObject_workers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.NatCells.produceObject_workers_eq

/-- info: 'IxCC.Cli.produceCellsLoweredPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cli.produceCellsLoweredPar_eq

/-- info: 'IxCC.Lir.Opt.runPar_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runPar_eq_run

/-- info: 'IxCC.Own.Plain.FirOpt.runRaw_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.runRaw_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMap_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMap_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMapCellsFull_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMapCellsFull_par_eq

/-- info: 'IxCC.Own.Plain.Certificate.admitNatCells_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitNatCells_par_eq

/-- info: 'IxCC.Incremental.Key.preimage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.preimage_injective

/-- info: 'IxCC.Incremental.Codec.decodeBackendFunc_encodeBackendFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeBackendFunc_encodeBackendFunc

/-- info: 'IxCC.Incremental.Codec.decodeLirPlanned_encodeLirPlanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.decodeLirPlanned_encodeLirPlanned

/-- info: 'IxCC.Incremental.Codec.ctBytesEq_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.ctBytesEq_iff_eq

/-- info: 'IxCC.Incremental.BuildDigest.compilerBuildDigest_ne_empty' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Incremental.BuildDigest.compilerBuildDigest_ne_empty

/-- info: 'IxCC.Incremental.BuildDigest.compilerBuildModuleCount_ge_150' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Incremental.BuildDigest.compilerBuildModuleCount_ge_150

/-- info: 'IxCC.Incremental.Codec.unwrapEntryKeyed_wrapEntryKeyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Codec.unwrapEntryKeyed_wrapEntryKeyed

/-- info: 'IxCC.Incremental.Key.backendFunc_copyGate_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_copyGate_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_denyHash_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_denyHash_separation

/-- info: 'IxCC.Incremental.Key.backendFunc_passParams_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Incremental.Key.backendFunc_passParams_separation

/-! ## 1b. Compile-Time P1-4 Verifier Import-Closure Fence -/

section ImportFence
open Lean Elab Command

-- Walks the actual transitive `.olean` import graph (`env.header.moduleNames` and
-- `env.header.moduleData`) at compile time and fails compilation if ANY trusted verifier /
-- recheck / `NatCells` module transitively imports ANY `IxCC.Incremental*` module.
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut idxMap : Std.HashMap Name Nat := {}
  for i in [:names.size] do
    idxMap := idxMap.insert names[i]! i
  let isInc (n : Name) : Bool :=
    let s := n.toString
    s == "IxCC.Incremental" || s.startsWith "IxCC.Incremental."
  let transitiveImports (root : Name) : CommandElabM (Array Name) := do
    let some startIdx := idxMap[root]?
      | throwError s!"P1-4 import fence: expected module {root} not found in loaded environment"
    let mut visited : Array Bool := Array.replicate names.size false
    let mut queue : Array Nat := #[startIdx]
    visited := visited.set! startIdx true
    let mut out : Array Name := #[]
    let mut head : Nat := 0
    while head < queue.size do
      let u := queue[head]!
      head := head + 1
      out := out.push names[u]!
      for imp in data[u]!.imports do
        if let some v := idxMap[imp.module]? then
          if !visited[v]! then
            visited := visited.set! v true
            queue := queue.push v
    return out
  -- Non-vacuity check: producer CLI MUST transitively import IxCC.Incremental.NatCellsCached
  let cliDeps ← transitiveImports `IxCC.Cli
  unless cliDeps.any (· == `IxCC.Incremental.NatCellsCached) do
    throwError "P1-4 import fence non-vacuity failed: IxCC.Cli did not import IxCC.Incremental.NatCellsCached"
  -- Strict TCB fence: ZERO verifier / recheck / NatCells modules may transitively import IxCC.Incremental*
  let tcbRoots : List Name := [
    `IxCC.Recheck.NatCells,
    `IxCC.Recheck.Rc.CellsReplay,
    `IxCC.Recheck.Rc.CellsBytesReplay,
    `IxCC.Recheck.Rc.CellsStreamReplay,
    `IxCC.Exe.Cert.CellsGrounded,
    `IxCC.Compile.CellsDirect,
    `IxCC.Recheck
  ]
  for root in tcbRoots do
    let deps ← transitiveImports root
    let leaks := deps.filter isInc
    unless leaks.isEmpty do
      throwError s!"P1-4 IMPORT FENCE VIOLATION: TCB module {root} transitively imports producer cache modules: {leaks.toList}"

end ImportFence

/-! ## 2. Helpers -/

private def need (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"ParIncE2ETests FAILED: {msg}")

private def timeIO {α : Type} (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← act
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

private def fmtRatio (baseMs otherMs : Nat) : String :=
  if otherMs == 0 then "inf"
  else
    let x100 := (baseMs * 100 + otherMs / 2) / otherMs
    s!"{x100 / 100}.{if x100 % 100 < 10 then "0" else ""}{x100 % 100}x"

private def timePure {α : Type} (act : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure act
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

private def sha256OfBytes (tmpDir : FilePath) (name : String) (bs : ByteArray) :
    IO (FilePath × String) := do
  let p := tmpDir / name
  IO.FS.writeBinFile p bs
  let out ← IO.Process.output { cmd := "sha256sum", args := #[p.toString] }
  need (out.exitCode == 0) s!"sha256sum failed for {name}: {out.stderr}"
  let hex := (out.stdout.splitOn " ").headD ""
  need (hex.length == 64) s!"unexpected sha256sum output: {out.stdout}"
  return (p, hex)

private def assertFilesEqual (p1 p2 : FilePath) (label : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "cmp", args := #[p1.toString, p2.toString] }
  need (out.exitCode == 0) s!"{label}: cmp mismatch between {p1} and {p2}"

private def mkBenchCfg (isa : Option Xv.Select.IsaTarget := some .base) : Backend.Config :=
  { provenance := .ixir1Policy (Ixon.Address.replicate 0x42) 3 Recheck.optPassPolicy
    isa }

/-! ## 3. 1,000-Function Loop-Heavy SSA Closure Generator -/

/-- Build a loop-rich multi-block SSA kernel exercising GVN/CSE, algebraic simplification,
constant div-by-10 strength reduction, natural-loop LICM, merge-jump, register allocation,
stacking, tunnel/order/layout, compact encoding, and stream validation. -/
private def mkLoopKernelFunc (idx : Nat) (rounds : Nat := 12) (tweak : Nat := 0) : Lir.Func := Id.run do
  let k := UInt64.ofNat (idx * 131 + 17 + tweak * 997)
  let c10 := UInt64.ofNat 10
  let mut blks : Array Lir.Block := #[]
  blks := blks.push {
    params := []
    body := #[
      .assign 2 (.bin .add .w64 (.v 0) (.imm 0)),
      .assign 3 (.bin .mul .w64 (.v 2) (.imm 1)),
      .assign 4 (.bin .add .w64 (.v 3) (.imm k)),
      .assign 5 (.bin .add .w64 (.imm k) (.v 3))
    ]
    term := .jump ⟨1, [.imm 0, .v 4]⟩
  }
  let exitLbl := rounds + 2
  blks := blks.push {
    params := [6, 7]
    body := #[]
    term := .br .uge .w64 (.v 6) (.v 1) ⟨exitLbl, []⟩ ⟨2, []⟩
  }
  let mut nextReg := 10
  for r in [:rounds] do
    let r0 := nextReg
    let r1 := nextReg + 1
    let r2 := nextReg + 2
    let r3 := nextReg + 3
    let r4 := nextReg + 4
    let r5 := nextReg + 5
    let r6 := nextReg + 6
    let r7 := nextReg + 7
    let curAcc : Lir.Arg := if r == 0 then .v 7 else .v (nextReg - 1)
    let nextLbl := r + 3
    let salt := UInt64.ofNat ((idx + 1) * 37 + r * 7 + tweak * 19 + 3)
    blks := blks.push {
      params := []
      body := #[
        .assign r0 (.bin .add .w64 (.v 0) (.imm salt)),
        .assign r1 (.bin .mul .w64 (.v r0) (.imm 8)),
        .assign r2 (.bin .add .w64 (.v 0) (.imm salt)),
        .assign r3 (.bin .mul .w64 (.v r2) (.imm 8)),
        .assign r4 (.bin .add .w64 (.v r1) (.v r3)),
        .assign r5 (.bin .udiv .w64 curAcc (.imm c10)),
        .assign r6 (.bin .add .w64 (.v r5) (.v r4)),
        .assign r7 (.bin .add .w64 curAcc (.v r6))
      ]
      term :=
        if r + 1 == rounds then
          .jump ⟨1, [.v 6, .v r7]⟩
        else
          .jump ⟨nextLbl, []⟩
    }
    nextReg := nextReg + 8
  blks := blks.push {
    params := []
    body := #[]
    term := .ret [.v 7]
  }
  { name := s!"e2e_kernel_{idx}"
    params := [0, 1]
    results := 1
    conv := .internal
    blocks := blks }

/-- Build a fanout dispatcher calling every function in `targets`, keeping all functions live. -/
private def mkDispatchFunc (idx : Nat) (targets : Array Nat) (exported : Bool) : Lir.Func := Id.run do
  let n := targets.size
  if n == 0 then
    return {
      name := s!"e2e_disp_{idx}"
      params := [0, 1]
      results := 1
      conv := if exported then .sysvExport "ix_e2e_root" else .internal
      blocks := #[{ params := [], body := #[], term := .ret [.v 0] }]
    }
  let mut blks : Array Lir.Block := #[]
  for i in [:n] do
    let tgt := targets[i]!
    if i + 1 < n then
      let callBlk := 2 * i + 1
      let nextBlk := 2 * (i + 1)
      blks := blks.push {
        params := []
        body := #[]
        term := .br .eq .w64 (.v 0) (.imm (UInt64.ofNat i)) ⟨callBlk, []⟩ ⟨nextBlk, []⟩
      }
      blks := blks.push {
        params := []
        body := #[.call [10 + i] tgt [.v 0, .v 1]]
        term := .ret [.v (10 + i)]
      }
    else
      blks := blks.push {
        params := []
        body := #[.call [10 + i] tgt [.v 0, .v 1]]
        term := .ret [.v (10 + i)]
      }
  { name := s!"e2e_disp_{idx}"
    params := [0, 1]
    results := 1
    conv := if exported then .sysvExport "ix_e2e_root" else .internal
    blocks := blks }

/-- Build a 1,000-function (`1` root + `32` sub-dispatchers + `numKernels` loop kernels)
fully-reachable valid SSA `Lir.Program`. -/
private def mkSyntheticClosure (numKernels : Nat := 967) (rounds : Nat := 12) : Lir.Program := Id.run do
  let numSubs := 32
  let firstKernel := 1 + numSubs
  let total := firstKernel + numKernels
  let mut funcs : Array Lir.Func := Array.mkEmpty total
  let subTargets : Array Nat := ((List.range numSubs).map (· + 1)).toArray
  funcs := funcs.push (mkDispatchFunc 0 subTargets true)
  let perSub := (numKernels + numSubs - 1) / numSubs
  for s in [:numSubs] do
    let lo := s * perSub
    let hi := min numKernels ((s + 1) * perSub)
    let mut tgts : Array Nat := #[]
    for k in [lo:hi] do
      tgts := tgts.push (firstKernel + k)
    funcs := funcs.push (mkDispatchFunc (s + 1) tgts false)
  for k in [:numKernels] do
    funcs := funcs.push (mkLoopKernelFunc (firstKernel + k) rounds 0)
  return { funcs, main := 0 }

/-! ## 4. Gate 1: 1,000-Function Synthetic End-to-End Parallel + Incremental Benchmark -/

private def runSynthetic1000Gate (tmpDir : FilePath) (numKernels : Nat := 967) : IO Unit := do
  let prog := mkSyntheticClosure numKernels 12
  let nFns := prog.funcs.size
  need prog.wellFormed s!"synthetic {nFns}-fn closure not well-formed: {prog.check}"
  let bcfg := mkBenchCfg (some .base)
  let cacheDir := tmpDir / "synth-cache"
  let cacheCfg : CacheConfig := { dir := cacheDir }

  IO.println s!"=== [1/3] Synthetic {nFns}-Function E2E Gate (Parallel Lir.Opt + Parallel Backend + B2M16 Cache) ==="

  -- 1. Pure sequential Backend.compileOpt vs Backend.compileOptPar 8
  let (artSeqRes, tSeq) ← timePure fun _ => Backend.compileOpt prog bcfg
  let artSeq ← IO.ofExcept (artSeqRes.mapError toString)
  let (artPar8Res, tPar8) ← timePure fun _ => Backend.compileOptPar 8 prog bcfg
  let artPar8 ← IO.ofExcept (artPar8Res.mapError toString)
  let (pSeq, shaSeq) ← sha256OfBytes tmpDir "synth_seq.o" artSeq.object
  let (pPar8, shaPar8) ← sha256OfBytes tmpDir "synth_par8.o" artPar8.object
  assertFilesEqual pSeq pPar8 "compileOptPar 8 vs sequential compileOpt"

  -- 2. compileLirCached none: 1T vs 4T vs 8T cold
  let ((art1Cold, st1Cold), t1Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none prog bcfg true 1).mapError toString)
  let ((art4Cold, st4Cold), t4Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none prog bcfg true 4).mapError toString)
  let ((art8Cold, st8Cold), t8Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none prog bcfg true 8).mapError toString)
  let (p1Cold, sha1Cold) ← sha256OfBytes tmpDir "synth_1t_cold.o" art1Cold.object
  let (p4Cold, sha4Cold) ← sha256OfBytes tmpDir "synth_4t_cold.o" art4Cold.object
  let (p8Cold, sha8Cold) ← sha256OfBytes tmpDir "synth_8t_cold.o" art8Cold.object
  assertFilesEqual pSeq p1Cold "1T cold vs seq"
  assertFilesEqual pSeq p4Cold "4T cold vs seq"
  assertFilesEqual pSeq p8Cold "8T cold vs seq"

  -- 3. 8T cold populating cache + 8T warm 100%-hit
  let ((art8CacheCold, st8CacheCold), t8CacheCold) ← timeIO do
    IO.ofExcept ((← compileLirCached (some cacheCfg) prog bcfg true 8).mapError toString)
  let ((art8Warm, st8Warm), t8Warm) ← timeIO do
    IO.ofExcept ((← compileLirCached (some cacheCfg) prog bcfg true 8).mapError toString)
  let (p8CacheCold, sha8CacheCold) ← sha256OfBytes tmpDir "synth_8t_cache_cold.o" art8CacheCold.object
  let (p8Warm, sha8Warm) ← sha256OfBytes tmpDir "synth_8t_warm.o" art8Warm.object
  assertFilesEqual pSeq p8CacheCold "8T cold cached vs seq"
  assertFilesEqual pSeq p8Warm "8T warm 100%-hit vs seq"
  need (st8Warm.totalMisses == 0 && st8Warm.totalHits > 0)
    s!"expected 100% warm hit, got hits={st8Warm.totalHits} misses={st8Warm.totalMisses}"

  -- 4. 1-function edit: 1T cold vs 8T cold vs 8T warm 1-fn edit
  let editIdx := 33 + numKernels / 2
  let progEdit1 : Lir.Program :=
    { prog with funcs := prog.funcs.set! editIdx (mkLoopKernelFunc editIdx 12 7) }
  need progEdit1.wellFormed "edited 1-fn closure not well-formed"
  let ((artEdit1Cold, _), tEdit1Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none progEdit1 bcfg true 1).mapError toString)
  let ((artEdit8Cold, _), tEdit8Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none progEdit1 bcfg true 8).mapError toString)
  let ((artEdit8Warm, stEdit8Warm), tEdit8Warm) ← timeIO do
    IO.ofExcept ((← compileLirCached (some cacheCfg) progEdit1 bcfg true 8).mapError toString)
  let (pE1, shaE1) ← sha256OfBytes tmpDir "synth_edit1_1t_cold.o" artEdit1Cold.object
  let (pE8C, shaE8C) ← sha256OfBytes tmpDir "synth_edit1_8t_cold.o" artEdit8Cold.object
  let (pE8W, shaE8W) ← sha256OfBytes tmpDir "synth_edit1_8t_warm.o" artEdit8Warm.object
  assertFilesEqual pE1 pE8C "1-fn edit: 8T cold vs 1T cold"
  assertFilesEqual pE1 pE8W "1-fn edit: 8T warm vs 1T cold"
  need (shaE1 != shaSeq) "1-fn edit did not change .o bytes"
  need (stEdit8Warm.backendCombined.misses == 1 && stEdit8Warm.backendCombined.hits == nFns - 1)
    s!"expected 1 backend miss & {nFns - 1} hits on 1-fn edit, got hits={stEdit8Warm.backendCombined.hits} misses={stEdit8Warm.backendCombined.misses}"

  -- 5. 64-function batch edit: verifies parallel miss-batch execution across 8 workers
  let mut funcs64 := progEdit1.funcs
  for j in [:64] do
    let fi := 33 + j * 3
    if fi < funcs64.size then
      funcs64 := funcs64.set! fi (mkLoopKernelFunc fi 12 13)
  let progEdit64 : Lir.Program := { progEdit1 with funcs := funcs64 }
  need progEdit64.wellFormed "64-fn batch edited closure not well-formed"
  let ((artB64Cold, _), tB64Cold) ← timeIO do
    IO.ofExcept ((← compileLirCached none progEdit64 bcfg true 8).mapError toString)
  let ((artB64Warm, stB64Warm), tB64Warm) ← timeIO do
    IO.ofExcept ((← compileLirCached (some cacheCfg) progEdit64 bcfg true 8).mapError toString)
  let (pB64C, shaB64C) ← sha256OfBytes tmpDir "synth_batch64_8t_cold.o" artB64Cold.object
  let (pB64W, shaB64W) ← sha256OfBytes tmpDir "synth_batch64_8t_warm.o" artB64Warm.object
  assertFilesEqual pB64C pB64W "64-fn batch edit: 8T warm vs 8T cold"
  need (stB64Warm.backendCombined.misses == 64 && stB64Warm.backendCombined.hits == nFns - 64)
    s!"expected 64 misses & {nFns - 64} hits on batch64 edit, got hits={stB64Warm.backendCombined.hits} misses={stB64Warm.backendCombined.misses}"

  IO.println s!"  Closure: {nFns} fns, ELF size={artSeq.object.size} bytes, x86 blocks={artSeq.program.blocks.size}"
  IO.println s!"  seq compileOpt      : {tSeq} ms | sha256={shaSeq}"
  IO.println s!"  8T  compileOptPar   : {tPar8} ms ({fmtRatio tSeq tPar8} vs seq) | sha256={shaPar8} (cmp=0)"
  IO.println s!"  1T  cold --no-cache : {t1Cold} ms (lirOpt={st1Cold.lirOpt.wallMs}ms be={st1Cold.backendCombined.wallMs}ms lay={st1Cold.layFinishMs}ms) | sha256={sha1Cold} (cmp=0)"
  IO.println s!"  4T  cold --no-cache : {t4Cold} ms ({fmtRatio t1Cold t4Cold}) (lirOpt={st4Cold.lirOpt.wallMs}ms be={st4Cold.backendCombined.wallMs}ms lay={st4Cold.layFinishMs}ms) | sha256={sha4Cold} (cmp=0)"
  IO.println s!"  8T  cold --no-cache : {t8Cold} ms ({fmtRatio t1Cold t8Cold}) (lirOpt={st8Cold.lirOpt.wallMs}ms be={st8Cold.backendCombined.wallMs}ms lay={st8Cold.layFinishMs}ms) | sha256={sha8Cold} (cmp=0)"
  IO.println s!"  8T  cold --cache-dir: {t8CacheCold} ms (writes={st8CacheCold.totalWrites}) | sha256={sha8CacheCold} (cmp=0)"
  IO.println s!"  8T  warm 100%-hit   : {t8Warm} ms ({fmtRatio t1Cold t8Warm} vs 1T cold) (hits={st8Warm.totalHits}, misses={st8Warm.totalMisses}) | sha256={sha8Warm} (cmp=0)"
  IO.println s!"  1-fn edit (1T cold) : {tEdit1Cold} ms | sha256={shaE1}"
  IO.println s!"  1-fn edit (8T cold) : {tEdit8Cold} ms ({fmtRatio tEdit1Cold tEdit8Cold}) | sha256={shaE8C} (cmp=0)"
  IO.println s!"  1-fn edit (8T warm) : {tEdit8Warm} ms ({fmtRatio tEdit1Cold tEdit8Warm} vs 1T cold) (be hits={stEdit8Warm.backendCombined.hits}/{nFns}, misses={stEdit8Warm.backendCombined.misses}) | sha256={shaE8W} (cmp=0)"
  IO.println s!"  64-fn edit (8T cold): {tB64Cold} ms | sha256={shaB64C}"
  IO.println s!"  64-fn edit (8T warm): {tB64Warm} ms ({fmtRatio tEdit1Cold tB64Warm} vs 1T cold) (be hits={stB64Warm.backendCombined.hits}/{nFns}, misses={stB64Warm.backendCombined.misses}) | sha256={shaB64W} (cmp=0)"

/-! ## 5. Gate 2: Real `.ixe` Closure End-to-End Parity (`NatCells.produceObject` + `produceObjectCached`) -/

private def runRealClosureGate (tmpDir : FilePath) (closurePath : FilePath)
    (roots : List String := []) : IO Unit := do
  IO.println s!"=== [2/3] Real Closure E2E Gate ({closurePath}, roots={roots}) ==="
  need (← closurePath.pathExists) s!"closure file not found: {closurePath}"
  let bytes ← IO.FS.readBinFile closurePath
  let limits : Ix.Kernel.Admission.Limits :=
    { Src.KernelFront.defaultLimits with
      maxTotalBytes := 536870912
      maxRecords := 500000
      maxBlobs := 262144 }
  let (inp, _, _, _) ← match ← (IxCC.Cli.ingressAuto bytes roots limits false).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"ingressAuto failed on {closurePath}: {e.render}")
  let cfg : Recheck.Config :=
    { Recheck.Config.forInput {} inp with isa := some .base, requireIsa := some .base }
  let addrNames := IxCC.Cli.extractAddrNamesOfEnv inp.env
  let cacheCfg : CacheConfig := { dir := tmpDir / "real-cache" }

  -- Pure NatCells.produceObject: 1T vs 4T vs 8T
  let (pObj1Res, tObj1) ← timePure fun _ =>
    Recheck.NatCells.produceObject cfg inp false 1 .empty addrNames
  let pObj1 ← IO.ofExcept (pObj1Res.mapError (·.render))
  let (pObj4Res, tObj4) ← timePure fun _ =>
    Recheck.NatCells.produceObject cfg inp false 4 .empty addrNames
  let pObj4 ← IO.ofExcept (pObj4Res.mapError (·.render))
  let (pObj8Res, tObj8) ← timePure fun _ =>
    Recheck.NatCells.produceObject cfg inp false 8 .empty addrNames
  let pObj8 ← IO.ofExcept (pObj8Res.mapError (·.render))

  let (f1, sha1) ← sha256OfBytes tmpDir "real_obj_1t.o" pObj1.backend.object
  let (f4, sha4) ← sha256OfBytes tmpDir "real_obj_4t.o" pObj4.backend.object
  let (f8, sha8) ← sha256OfBytes tmpDir "real_obj_8t.o" pObj8.backend.object
  assertFilesEqual f1 f4 "real produceObject 4T vs 1T"
  assertFilesEqual f1 f8 "real produceObject 8T vs 1T"

  -- Incremental.NatCellsCached.produceObjectCached: 1T no-cache, 8T no-cache, 8T cold cache, 8T warm cache
  let ((c1No, st1No), tC1No) ← timeIO do
    match ← (Incremental.NatCellsCached.produceObjectCached cfg inp none false 1 .empty addrNames).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"produceObjectCached 1T none failed: {e.render}")
  let ((c8No, st8No), tC8No) ← timeIO do
    match ← (Incremental.NatCellsCached.produceObjectCached cfg inp none false 8 .empty addrNames).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"produceObjectCached 8T none failed: {e.render}")
  let ((c8Cold, st8Cold), tC8Cold) ← timeIO do
    match ← (Incremental.NatCellsCached.produceObjectCached cfg inp (some cacheCfg) false 8 .empty addrNames).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"produceObjectCached 8T cold cache failed: {e.render}")
  let ((c8Warm, st8Warm), tC8Warm) ← timeIO do
    match ← (Incremental.NatCellsCached.produceObjectCached cfg inp (some cacheCfg) false 8 .empty addrNames).run with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"produceObjectCached 8T warm cache failed: {e.render}")

  let (fc1, shac1) ← sha256OfBytes tmpDir "real_cached_1t_no.o" c1No.backend.object
  let (fc8, shac8) ← sha256OfBytes tmpDir "real_cached_8t_no.o" c8No.backend.object
  let (fc8c, shac8c) ← sha256OfBytes tmpDir "real_cached_8t_cold.o" c8Cold.backend.object
  let (fc8w, shac8w) ← sha256OfBytes tmpDir "real_cached_8t_warm.o" c8Warm.backend.object
  assertFilesEqual f1 fc1 "real produceObjectCached 1T none vs produceObject 1T"
  assertFilesEqual f1 fc8 "real produceObjectCached 8T none vs produceObject 1T"
  assertFilesEqual f1 fc8c "real produceObjectCached 8T cold cache vs produceObject 1T"
  assertFilesEqual f1 fc8w "real produceObjectCached 8T warm cache vs produceObject 1T"
  need (st8Warm.totalMisses == 0 && st8Warm.totalHits > 0)
    s!"real closure warm expected 100% hit, got hits={st8Warm.totalHits} misses={st8Warm.totalMisses}"

  -- Certified CLI replay-only (`--emit-cert`) parity: 1T vs 8T vs 8T cached (producer-only cache + uncached trusted replay)
  let ixccBin : FilePath := ".lake/build/bin/ixcc"
  if ← ixccBin.pathExists then
    let certDir := tmpDir / "cert-cache"
    let baseArgs : Array String :=
      #["compile", closurePath.toString] ++
      (roots.toArray.flatMap fun r => #["--root", r]) ++
      #["--replay-only", "--emit-cert"]
    let o1 := tmpDir / "cli_cert_1t.o"
    let c1 := tmpDir / "cli_cert_1t.cert"
    let o8 := tmpDir / "cli_cert_8t.o"
    let c8 := tmpDir / "cli_cert_8t.cert"
    let o8c := tmpDir / "cli_cert_8t_cached.o"
    let c8c := tmpDir / "cli_cert_8t_cached.cert"
    let r1 ← IO.Process.output { cmd := ixccBin.toString, args := baseArgs ++ #[c1.toString, "--workers", "1", "--no-cache", "-o", o1.toString] }
    need (r1.exitCode == 0) s!"certified 1T CLI failed: {r1.stderr}"
    let r8 ← IO.Process.output { cmd := ixccBin.toString, args := baseArgs ++ #[c8.toString, "--workers", "8", "--no-cache", "-o", o8.toString] }
    need (r8.exitCode == 0) s!"certified 8T CLI failed: {r8.stderr}"
    let r8c1 ← IO.Process.output { cmd := ixccBin.toString, args := baseArgs ++ #[c8c.toString, "--workers", "8", "--cache-dir", certDir.toString, "-o", o8c.toString] }
    need (r8c1.exitCode == 0) s!"certified 8T cold-cached CLI failed: {r8c1.stderr}"
    let o8w := tmpDir / "cli_cert_8t_warm.o"
    let c8w := tmpDir / "cli_cert_8t_warm.cert"
    let r8w ← IO.Process.output { cmd := ixccBin.toString, args := baseArgs ++ #[c8w.toString, "--workers", "8", "--cache-dir", certDir.toString, "-o", o8w.toString] }
    need (r8w.exitCode == 0) s!"certified 8T warm-cached CLI failed: {r8w.stderr}"
    assertFilesEqual o1 o8 "certified CLI 8T vs 1T .o"
    assertFilesEqual c1 c8 "certified CLI 8T vs 1T .cert"
    assertFilesEqual o1 o8c "certified CLI 8T cold-cached vs 1T .o"
    assertFilesEqual c1 c8c "certified CLI 8T cold-cached vs 1T .cert"
    assertFilesEqual o1 o8w "certified CLI 8T warm-cached vs 1T .o"
    assertFilesEqual c1 c8w "certified CLI 8T warm-cached vs 1T .cert"
    -- Independent check-cert on the produced cert (strictly uncached!)
    let oChk := tmpDir / "cli_check_cert.o"
    let rChk ← IO.Process.output { cmd := ixccBin.toString, args := #["check-cert", closurePath.toString] ++ (roots.toArray.flatMap fun r => #["--root", r]) ++ #["--cert", c8w.toString, "-o", oChk.toString] }
    need (rChk.exitCode == 0) s!"check-cert failed on cached cert: {rChk.stderr}"
    assertFilesEqual o1 oChk "check-cert .o vs 1T .o"
    IO.println "  [ok] Certified CLI (--emit-cert + check-cert): 1T == 8T == 8T-cold-cached == 8T-warm-cached (both .o and .cert bit-exact!)"

  IO.println s!"  ELF size={pObj1.backend.object.size} bytes, x86 blocks={pObj1.backend.program.blocks.size}"
  IO.println s!"  produceObject       1T={tObj1}ms | 4T={tObj4}ms ({fmtRatio tObj1 tObj4}) | 8T={tObj8}ms ({fmtRatio tObj1 tObj8}) | sha256={sha1} (4T={sha4 == sha1}, 8T={sha8 == sha1})"
  IO.println s!"  produceObjectCached 1T no-cache={tC1No}ms (front={st1No.frontMs} lirOpt={st1No.lirOpt.wallMs} be={st1No.backendCombined.wallMs} lay={st1No.layFinishMs}) | sha256={shac1} (cmp=0)"
  IO.println s!"  produceObjectCached 8T no-cache={tC8No}ms ({fmtRatio tC1No tC8No}) (front={st8No.frontMs} lirOpt={st8No.lirOpt.wallMs} be={st8No.backendCombined.wallMs} lay={st8No.layFinishMs}) | sha256={shac8} (cmp=0)"
  IO.println s!"  produceObjectCached 8T cold-cac={tC8Cold}ms (writes={st8Cold.totalWrites}) | sha256={shac8c} (cmp=0)"
  IO.println s!"  produceObjectCached 8T warm-cac={tC8Warm}ms ({fmtRatio tC1No tC8Warm}) (hits={st8Warm.totalHits}, misses={st8Warm.totalMisses}, front={st8Warm.frontMs} lirOpt={st8Warm.lirOpt.wallMs} be={st8Warm.backendCombined.wallMs} lay={st8Warm.layFinishMs}) | sha256={shac8w} (cmp=0)"

/-! ## 6. Gate 3: Producer-Only Cache Refusal Invariant -/

private def runCacheRefusalGate : IO Unit := do
  IO.println "=== [3/3] Producer-Only Cache Refusal Gate ==="
  let expectRefused (args : List String) (label : String) : IO Unit := do
    match IxCC.Cli.parse args with
    | .ok _ => throw (IO.userError s!"{label}: Cli.parse unexpectedly accepted {args}")
    | .error msg =>
        need ((msg.splitOn "cache").length > 1) s!"{label}: unexpected error '{msg}'"
  expectRefused ["verify-exe", "a.elf", "--cache-dir", "c"] "verify-exe --cache-dir"
  expectRefused ["verify-exe", "a.elf", "--no-cache"] "verify-exe --no-cache"
  expectRefused ["check-cert", "a.ixe", "--cert", "a.cert", "--cache-dir", "c"] "check-cert --cache-dir"
  expectRefused ["check-cert", "a.ixe", "--cert", "a.cert", "--no-cache"] "check-cert --no-cache"
  expectRefused ["compile", "a.ixe", "-o", "a.o", "--cert", "a.cert", "--cache-dir", "c"] "compile --cert --cache-dir"
  expectRefused ["compile", "a.ixe", "-o", "a.o", "--cert", "a.cert", "--no-cache"] "compile --cert --no-cache"
  expectRefused ["compile", "a.ixe", "-o", "a.o", "--cache-dir", "c", "--no-cache"] "compile --cache-dir --no-cache"
  expectRefused ["compile", "a.ixe", "-o", "a.o", "--stream", "--replay-only", "--cache-dir", "c"] "compile --stream --cache-dir"
  expectRefused ["compile", "a.ixe", "--exe", "a.elf", "--stdin", "--cache-dir", "c"] "compile --stdin --cache-dir"
  -- Verify `--workers N` composes cleanly with `--cache-dir` and `--no-cache` on `compile`
  match IxCC.Cli.parse ["compile", "a.ixe", "-o", "a.o", "--workers", "8", "--cache-dir", "c", "--replay-only", "--stats"] with
  | .ok o =>
      need (o.cacheDir == some (FilePath.mk "c") && !o.noCache && o.stats &&
        o.kernel.any (fun kv => kv.1 == .workers && kv.2 == "8"))
        "compile --workers 8 --cache-dir parse mismatch"
  | .error e => throw (IO.userError s!"compile --workers 8 --cache-dir failed to parse: {e}")
  let ixccBin : FilePath := ".lake/build/bin/ixcc"
  if ← ixccBin.pathExists then
    let out1 ← IO.Process.output
      { cmd := ixccBin.toString, args := #["verify-exe", "/dev/null", "--cache-dir", "/tmp/ixcc-refuse-test"] }
    need (out1.exitCode == 2) s!"ixcc verify-exe --cache-dir expected exit 2, got {out1.exitCode}"
    let out2 ← IO.Process.output
      { cmd := ixccBin.toString, args := #["check-cert", "/dev/null", "--cert", "/dev/null", "--cache-dir", "/tmp/ixcc-refuse-test"] }
    need (out2.exitCode == 2) s!"ixcc check-cert --cache-dir expected exit 2, got {out2.exitCode}"
    IO.println "  [ok] Cli.parse (9/9 refusals, 1/1 workers+cache accept) + live ixcc subprocess (exit=2) passed"
  else
    IO.println "  [ok] Cli.parse (9/9 refusals, 1/1 workers+cache accept) passed"

def runAll (args : List String) : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let tmpDir : FilePath := s!"/tmp/ixcc-par-inc-e2e-{pid}-{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let mut closure? : Option FilePath := none
    let mut roots : List String := []
    let mut numKernels : Nat := 967
    let mut rest := args
    while !rest.isEmpty do
      match rest with
      | "--closure" :: f :: tl => closure? := some f; rest := tl
      | "--root" :: r :: tl => roots := roots ++ [r]; rest := tl
      | "--kernels" :: n :: tl => numKernels := n.toNat?.getD 967; rest := tl
      | _ :: tl => rest := tl
      | [] => rest := []
    runSynthetic1000Gate tmpDir numKernels
    let defaultClosure : FilePath := "../IxCCAiur/tests/general-certified-gate/wordCase64.ixe"
    let chosenClosure := closure?.getD defaultClosure
    let chosenRoots := if closure?.isNone && roots.isEmpty then ["wordCase64"] else roots
    if ← chosenClosure.pathExists then
      runRealClosureGate tmpDir chosenClosure chosenRoots
    else
      IO.println s!"  [skip] real closure not present at {chosenClosure}"
    runCacheRefusalGate
    IO.println "\nALL ParIncE2ETests PASSED (100% bit-exact seq==1T==4T==8T==cached, producer-only cache verified)."
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmpDir.toString] }

end IxCCTests.ParIncE2ETests

def main (args : List String) : IO UInt32 := do
  try
    IxCCTests.ParIncE2ETests.runAll args
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1

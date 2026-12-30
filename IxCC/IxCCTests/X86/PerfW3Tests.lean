import IxCC.Recheck.OptReplay
import IxCCTests.Pipeline.Support
import IxCCTests.Backend.Native
import IxCCTests.GuardRunner

/-!
# Certified `--opt` Replay & `rbp` Reclaim Verification Suite

Exercises and benchmarks:
1. Certified `--opt` replay (`Recheck.OptReplay.produceOpt`, `runOpt`, `produceOptRc`,
   `runOptRc`) on K1 benchmarks (`fib`, `gcd`, `tak`,
   `ackermann`, `sum-loop`, `prime-count`, `collatz`, `sfib`, `even-odd`), verifying both
   typed/byte machine models and native x86-64 execution against unoptimized baselines.
2. Reclaiming `rbp` as a 14th allocatable callee-saved GPR (`Xl.Env.allowRbp := true`) on
   high register-pressure benchmarks (both IRC graph coloring and linear scan) and on K1
   fixtures, verifying spill reduction, code-size reduction, dynamic step reduction,
   `Validate`/`Stacking` acceptance, and native x86-64 execution with callee-saved checks.
3. Fail-closed negative/tamper controls for tampered optimisation traces (moved site, wrong plan,
   wrong patch), plain-RC
   tampering, `.rsp`/`.r15` rejection under `allowRbp := true`, and `.rbp` gating under
   default `allowRbp := false`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.X86.PerfW3Tests

open IxCC IxCC.Recheck IxCC.Recheck.OptReplay
open IxCCTests.Pipeline IxCCTests.Rt
open System

private def need (cond : Bool) (label : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"PerfW3Tests failed: {label}")

private def printlnFlush (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def countStmts (p : Lir.Program) : Nat :=
  p.funcs.foldl (init := 0) fun acc f =>
    f.blocks.foldl (init := acc) fun acc' b => acc' + b.body.size

private def countSpillSlots (xl : Xv.LProgram) : Nat :=
  xl.funcs.foldl (init := 0) fun acc f => acc + f.facts.slots

private def anyUsesRbp (xl : Xv.LProgram) : Bool :=
  xl.funcs.any fun f => Xv.Stacking.usesRbp f

private def totalFrameBytes (xl : Xv.LProgram) : Nat :=
  xl.funcs.foldl (init := 0) fun acc f => acc + (Xv.Stacking.FrameLayout.produce f.facts).size

private def pctDelta (before after : Nat) : String :=
  if before == 0 then "0.0%"
  else if after ≤ before then
    let d := (before - after) * 1000 / before
    s!"-{d / 10}.{d % 10}%"
  else
    let d := (after - before) * 1000 / before
    s!"+{d / 10}.{d % 10}%"

private def compiledOfOpt (a : OptArtifact) : Rt.Machine.Compiled :=
  { lir := { a.front.lowered with program := a.optLir }
    xv := a.xv
    xl := a.xl
    artifact := a.backend }

private def runNativeChecked (tools : Rt.Native.Tools) (tag : String)
    (object : ByteArray) (root : Recheck.Root) (args : List Nat) : IO Rt.Native.Line := do
  let exe ← Rt.Native.link tools tag object root.symbol
  let lines ← Rt.Native.run exe { ty := root.ty } [args]
  let some line := lines.head?
    | throw (IO.userError s!"{tag}: native run produced no output")
  need (!line.init) s!"{tag}: cx_init failed (status={line.status})"
  need (line.status == 0) s!"{tag}: nonzero native status {line.status}"
  need line.ok s!"{tag}: native callee-saved registers / rsp were clobbered!"
  pure line

/-! ## Part 1: Certified `--opt` Replay & 14-GPR Comparison on K1 Fixtures -/

/-- `(name, nativeArgs, simArgs, testRc)`:
- `nativeArgs` run on actual compiled x86-64 ELF64 executables (`Rt.Native`);
- `simArgs` run through the Lean typed/byte x86 step counters (`Rt.Machine`);
- `testRc` enables plain-RC certified `--opt` replay (`compileOptRc`/`runOptRc`). -/
private def k1Cases : List (String × List Nat × List Nat × Bool) :=
  [("fib",         [13],             [7],          true),
   ("gcd",         [1071, 462],      [1071, 462],  true),
   ("tak",         [12, 12, 8, 4],   [6, 4, 2, 1], true),
   ("ackermann",   [3, 3],           [2, 2],       true),
   ("sum-loop",    [5000],           [50],         true),
   ("prime-count", [100],            [10],         true),
   ("collatz",     [27],             [7],          true),
   ("sfib",        [1000],           [20],         false),
   ("even-odd",    [1001],           [21],         false)]

private def runOptReplayBenchmarks (work : FilePath) :
    IO (Recheck.Input × OptReplayCert × RcOptReplayCert) := do
  printlnFlush "=== Part 1: Certified --opt Replay (Zero-RC & Plain-RC) & 14-GPR on K1 Fixtures ==="
  let tools : Rt.Native.Tools := { work := work / "opt-k1" }
  IO.FS.createDirAll tools.work
  let cfg13 : Recheck.Config := { env := { allowRbp := false } }
  let rbpCfg : Recheck.Config := { env := { allowRbp := true } }
  let mut savedFib : Option (Recheck.Input × OptReplayCert × RcOptReplayCert) := none

  for (name, args, simArgs, testRc) in k1Cases do
    let inp ← benchInput name

    -- Unoptimized baseline (13-GPR and 14-GPR)
    let (_, baseArt) ← compileIn s!"{name}/base13" inp cfg13
    let (_, baseArt14) ← compileIn s!"{name}/base14" inp rbpCfg
    let some root := baseArt.roots.head?
      | throw (IO.userError s!"{name}: missing root")

    -- Certified --opt replay (13-GPR)
    let (optCert, optArt) ← ofErr s!"{name}/opt13" fun _ => compileOpt cfg13 inp

    -- Certified --opt replay + 14-GPR rbp reclaim
    let (_, optArt14) ← ofErr s!"{name}/opt14" fun _ => compileOpt rbpCfg inp

    -- Machine model (typed + byte x86) step measurements on simArgs
    let ccBase := compiledOf baseArt
    let ccOpt := compiledOfOpt optArt
    let ccOpt14 := compiledOfOpt optArt14
    let msBase0 ← IO.ofExcept (Rt.Machine.initMachines ccBase)
    let (eBase, msBase1) ← IO.ofExcept <| ← IO.lazyPure fun _ =>
      Rt.Machine.runExport ccBase root.symbol (simArgs.map UInt64.ofNat) msBase0 (1 <<< 26)
    let msOpt0 ← IO.ofExcept (Rt.Machine.initMachines ccOpt)
    let (eOpt, msOpt1) ← IO.ofExcept <| ← IO.lazyPure fun _ =>
      Rt.Machine.runExport ccOpt root.symbol (simArgs.map UInt64.ofNat) msOpt0 (1 <<< 26)
    let msOpt14_0 ← IO.ofExcept (Rt.Machine.initMachines ccOpt14)
    let (eOpt14, msOpt14_1) ← IO.ofExcept <| ← IO.lazyPure fun _ =>
      Rt.Machine.runExport ccOpt14 root.symbol (simArgs.map UInt64.ofNat) msOpt14_0 (1 <<< 26)
    need (eBase == eOpt) s!"{name}: machine exit mismatch base={repr eBase} opt13={repr eOpt}"
    need (eBase == eOpt14) s!"{name}: machine exit mismatch base={repr eBase} opt14={repr eOpt14}"

    -- Real native x86-64 ELF64 execution (full args, callee-saved + dual-decoder readback)
    let natBase ← runNativeChecked tools s!"{name}-base13" baseArt.object root args
    let natBase14 ← runNativeChecked tools s!"{name}-base14" baseArt14.object root args
    let natOpt ← runNativeChecked tools s!"{name}-opt13" optArt.object root args
    let natOpt14 ← runNativeChecked tools s!"{name}-opt14" optArt14.object root args
    need (natBase.obs == natBase14.obs && natBase.value == natBase14.value)
      s!"{name}: native mismatch base13 vs base14"
    need (natBase.obs == natOpt.obs && natBase.value == natOpt.value)
      s!"{name}: native mismatch base=({natBase.obs},{natBase.value}) \
        opt13=({natOpt.obs},{natOpt.value})"
    need (natBase.obs == natOpt14.obs && natBase.value == natOpt14.value)
      s!"{name}: native mismatch base=({natBase.obs},{natBase.value}) \
        opt14=({natOpt14.obs},{natOpt14.value})"

    let stmts0 := countStmts baseArt.lowered.program
    let stmts1 := countStmts optArt.optLir
    let text0 := baseArt.backend.encoded.text.size
    let text0_14 := baseArt14.backend.encoded.text.size
    let text1 := optArt.backend.encoded.text.size
    let text14 := optArt14.backend.encoded.text.size
    let tSteps0 := msBase1.typedSteps - msBase0.typedSteps
    let tSteps1 := msOpt1.typedSteps - msOpt0.typedSteps
    let tSteps14 := msOpt14_1.typedSteps - msOpt14_0.typedSteps
    let bSteps0 := msBase1.byteSteps - msBase0.byteSteps
    let bSteps1 := msOpt1.byteSteps - msOpt0.byteSteps
    let bSteps14 := msOpt14_1.byteSteps - msOpt14_0.byteSteps
    let spBase13 := countSpillSlots baseArt.xl
    let spBase14 := countSpillSlots baseArt14.xl
    let spOpt13 := countSpillSlots optArt.xl
    let spOpt14 := countSpillSlots optArt14.xl
    let rbpFlag := if anyUsesRbp optArt14.xl then "rbp=yes" else "rbp=no"

    printlnFlush s!"  [zero-RC] {name} {args} (sim {simArgs}): obs={natOpt.obs.getD "-"} | \
      stmts {stmts0}→{stmts1} ({pctDelta stmts0 stmts1}) | \
      text base={text0}B (14r={text0_14}B), opt={text1}B ({pctDelta text0 text1}), \
      opt14={text14}B ({pctDelta text0 text14}) | \
      typed {tSteps0}→{tSteps1} ({pctDelta tSteps0 tSteps1}), opt14={tSteps14} | \
      bytes {bSteps0}→{bSteps1} ({pctDelta bSteps0 bSteps1}), opt14={bSteps14} | \
      spills base {spBase13}→{spBase14}, opt {spOpt13}→{spOpt14} ({rbpFlag})"

    if testRc then
      let (rcCert13, rcArt13) ← ofErr s!"{name}/rc-opt13" fun _ => compileOptRc cfg13 inp
      let (_, rcArt14) ← ofErr s!"{name}/rc-opt14" fun _ => compileOptRc rbpCfg inp

      let natRc13 ← runNativeChecked tools s!"{name}-rc-opt13" rcArt13.object root args
      let natRc14 ← runNativeChecked tools s!"{name}-rc-opt14" rcArt14.object root args
      need (natBase.obs == natRc13.obs && natBase.value == natRc13.value)
        s!"{name}: plain-RC opt13 native mismatch"
      need (natBase.obs == natRc14.obs && natBase.value == natRc14.value)
        s!"{name}: plain-RC opt14 native mismatch"

      let rcStmts0 := countStmts rcArt13.front.lowered.program
      let rcStmts1 := countStmts rcArt13.optLir
      let rcT13 := rcArt13.backend.encoded.text.size
      let rcT14 := rcArt14.backend.encoded.text.size
      let rcSp13 := countSpillSlots rcArt13.xl
      let rcSp14 := countSpillSlots rcArt14.xl
      let rcRbp := if anyUsesRbp rcArt14.xl then "rbp=yes" else "rbp=no"
      printlnFlush s!"  [plain-RC] {name} {args}: obs={natRc13.obs.getD "-"} | \
        stmts {rcStmts0}→{rcStmts1} ({pctDelta rcStmts0 rcStmts1}) | \
        text 13r={rcT13}B, 14r={rcT14}B ({pctDelta rcT13 rcT14}) | \
        spills 13r={rcSp13}→14r={rcSp14} ({rcRbp})"

      if name == "fib" then
        savedFib := some (inp, optCert, rcCert13)

  match savedFib with
  | some s => pure s
  | none => throw (IO.userError "internal: fib case was not recorded")

/-! ## Part 2: `rbp` Reclaim (14 Allocatable GPRs vs 13 GPRs) on Register-Pressure Benchmarks -/

private def v (n : Nat) : Lir.Arg := .v n
private def imm (w : Nat) : Lir.Arg := .imm (UInt64.ofNat w)
private def addStmt (d : Nat) (a b : Lir.Arg) : Lir.Stmt :=
  .assign d (.bin .add .w64 a b)
private def xorStmt (d : Nat) (a b : Lir.Arg) : Lir.Stmt :=
  .assign d (.bin .xor .w64 a b)
private def subStmt (d : Nat) (a b : Lir.Arg) : Lir.Stmt :=
  .assign d (.bin .sub .w64 a b)

/-- Helper function `mix(x) = ((x * 3) ^ 17) + 5` (clobbers caller-saved registers
under the default SysV/internal calling convention). -/
private def mixFunc : Lir.Func := {
  name := "mix"
  params := [0]
  results := 1
  conv := .internal
  blocks := #[
    { body := #[
        .assign 1 (.bin .mul .w64 (v 0) (imm 3)),
        xorStmt 2 (v 1) (imm 17),
        addStmt 3 (v 2) (imm 5)
      ]
      term := .ret [v 3] }
  ]
}

/-- **Benchmark A (`callee-save-5-live`)**: holds 5 distinct values live across two
helper calls (`mix`). With 13 GPRs only 4 callee-saved registers (`rbx, r12, r13, r14`)
are available, forcing at least 1 stack spill; with 14 GPRs (`rbp` reclaimed), all 5
live values fit in callee-saved registers with 0 spills! -/
private def calleeSave5LiveProg : Lir.Program := {
  main := 0
  funcs := #[
    { name := "callee_save_5"
      params := [0, 1, 2, 3, 4]
      results := 1
      conv := .sysvExport "cx_callee_save_5"
      blocks := #[
        { body := #[
            addStmt 10 (v 0) (imm 11),
            addStmt 11 (v 1) (imm 22),
            addStmt 12 (v 2) (imm 33),
            addStmt 13 (v 3) (imm 44),
            addStmt 14 (v 4) (imm 55),
            .call [20] 1 [v 10],
            addStmt 21 (v 20) (v 11),
            .call [22] 1 [v 21],
            addStmt 30 (v 10) (v 11),
            addStmt 31 (v 30) (v 12),
            addStmt 32 (v 31) (v 13),
            addStmt 33 (v 32) (v 14),
            addStmt 34 (v 33) (v 22)
          ]
          term := .ret [v 34] }
      ] },
    mixFunc
  ]
}

/-- **Benchmark B (`callee-save-5-loop`)**: loop of `n` iterations calling `mix` inside
the loop body while carrying 5 live values (loop counter + 4 accumulators) across every
call. Reclaiming `rbp` eliminates stack spill/reload traffic inside the hot loop! -/
private def calleeSave5LoopProg : Lir.Program := {
  main := 0
  funcs := #[
    { name := "callee_save_5_loop"
      params := [0, 1, 2, 3, 4]
      results := 1
      conv := .sysvExport "cx_callee_save_5_loop"
      blocks := #[
        { body := #[]
          term := .jump { target := 1, args := [v 0, v 1, v 2, v 3, v 4] } },
        { params := [10, 11, 12, 13, 14]
          body := #[]
          term := .br .eq .w64 (v 10) (imm 0)
            { target := 3, args := [] }
            { target := 2, args := [] } },
        { body := #[
            .call [20] 1 [v 11],
            addStmt 21 (v 11) (v 20),
            xorStmt 22 (v 12) (v 21),
            addStmt 23 (v 13) (v 22),
            addStmt 24 (v 14) (v 23),
            subStmt 25 (v 10) (imm 1)
          ]
          term := .jump { target := 1, args := [v 25, v 21, v 22, v 23, v 24] } },
        { body := #[
            addStmt 30 (v 11) (v 12),
            addStmt 31 (v 30) (v 13),
            addStmt 32 (v 31) (v 14)
          ]
          term := .ret [v 32] }
      ] },
    mixFunc
  ]
}

/-- **Benchmark C (`pressure-14-live`)**: holds 14 genuinely live, non-foldable values
(`v 10..23`) simultaneously across arithmetic (requiring all 14 GPRs to stay spill-free),
plus 5 values (`v 10..14`) live across a helper call! -/
private def pressure14LiveProg : Lir.Program := {
  main := 0
  funcs := #[
    { name := "pressure_14_live"
      params := [0, 1, 2, 3, 4]
      results := 1
      conv := .sysvExport "cx_pressure_14"
      blocks := #[
        { body := #[
            xorStmt 10 (v 0) (imm 11),
            xorStmt 11 (v 1) (imm 22),
            xorStmt 12 (v 2) (imm 33),
            xorStmt 13 (v 3) (imm 44),
            xorStmt 14 (v 4) (imm 55),
            xorStmt 15 (v 10) (v 11),
            xorStmt 16 (v 11) (v 12),
            xorStmt 17 (v 12) (v 13),
            xorStmt 18 (v 13) (v 14),
            xorStmt 19 (v 14) (v 10),
            xorStmt 20 (v 15) (imm 71),
            xorStmt 21 (v 16) (imm 83),
            xorStmt 22 (v 17) (imm 97),
            xorStmt 23 (v 18) (imm 101),
            xorStmt 30 (v 23) (v 10),
            xorStmt 31 (v 30) (v 22),
            xorStmt 32 (v 31) (v 11),
            xorStmt 33 (v 32) (v 21),
            xorStmt 34 (v 33) (v 12),
            xorStmt 35 (v 34) (v 20),
            xorStmt 36 (v 35) (v 13),
            xorStmt 37 (v 36) (v 19),
            xorStmt 38 (v 37) (v 14),
            xorStmt 39 (v 38) (v 18),
            xorStmt 40 (v 39) (v 15),
            xorStmt 41 (v 40) (v 17),
            xorStmt 42 (v 41) (v 16),
            .call [50] 1 [v 42],
            xorStmt 51 (v 50) (v 10),
            xorStmt 52 (v 51) (v 11),
            xorStmt 53 (v 52) (v 12),
            xorStmt 54 (v 53) (v 13),
            xorStmt 55 (v 54) (v 14)
          ]
          term := .ret [v 55] }
      ] },
    mixFunc
  ]
}

private def wordReps (n : Nat) : Lir.FunId → Option (List Xv.Stacking.ArgRep)
  | 0 => some (List.replicate n .word)
  | _ => none

private def testProv : X86.ELF.Provenance :=
  .ixir1Policy (IxCC.Ixon.Address.replicate 0x55) 1 1

private def evalLirWord (p : Lir.Program) (args : List Nat) : IO X86.Word := do
  let emptyMem : X86.Memory :=
    { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }
  match Lir.eval p 100000 (args.map UInt64.ofNat) emptyMem 0x10000 with
  | .ok ([w], _) => pure w
  | _ => throw (IO.userError "evalLirWord did not return a single word")

private def measurePressureOne (tools : IxCCTests.Backend.Native.Tools)
    (name : String) (prog : Lir.Program) (sym : String) (args : List Nat) : IO Unit := do
  need prog.wellFormed s!"{name}: Lir program not wellFormed: {prog.check}"
  let expectedWord ← evalLirWord prog args
  let (xv, _) ← IO.ofExcept <| (Xv.Select.run prog).mapError fun e => s!"{name}: select: {e.reason}"

  let env13 : Xv.Xl.Env := { allowRbp := false }
  let env14 : Xv.Xl.Env := { allowRbp := true }
  let cfg13 : Backend.Config :=
    { provenance := testProv, reps := wordReps args.length, env := env13 }
  let cfg14 : Backend.Config :=
    { provenance := testProv, reps := wordReps args.length, env := env14 }

  -- IRC Graph Coloring & LinearScan: 13 GPR vs 14 GPR
  let alloc13 ← IO.ofExcept (Xv.Alloc.run env13 xv)
  let alloc14 ← IO.ofExcept (Xv.Alloc.run env14 xv)
  let ls13 ← IO.ofExcept (Xv.Alloc.runLinearScan env13 xv)
  let ls14 ← IO.ofExcept (Xv.Alloc.runLinearScan env14 xv)

  -- Verify rbp IS used under 14 GPR and NOT used under 13 GPR
  need (!anyUsesRbp alloc13.program) s!"{name}: 13-reg IRC unexpectedly used rbp"
  need (anyUsesRbp alloc14.program) s!"{name}: 14-reg IRC did not use rbp"
  need (!anyUsesRbp ls13.program) s!"{name}: 13-reg LinearScan unexpectedly used rbp"
  need (anyUsesRbp ls14.program) s!"{name}: 14-reg LinearScan did not use rbp"

  -- Verify Validate rejects the 14-reg allocation when allowRbp = false, accepts when true
  need (Xv.Validate.program env14 xv alloc14.outs).isOk
    s!"{name}: Validate(allowRbp=true) rejected 14-reg IRC allocation"
  need (!(Xv.Validate.program env13 xv alloc14.outs).isOk)
    s!"{name}: Validate(allowRbp=false) accepted 14-reg IRC allocation!"

  -- Verify Stacking saves rbp when used
  let mainLayout14 := Xv.Stacking.FrameLayout.produce alloc14.program.funcs[0]!.facts
  need (mainLayout14.saved.contains .rbp) s!"{name}: Stacking did not save rbp in frame layout"

  -- Emit certified ELF64 objects
  let art13 ← IO.ofExcept <| (Backend.emit alloc13.program cfg13).mapError toString
  let art14 ← IO.ofExcept <| (Backend.emit alloc14.program cfg14).mapError toString
  let artLs14 ← IO.ofExcept <| (Backend.emit ls14.program cfg14).mapError toString

  -- Verify native x86-64 execution + callee-saved register preservation (`ok == true` checks rbp!)
  let lineArg := s!"1048576 " ++ String.intercalate " " (args.map toString)
  let exe13 ← IxCCTests.Backend.Native.link tools s!"{name}-irc13" art13.object sym
  let exe14 ← IxCCTests.Backend.Native.link tools s!"{name}-irc14" art14.object sym
  let exeLs14 ← IxCCTests.Backend.Native.link tools s!"{name}-ls14" artLs14.object sym
  let [r13] ← IxCCTests.Backend.Native.run exe13 [lineArg]
    | throw (IO.userError s!"{name}: irc13 bad native line count")
  let [r14] ← IxCCTests.Backend.Native.run exe14 [lineArg]
    | throw (IO.userError s!"{name}: irc14 bad native line count")
  let [rLs14] ← IxCCTests.Backend.Native.run exeLs14 [lineArg]
    | throw (IO.userError s!"{name}: ls14 bad native line count")

  for (tag, res) in [("irc13", r13), ("irc14", r14), ("ls14", rLs14)] do
    need (res.status == 0) s!"{name}/{tag}: nonzero status {res.status}"
    need res.ok s!"{name}/{tag}: callee-saved register (incl. rbp) or rsp corrupted!"
    need (res.value == expectedWord)
      s!"{name}/{tag}: value mismatch expected={expectedWord} got={res.value}"

  -- Typed & byte x86 step counts
  let runSteps (art : Backend.Artifact) : IO (Nat × Nat) := do
    let mem := IxCCTests.Backend.machineMemory 0 IxCCTests.Backend.defaultBudget
    let sh0 : IxCCTests.Backend.Shadow := { base := mem }
    let core0 := IxCCTests.Backend.entryCore sh0.memory (args.map UInt64.ofNat)
    let tr := IxCCTests.Backend.runTyped art.checked core0 sh0 (1 <<< 24)
    need (tr.machine.status == .halted 0 && tr.machine.core.readReg .rdx == expectedWord)
      s!"{name}: typed machine mismatch"
    need (IxCCTests.Backend.sentinels.all fun (r, val) => tr.machine.core.readReg r == val)
      s!"{name}: typed machine clobbered callee-saved sentinel!"
    let base : X86.Word := 0x400000
    let some text := X86.ELFRead.text? art.object | throw (IO.userError s!"{name}: missing text")
    let some off := X86.ELF.symbol? art.object sym <|> X86.ELF.entry? art.object sym
      | throw (IO.userError s!"{name}: missing symbol {sym}")
    let br := IxCCTests.Backend.runBytes text base ⟨core0, base + UInt64.ofNat off, {}⟩
      sh0 IxCCTests.Backend.retSentinel (1 <<< 24)
    match br.result with
    | .ok st =>
        need (st.rip == IxCCTests.Backend.retSentinel) s!"{name}: byte machine did not return"
        need (st.core.readReg .rax == 0 && st.core.readReg .rdx == expectedWord)
          s!"{name}: byte machine mismatch"
        need (IxCCTests.Backend.sentinels.all fun (r, val) => st.core.readReg r == val)
          s!"{name}: byte machine clobbered callee-saved sentinel!"
    | .error f => throw (IO.userError s!"{name}: byte machine fault {repr f}")
    pure (tr.steps, br.steps)

  let (t13, b13) ← runSteps art13
  let (t14, b14) ← runSteps art14

  let sp13 := countSpillSlots alloc13.program
  let sp14 := countSpillSlots alloc14.program
  let lsSp13 := countSpillSlots ls13.program
  let lsSp14 := countSpillSlots ls14.program
  need (sp14 < sp13) s!"{name}: expected IRC 14-reg spills ({sp14}) < 13-reg spills ({sp13})"
  need (lsSp14 < lsSp13)
    s!"{name}: expected LinearScan 14-reg spills ({lsSp14}) < 13-reg spills ({lsSp13})"

  let sz13 := art13.encoded.text.size
  let sz14 := art14.encoded.text.size
  let fr13 := totalFrameBytes alloc13.program
  let fr14 := totalFrameBytes alloc14.program
  printlnFlush s!"  [pressure] {name}: val={expectedWord.toNat} | \
    IRC spills {sp13}→{sp14}, LS spills {lsSp13}→{lsSp14} | \
    frame {fr13}→{fr14}B | text {sz13}→{sz14}B ({pctDelta sz13 sz14}) | \
    typed {t13}→{t14} ({pctDelta t13 t14}) | bytes {b13}→{b14} ({pctDelta b13 b14})"

private def runRbpBenchmarks (work : FilePath) : IO Unit := do
  printlnFlush "=== Part 2: Reclaiming rbp (14 Allocatable GPRs vs 13 GPRs) ==="
  let bTools : IxCCTests.Backend.Native.Tools := { work := work / "rbp-pressure" }
  IO.FS.createDirAll bTools.work
  measurePressureOne bTools "callee-save-5-live" calleeSave5LiveProg "cx_callee_save_5"
    [7, 13, 19, 23, 29]
  measurePressureOne bTools "callee-save-5-loop" calleeSave5LoopProg "cx_callee_save_5_loop"
    [40, 3, 5, 7, 11]
  measurePressureOne bTools "pressure-14-live" pressure14LiveProg "cx_pressure_14"
    [5, 11, 17, 23, 31]

/-! ## Part 3: Tamper & Negative Controls -/

private def mutateLirReturn (p : Lir.Program) : Lir.Program :=
  let funcs := p.funcs.map fun f =>
    let blocks := f.blocks.map fun b =>
      match b.term with
      | .ret [_] => { b with term := .ret [.imm 999999] }
      | other => { b with term := other }
    { f with blocks }
  { p with funcs }

/-- Replace the first step of `t` that `f` rewrites. -/
private def tamperFirst (f : Lir.Opt.Step → Option Lir.Opt.Step) (t : Lir.Opt.Trace) :
    Option Lir.Opt.Trace :=
  match t with
  | [] => none
  | s :: rest =>
      match f s with
      | some s' => some (s' :: rest)
      | none => (tamperFirst f rest).map (s :: ·)

/-- Tampered variants of a trace, each named: a moved site, a wrong availability map, an
availability row with no earlier parent, a wrong plan, a wrong patch. -/
private def tamperTraces (t : Lir.Opt.Trace) : List (String × Option Lir.Opt.Trace) :=
  [("a moved site", tamperFirst (fun
      | .mergeJump fi a b => some (.mergeJump fi (a + 100000) b)
      | .inlineCall fi blk pos => some (.inlineCall fi blk (pos + 100000))
      | .ifConv fi b av => some (.ifConv fi (b + 100000) av)
      | .unroll fi h U => some (.unroll fi (h + 100000) U)
      | _ => none) t),
   ("a wrong availability map", tamperFirst (fun
      | .ifConv fi b av =>
        some (.ifConv fi b (av.map fun r => { r with runs := r.runs ++ [.lit 999999] }))
      | _ => none) t),
   ("an availability row stated against itself", tamperFirst (fun
      | .ifConv fi b (r :: rs) => some (.ifConv fi b ({ r with parent := some 0 } :: rs))
      | _ => none) t),
   ("a wrong plan", tamperFirst (fun
      | .check fi pt _ => some (.check fi pt { blocks := #[] })
      | _ => none) t),
   ("a wrong patch", tamperFirst (fun
      | .check fi pt pl => some (.check fi
          { pt with blocks := pt.blocks.map fun (l, b) =>
              match b.term with
              | .ret [_] => (l, { b with term := .ret [.imm 999999] })
              | _ => (l, { b with term := .fail .natOverflow }) } pl)
      | _ => none) t)]

private def runTamperControls (inp : Recheck.Input) (optCert : OptReplayCert)
    (rcCert : RcOptReplayCert) : IO Unit := do
  printlnFlush "=== Part 3: Tamper & Negative Controls ==="
  let cfg := ({} : Recheck.Config).forInput inp

  -- 1. Tampered optimisation traces are refused by runOpt / runOptRc: a site moved off its
  --    proved transform's applicability, a validated replacement under a wrong plan, and a
  --    validated replacement whose patch is not the candidate its plan validates.
  for (what, bad?) in tamperTraces optCert.trace do
    match bad? with
    | none => printlnFlush s!"  (no {what} step in the zero-RC trace)"
    | some t =>
        need (!(runOpt cfg inp.program { optCert with trace := t }).isOk)
          s!"tamper: runOpt accepted a trace with {what}!"
  for (what, bad?) in tamperTraces rcCert.trace do
    match bad? with
    | none => printlnFlush s!"  (no {what} step in the plain-RC trace)"
    | some t =>
        need (!(runOptRc cfg inp.program { rcCert with trace := t }).isOk)
          s!"tamper: runOptRc accepted a trace with {what}!"

  -- 2. The certificate file reads back to the same trace and re-encodes to the same bytes; a
  --    file with a changed magic, version or route byte, truncated, or with a trailing byte is
  --    refused, and one with a body byte altered is refused or reads as another certificate.
  let bytes := optCert.toBytes
  let rcBytes := rcCert.toBytes
  need (match OptReplayCert.ofBytes bytes with
      | .ok c => c.trace == optCert.trace && c.toBytes == bytes
      | .error _ => false)
    "tamper: the zero-RC certificate file does not read back"
  need (match RcOptReplayCert.ofBytes rcBytes with
      | .ok c => c.trace == rcCert.trace && c.toBytes == rcBytes
      | .error _ => false)
    "tamper: the plain-RC certificate file does not read back"
  let flip := fun (i : Nat) => bytes.set! i (bytes.get! i ^^^ 0x01)
  let refusedMutants : List (String × ByteArray) :=
    [("a changed magic byte", flip 0), ("a changed version byte", flip 4),
     ("the rc-opt route byte", bytes.set! 5 X86.Exe.Cert.Route.rcOpt.toUInt8),
     ("a truncated file", bytes.extract 0 (bytes.size - 1)), ("a trailing byte", bytes.push 0)]
  for (what, bad) in refusedMutants do
    need (!(OptReplayCert.ofBytes bad).isOk) s!"tamper: a file with {what} was read"
  let bodyMutants : List (String × ByteArray) :=
    (List.range 8).map fun k =>
      let i := 6 + (bytes.size - 6) / 8 * k
      (s!"byte {i} altered", flip i)
  for (what, bad) in bodyMutants do
    match OptReplayCert.ofBytes bad with
    | .error _ => pure ()
    | .ok c =>
      need (c.toBytes != bytes) s!"tamper: {what} read as the original certificate"
      if (runOpt cfg inp.program c).isOk then
        printlnFlush s!"  ({what}: read as another certificate the checker accepts)"

  -- 4. Reserved register controls: rsp and r15 ALWAYS rejected even when allowRbp = true;
  --    rbp rejected under default allowRbp = false and accepted under allowRbp = true.
  let env13 : Xv.Xl.Env := { allowRbp := false }
  let env14 : Xv.Xl.Env := { allowRbp := true }
  need (!Xv.Validate.allocatableIn env14 .rsp) "tamper: rsp was allocatable under allowRbp=true!"
  need (!Xv.Validate.allocatableIn env14 .r15) "tamper: r15 was allocatable under allowRbp=true!"
  need (!Xv.Validate.allocatableIn env13 .rbp) "tamper: rbp was allocatable under allowRbp=false!"
  need (Xv.Validate.allocatableIn env14 .rbp) "tamper: rbp was NOT allocatable under allowRbp=true!"

  let mkXlWithReg (r : X86.GPR) : Xv.LProgram := {
    main := 0
    funcs := #[{
      name := "f"
      params := [.reg .rdi]
      results := 1
      conv := .sysvExport "cx_f"
      blocks := #[{
        body := #[.move (.reg r) (.reg .rdi), .move (.reg .rax) (.reg r)]
        term := .ret [.reg .rax]
      }]
    }]
  }
  let checkStacking (env : Xv.Xl.Env) (r : X86.GPR) : Bool :=
    let xl := mkXlWithReg r
    let layouts := Xv.Stacking.produce xl
    (Xv.Stacking.run xl layouts (wordReps 1) env).isOk
  need (!checkStacking env14 .rsp) "tamper: Stacking(allowRbp=true) accepted rsp!"
  need (!checkStacking env14 .r15) "tamper: Stacking(allowRbp=true) accepted r15!"
  need (!checkStacking env13 .rbp) "tamper: Stacking(allowRbp=false) accepted rbp!"
  need (checkStacking env14 .rbp) "tamper: Stacking(allowRbp=true) rejected valid rbp!"

  let simpleLir : Lir.Program := {
    main := 0
    funcs := #[{
      name := "id"
      params := [0]
      results := 1
      conv := .sysvExport "cx_id"
      blocks := #[{
        body := #[addStmt 1 (v 0) (imm 1)]
        term := .ret [v 1]
      }]
    }]
  }
  let (simpleXv, _) ← IO.ofExcept <| (Xv.Select.run simpleLir).mapError fun e => e.reason
  let goodAlloc ← IO.ofExcept (Xv.Alloc.run env14 simpleXv)
  let tamperReg (r : X86.GPR) : List Xv.Alloc.Output :=
    goodAlloc.outs.map fun o =>
      { o with blocks := o.blocks.map fun b =>
          { b with locs := b.locs.map fun ls => ls.map fun _ => .reg r } }
  need (!(Xv.Validate.program env14 simpleXv (tamperReg .rsp)).isOk)
    "tamper: Validate(allowRbp=true) accepted .rsp allocation!"
  need (!(Xv.Validate.program env14 simpleXv (tamperReg .r15)).isOk)
    "tamper: Validate(allowRbp=true) accepted .r15 allocation!"

  printlnFlush "  All 14 negative/tamper controls passed (rejected as expected)."

/-! ## Part 4: Zero-byte Jump Fallthrough (`BlockEnc.jmpFall`) Compile-Time Checks -/

private def addRaxRdi : X86.Instr :=
  .op { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rdi]

private def jmpFallProg : X86.Program := {
  entry := 0
  blocks := #[
    { instructions := #[addRaxRdi], terminator := .jump 1 },
    { instructions := #[addRaxRdi], terminator := .ret }
  ]
}

private def jmpFallEmptyProg : X86.Program := {
  entry := 0
  blocks := #[
    { instructions := #[], terminator := .jump 1 },
    { instructions := #[addRaxRdi], terminator := .ret }
  ]
}

private def jmpFallNonAdjProg : X86.Program := {
  entry := 0
  blocks := #[
    { instructions := #[addRaxRdi], terminator := .jump 2 },
    { instructions := #[addRaxRdi], terminator := .ret },
    { instructions := #[addRaxRdi], terminator := .ret }
  ]
}

private def jmpFallUnalignedOk : Bool :=
  let opts : X86.Layout.LayoutOpts := { relaxShort := true }
  let plan := X86.Layout.planCompact jmpFallProg (fun _ => false) opts
  let planK := X86.Layout.planCompactK jmpFallProg (fun _ => false) opts
  plan == planK &&
  (plan.at 0).jmpFall && !(plan.at 0).jmpShort && (plan.at 1).padBefore == 0 &&
  match jmpFallProg.checkK with
  | .error _ => false
  | .ok checked =>
    match X86.StreamCompact.encodeWith checked plan,
          X86.StreamCompact.encodeKWith checked planK with
    | .ok c1, .ok c2 =>
      let instrBytes := X86.Stream.instructionSize addRaxRdi
      let expectedSize := instrBytes + instrBytes + 1
      let text := c1.output.text
      -- 0 bytes for `.jump 1`: total text is instr0 + instr1 + ret (no `eb 00`).
      c1.output.text == c2.output.text && c1.output.blockOffsets == c2.output.blockOffsets &&
      c1.output.relocations == c2.output.relocations && text.size == expectedSize &&
      X86.StreamCompact.checkWith jmpFallProg plan c1.output &&
      X86.StreamCompact.checkWithIndexed jmpFallProg plan c1.output &&
      X86.StreamCompact.checkWithK jmpFallProg plan c1.output &&
      X86.StreamCompact.checkWithStreamK jmpFallProg plan c1.output &&
      (let retAddr : X86.Word := 0x9000
       let base : X86.Word := 0x1000
       let rsp0 : X86.Word := 0x4000
       let mem0 : X86.Memory :=
         ({ bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true } :
           X86.Memory).write64 rsp0 retAddr
       let core0 : X86.Core :=
         (({ registers := fun _ => 0, xmms := fun _ => 0, memory := mem0 } : X86.Core).setReg
           .rsp rsp0 |>.setReg .rax 10 |>.setReg .rdi 7)
       let typed := X86.runFrom X86.Runtime.rejecting checked 16 core0
       let bytes := X86.ByteEval.run text base 3 ⟨core0, base, {}⟩
       match typed.status, bytes with
       | .halted v, .ok st =>
         v == 24 && st.rip == retAddr && st.core.readReg .rax == 24 &&
         st.core.readReg .rsp == rsp0 + 8
       | _, _ => false)
    | _, _ => false

private def jmpFallOneNopProg : X86.Program := {
  entry := 0
  blocks := #[
    { instructions := #[addRaxRdi, addRaxRdi, addRaxRdi], terminator := .jump 1 },
    { instructions := #[addRaxRdi], terminator := .ret }
  ]
}

private def jmpFallAlignedOk : Bool :=
  let opts : X86.Layout.LayoutOpts := { relaxShort := true, alignLoops := true, alignBytes := 16 }
  let aligned : Nat → Bool := fun i => i == 1
  -- Block 0 is 3B, so falling through to 16B-aligned block 1 would cross 13B (2 NOPs);
  -- `skipFallForAlign` emits a 2-byte `jmp rel8` over the 11B pad.
  let plan := X86.Layout.planCompact jmpFallProg aligned opts
  let planK := X86.Layout.planCompactK jmpFallProg aligned opts
  let pad1 := (plan.at 1).padBefore
  plan == planK &&
  !(plan.at 0).jmpFall && (plan.at 0).jmpShort &&
  pad1 == 11 &&
  X86.Compact.blockStartWith jmpFallProg plan 1 % 16 == 0 &&
  match jmpFallProg.checkK with
  | .error _ => false
  | .ok checked =>
    match X86.StreamCompact.encodeWith checked plan,
          X86.StreamCompact.encodeKWith checked planK with
    | .ok c1, .ok c2 =>
      let text := c1.output.text
      c1.output.text == c2.output.text && c1.output.blockOffsets == c2.output.blockOffsets &&
      c1.output.relocations == c2.output.relocations &&
      X86.StreamCompact.checkWithStreamK jmpFallProg plan c1.output &&
      (let retAddr : X86.Word := 0x9000
       let base : X86.Word := 0x1000
       let rsp0 : X86.Word := 0x4000
       let mem0 : X86.Memory :=
         ({ bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true } :
           X86.Memory).write64 rsp0 retAddr
       let core0 : X86.Core :=
         (({ registers := fun _ => 0, xmms := fun _ => 0, memory := mem0 } : X86.Core).setReg
           .rsp rsp0 |>.setReg .rax 10 |>.setReg .rdi 7)
       let typed := X86.runFrom X86.Runtime.rejecting checked 16 core0
       let bytes := X86.ByteEval.run text base 4 ⟨core0, base, {}⟩
       match typed.status, bytes with
       | .halted v, .ok st =>
         v == 24 && st.rip == retAddr && st.core.readReg .rax == 24 &&
         st.core.readReg .rsp == rsp0 + 8
       | _, _ => false)
    | _, _ => false

private def jmpFallAlignedOneNopOk : Bool :=
  let opts : X86.Layout.LayoutOpts := { relaxShort := true, alignLoops := true, alignBytes := 16 }
  let aligned : Nat → Bool := fun i => i == 1
  -- Block 0 is 9B, so 16B alignment of block 1 needs a single 7B NOP; keep zero-byte fallthrough.
  let plan := X86.Layout.planCompact jmpFallOneNopProg aligned opts
  let planK := X86.Layout.planCompactK jmpFallOneNopProg aligned opts
  let pad1 := (plan.at 1).padBefore
  plan == planK &&
  (plan.at 0).jmpFall && !(plan.at 0).jmpShort &&
  pad1 == 7 && (X86.Compact.nopLengths pad1).length == 1 &&
  X86.Compact.blockStartWith jmpFallOneNopProg plan 1 % 16 == 0 &&
  match jmpFallOneNopProg.checkK with
  | .error _ => false
  | .ok checked =>
    match X86.StreamCompact.encodeWith checked plan,
          X86.StreamCompact.encodeKWith checked planK with
    | .ok c1, .ok c2 =>
      let text := c1.output.text
      c1.output.text == c2.output.text && c1.output.blockOffsets == c2.output.blockOffsets &&
      c1.output.relocations == c2.output.relocations &&
      X86.StreamCompact.checkWithStreamK jmpFallOneNopProg plan c1.output &&
      (let retAddr : X86.Word := 0x9000
       let base : X86.Word := 0x1000
       let rsp0 : X86.Word := 0x4000
       let mem0 : X86.Memory :=
         ({ bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true } :
           X86.Memory).write64 rsp0 retAddr
       let core0 : X86.Core :=
         (({ registers := fun _ => 0, xmms := fun _ => 0, memory := mem0 } : X86.Core).setReg
           .rsp rsp0 |>.setReg .rax 10 |>.setReg .rdi 7)
       let typed := X86.runFrom X86.Runtime.rejecting checked 16 core0
       let bytes := X86.ByteEval.run text base 6 ⟨core0, base, {}⟩
       match typed.status, bytes with
       | .halted v, .ok st =>
         v == 38 && st.rip == retAddr && st.core.readReg .rax == 38 &&
         st.core.readReg .rsp == rsp0 + 8
       | _, _ => false)
    | _, _ => false

private def jmpFallNegativeControlsOk : Bool :=
  let opts : X86.Layout.LayoutOpts := { relaxShort := true }
  -- 1. Empty block ending in `.jump 1`: planner must not set `jmpFall`;
  -- validators reject forged `jmpFall := true`.
  let emptyPlan := X86.Layout.planCompact jmpFallEmptyProg (fun _ => false) opts
  let emptyPlanK := X86.Layout.planCompactK jmpFallEmptyProg (fun _ => false) opts
  let emptyPlannerSafe := !(emptyPlan.at 0).jmpFall && !(emptyPlanK.at 0).jmpFall
  let forgedEmptyPlan : X86.Compact.EncodingPlan := { blocks := #[{ jmpFall := true }, {}] }
  let emptyRejected :=
    match jmpFallEmptyProg.checkK with
    | .error _ => false
    | .ok checked =>
      match X86.EncodeCompact.encodeKWith checked forgedEmptyPlan with
      | .error _ => true
      | .ok out =>
        !X86.StreamCompact.checkWith jmpFallEmptyProg forgedEmptyPlan out &&
        !X86.StreamCompact.checkWithIndexed jmpFallEmptyProg forgedEmptyPlan out &&
        !X86.StreamCompact.checkWithK jmpFallEmptyProg forgedEmptyPlan out &&
        !X86.StreamCompact.checkWithStreamK jmpFallEmptyProg forgedEmptyPlan out
  -- 2. Non-adjacent target (`.jump 2` from block 0): planner must not set `jmpFall`;
  -- validators reject forged `jmpFall := true`.
  let nonAdjPlan := X86.Layout.planCompact jmpFallNonAdjProg (fun _ => false) opts
  let nonAdjPlanK := X86.Layout.planCompactK jmpFallNonAdjProg (fun _ => false) opts
  let nonAdjPlannerSafe := !(nonAdjPlan.at 0).jmpFall && !(nonAdjPlanK.at 0).jmpFall
  let forgedNonAdjPlan : X86.Compact.EncodingPlan := { blocks := #[{ jmpFall := true }, {}, {}] }
  let nonAdjRejected :=
    match jmpFallNonAdjProg.checkK with
    | .error _ => false
    | .ok checked =>
      match X86.EncodeCompact.encodeKWith checked forgedNonAdjPlan with
      | .error _ => true
      | .ok out =>
        !X86.StreamCompact.checkWith jmpFallNonAdjProg forgedNonAdjPlan out &&
        !X86.StreamCompact.checkWithIndexed jmpFallNonAdjProg forgedNonAdjPlan out &&
        !X86.StreamCompact.checkWithK jmpFallNonAdjProg forgedNonAdjPlan out &&
        !X86.StreamCompact.checkWithStreamK jmpFallNonAdjProg forgedNonAdjPlan out
  emptyPlannerSafe && emptyRejected && nonAdjPlannerSafe && nonAdjRejected

private def _guard_1 (_ : Unit) : Bool :=
  jmpFallUnalignedOk = true
private def _guard_2 (_ : Unit) : Bool :=
  jmpFallAlignedOk = true
private def _guard_3 (_ : Unit) : Bool :=
  jmpFallAlignedOneNopOk = true
private def _guard_4 (_ : Unit) : Bool :=
  jmpFallNegativeControlsOk = true

def runAll : IO Unit := do
  let work : FilePath := "/tmp/ixcc-perfw3-work"
  IO.FS.createDirAll work
  runRbpBenchmarks work
  let (fibInp, fibOptCert, fibRcCert) ← runOptReplayBenchmarks work
  runTamperControls fibInp fibOptCert fibRcCert
  printlnFlush "=== PerfW3Tests: ALL CHECKS PASSED ==="


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.PerfW3Tests"
  r.check "L836" (_guard_1 ())
  r.check "L837" (_guard_2 ())
  r.check "L838" (_guard_3 ())
  r.check "L839" (_guard_4 ())
  r.finish

end IxCCTests.X86.PerfW3Tests

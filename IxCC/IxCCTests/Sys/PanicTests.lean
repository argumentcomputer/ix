import IxCC.Sys.Panic.Proof
import IxCC.Tool.DeclineCensus

/-!
# Panic-as-Event (`D-P6a`) & Automated Decline Census Tests (`IxCCTests.Sys.PanicTests`)

Exercises:
1. `PanicComp` under `PanicPolicy.abort` vs `PanicPolicy.continue` (panic-free, single-panic,
   chained multi-panic, `listGetBang`, `arrayGetBang`, `assertOrPanic`, continuation
   non-execution, and kernel-value preservation).
2. `IxCC.Sys.Prog` bridge (`panicAbortProg`, `withPanicAbort`, `runPanicInProg`, `PanicProg`)
   verified via concrete `Prog.next` traces and `UsesOnly` confinement.
3. `IxCC.Tool.DeclineCensus` classification across `Src.Admit`, `Lam.Erase`, `Anf`, `Fir`,
   `Own`, `Rt`, downstream backend, and tooling stages, accounting invariants, diffing
   toward zero declines, and JSON/Markdown rendering.
-/

set_option autoImplicit false

namespace IxCCTests.Sys.PanicTests

open IxCC.Sys
open IxCC.Sys.Panic
open IxCC.Recheck
open IxCC.Tool.DeclineCensus

/-! ## 1. `PanicComp`: `.abort` vs `.continue` and `panicFree_policies_agree` -/

private def samplePanicFree : PanicComp Nat :=
  PanicComp.bind (PanicComp.listGetBang [10, 20, 30] 1) fun x =>
  PanicComp.bind (PanicComp.arrayGetBang #[4, 5, 6] 2) fun y =>
  PanicComp.bind (PanicComp.assertOrPanic (x + y == 26) "sum mismatch") fun _ =>
  .ret (x + y)

#guard PanicComp.pureEval samplePanicFree == 26
#guard (PanicComp.eval .continue samplePanicFree) == { outcome := .value 26, trace := [] }
#guard (PanicComp.eval .abort samplePanicFree) == { outcome := .value 26, trace := [] }
#guard (PanicComp.eval .abort samplePanicFree) == (PanicComp.eval .continue samplePanicFree)
#guard (PanicComp.eval .abort samplePanicFree).isPanicFree == true
#guard (PanicComp.eval .abort samplePanicFree).isAborted == false
#guard (PanicComp.eval .abort samplePanicFree).value? == some 26

private def sampleSinglePanic : PanicComp Nat :=
  PanicComp.bind (PanicComp.listGetBang [10, 20] 5) fun x =>
  .ret (x + 7)

#guard PanicComp.pureEval sampleSinglePanic == 7
#guard (PanicComp.eval .continue sampleSinglePanic).outcome == .value 7
#guard (PanicComp.eval .continue sampleSinglePanic).trace ==
  [⟨"index 5 out of bounds for list of length 2"⟩]
#guard (PanicComp.eval .abort sampleSinglePanic) ==
  { outcome := .aborted 101 ⟨"index 5 out of bounds for list of length 2"⟩
    trace := [⟨"index 5 out of bounds for list of length 2"⟩] }
#guard (PanicComp.eval .abort sampleSinglePanic).isAborted == true
#guard (PanicComp.eval .abort sampleSinglePanic).value? == none

private def sampleMultiPanic (extraMsg : String) : PanicComp Nat :=
  PanicComp.bind (PanicComp.assertOrPanic true "ok") fun _ =>
  PanicComp.bind (PanicComp.panicCore "first failure" (40 : Nat)) fun a =>
  PanicComp.bind (PanicComp.panicCore extraMsg (2 : Nat)) fun b =>
  .ret (a + b)

-- Under `.continue`, all panic events are recorded in order and the kernel value `42` is preserved.
#guard PanicComp.pureEval (sampleMultiPanic "second failure") == 42
#guard (PanicComp.eval .continue (sampleMultiPanic "second failure")) ==
  { outcome := .value 42
    trace := [⟨"first failure"⟩, ⟨"second failure"⟩] }

-- Under `.abort`, evaluation stops at the first panic (`exit 101`, singleton trace) and ignores the continuation.
#guard (PanicComp.eval .abort (sampleMultiPanic "second failure")) ==
  { outcome := .aborted panicExitCode ⟨"first failure"⟩
    trace := [⟨"first failure"⟩] }
#guard (PanicComp.eval .abort (sampleMultiPanic "second failure")) ==
  (PanicComp.eval .abort (sampleMultiPanic "completely different continuation"))
#guard (PanicComp.eval .abort (sampleMultiPanic "second failure")).trace.length == 1

private def sampleArrayOob : PanicComp Nat :=
  PanicComp.arrayGetBang #[1, 2, 3] 9

#guard (PanicComp.eval .abort sampleArrayOob).outcome ==
  .aborted 101 ⟨"index 9 out of bounds for array of size 3"⟩
#guard (PanicComp.eval .continue sampleArrayOob).outcome == .value 0

/-! ## 2. `IxCC.Sys.Prog` Bridge (`panicAbortProg`, `withPanicAbort`, `PanicProg`) -/

private def evBoom : PanicEvent := ⟨"division by zero"⟩
private def boomBytes : ByteArray := panicStderrBytes evBoom

#guard boomBytes.data == ("panic: division by zero\n").toUTF8.data
#guard Prog.next (panicAbortProg evBoom) [] == .request (.write Fd.stderr boomBytes)
#guard Prog.next (panicAbortProg evBoom) [.writeOk boomBytes.size] == .request (.exitGroup 101)
#guard Prog.next (panicAbortProg evBoom) [.writeOk 0] == .request (.exitGroup 101)
#guard Prog.next (panicAbortProg evBoom) [.err .epipe] == .request (.exitGroup 101)
#guard Prog.next (panicAbortProg evBoom) [.writeOk (boomBytes.size + 1)] ==
  .badAnswer (.write Fd.stderr boomBytes) (.writeOk (boomBytes.size + 1))

private def emitOkProg (n : Nat) : Prog Unit :=
  Prog.bind (Prog.write Fd.stdout (s!"ok:{n}\n").toUTF8) fun _ =>
    Prog.exitGroup 0

-- Panic-free `runPanicInProg`: `.abort` and `.continue` emit identical `stdout` + `exit(0)` traces.
#guard Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [] ==
  .request (.write Fd.stdout ("ok:26\n").toUTF8)
#guard Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [.writeOk 6] ==
  .request (.exitGroup 0)
#guard Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [] ==
  Prog.next (runPanicInProg .continue samplePanicFree emitOkProg) []
#guard Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [.writeOk 6] ==
  Prog.next (runPanicInProg .continue samplePanicFree emitOkProg) [.writeOk 6]

-- Panicking `runPanicInProg .abort`: emits `stderr` panic + `exit(101)`, never runs `emitOkProg`.
#guard Prog.next (runPanicInProg .abort (sampleMultiPanic "later") emitOkProg) [] ==
  .request (.write Fd.stderr ("panic: first failure\n").toUTF8)
#guard Prog.next (runPanicInProg .abort (sampleMultiPanic "later") emitOkProg) [.writeOk 21] ==
  .request (.exitGroup 101)

-- Under `.continue`, `runPanicInProg` preserves kernel value `42` and runs `emitOkProg 42`.
#guard Prog.next (runPanicInProg .continue (sampleMultiPanic "later") emitOkProg) [] ==
  .request (.write Fd.stdout ("ok:42\n").toUTF8)

/-- Interactive `PanicProg`: syscall before panic executes; panic under `.abort` stops before later syscalls. -/
private def interactivePanicProg : PanicProg Unit :=
  .call (.write Fd.stdout ("step1\n").toUTF8) fun _ =>
    .panicCore "boom" (99 : Nat) fun v =>
      .call (.write Fd.stdout (s!"after:{v}\n").toUTF8) fun _ =>
        .ret ()

#guard Prog.next (PanicProg.lower .abort interactivePanicProg) [] ==
  .request (.write Fd.stdout ("step1\n").toUTF8)
#guard Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6] ==
  .request (.write Fd.stderr ("panic: boom\n").toUTF8)
#guard Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6, .writeOk 12] ==
  .request (.exitGroup 101)
#guard Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6, .err .epipe] ==
  .request (.exitGroup 101)

-- Under `.continue`, `interactivePanicProg` continues with `default = 99` to `"after:99\n"`.
#guard Prog.next (PanicProg.lower .continue interactivePanicProg) [.writeOk 6] ==
  .request (.write Fd.stdout ("after:99\n").toUTF8)
#guard Prog.next (PanicProg.lower .continue interactivePanicProg) [.writeOk 6, .writeOk 9] ==
  .done

/-- Panic-free `PanicProg`: identical traces under `.abort` and `.continue`. -/
private def interactiveCleanProg : PanicProg Unit :=
  .call (.write Fd.stdout ("clean\n").toUTF8) fun _ => .ret ()

#guard Prog.next (PanicProg.lower .abort interactiveCleanProg) [] ==
  Prog.next (PanicProg.lower .continue interactiveCleanProg) []
#guard Prog.next (PanicProg.lower .abort interactiveCleanProg) [.writeOk 6] ==
  Prog.next (PanicProg.lower .continue interactiveCleanProg) [.writeOk 6]

/-- Static confinement witness: `interactivePanicProg` uses only `.write` and `.exitGroup`. -/
example (policy : PanicPolicy) :
    Prog.UsesOnly (fun t => t = .write ∨ t = .exitGroup)
      (PanicProg.lower policy interactivePanicProg) := by
  apply PanicProg.usesOnly_lower policy (Or.inl rfl) (Or.inr rfl)
  exact ⟨Or.inl rfl, fun _ _ => ⟨Or.inl rfl, fun _ => trivial⟩⟩

/-! ## 3. `IxCC.Tool.DeclineCensus`: Classification, Accounting, Diffing & Rendering -/

#guard classifyStageCode .admit "relevant-axiom" == .admit
#guard classifyStageCode .admit "unsafe" == .admit
#guard classifyStageCode .ingress "decode" == .admit
#guard classifyStageCode .erase "erase-recursor" == .erase
#guard classifyStageCode .anf "anf.entry" == .anf
#guard classifyStageCode .anf "defun.captures" == .anf
#guard classifyStageCode .fir "fir.closures" == .fir
#guard classifyStageCode .fir "own.borrow-escape" == .own
#guard classifyStageCode .rt "rt.fnparam" == .rt
#guard classifyStageCode .rt "rt.dispatch" == .rt
#guard classifyStageCode .select "select.call" == .backend
#guard classifyStageCode .alloc "alloc.reg" == .backend
#guard classifyStageCode .stacking "stacking.symbols" == .backend
#guard classifyStageCode .x86 "x86.check" == .backend
#guard classifyStageCode .elf "elf.check" == .backend
#guard classifyStageCode .exe "exe.entry" == .backend
#guard classifyStageCode .cert "cert.parse" == .tooling
#guard classifyStageCode .cli "cli.args" == .tooling

private def sampleDeclOutcomesBefore : List DeclOutcome :=
  [ .compiled "App.main"
  , .compiled "App.helper"
  , .declined (DeclineEntry.ofErr "App.badAxiom"
      { stage := .admit, code := "relevant-axiom", message := "uses classical choice" })
  , .declined (DeclineEntry.ofErr "App.badRec"
      { stage := .erase, code := "erase-recursor", message := "unsupported motive" })
  , .declined (DeclineEntry.ofClosures "App.badClosure"
      "defun.captures: capture limit exceeded")
  , .declined (DeclineEntry.ofOwn "App.badOwn" "borrow-escape" "borrowed value escapes")
  , .declined (DeclineEntry.ofErr "App.badRt"
      { stage := .rt, code := "rt.fnparam", message := "root takes function param" })
  , .declined (DeclineEntry.ofErr "App.badSel"
      { stage := .select, code := "select.call", message := "unsupported call form" })
  , .declined (DeclineEntry.ofErr "App.badAxiom2"
      { stage := .admit, code := "relevant-axiom", message := "uses classical epsilon" })
  ]

private def censusBefore : DeclineCensus :=
  DeclineCensus.ofOutcomes sampleDeclOutcomesBefore

#guard censusBefore.totalDecls == 9
#guard censusBefore.compiledCount == 2
#guard censusBefore.declinedCount == 7
#guard censusBefore.compiledCount + censusBefore.declinedCount == censusBefore.totalDecls
#guard sumCategoryCounts censusBefore.byCategory == censusBefore.declinedCount
#guard sumCodeCounts censusBefore.byCode == censusBefore.declinedCount
#guard censusBefore.isZeroDecline == false
#guard censusBefore.countOfCategory .admit == 2
#guard censusBefore.countOfCategory .erase == 1
#guard censusBefore.countOfCategory .anf == 1
#guard censusBefore.countOfCategory .own == 1
#guard censusBefore.countOfCategory .rt == 1
#guard censusBefore.countOfCategory .backend == 1
#guard censusBefore.countOfCategory .fir == 0
#guard censusBefore.countOfCode .admit "relevant-axiom" == 2
#guard censusBefore.countOfCode .anf "defun.captures" == 1
#guard censusBefore.countOfCode .fir "own.borrow-escape" == 1
#guard censusBefore.countOfStage .admit == 2

private def sampleDeclOutcomesAfter : List DeclOutcome :=
  [ .compiled "App.main"
  , .compiled "App.helper"
  , .compiled "App.badRec"
  , .compiled "App.badClosure"
  , .compiled "App.badOwn"
  , .compiled "App.badRt"
  , .compiled "App.badSel"
  , .declined (DeclineEntry.ofErr "App.badAxiom"
      { stage := .admit, code := "relevant-axiom", message := "uses classical choice" })
  , .declined (DeclineEntry.ofErr "App.badAxiom2"
      { stage := .admit, code := "relevant-axiom", message := "uses classical epsilon" })
  ]

private def censusAfter : DeclineCensus :=
  DeclineCensus.ofOutcomes sampleDeclOutcomesAfter

private def diffProgress : CensusDiff :=
  DeclineCensus.diff censusBefore censusAfter

#guard diffProgress.beforeDeclined == 7
#guard diffProgress.afterDeclined == 2
#guard diffProgress.resolved.length == 5
#guard diffProgress.unchangedCount == 2
#guard diffProgress.introduced.length == 0
#guard diffProgress.resolved.length + diffProgress.unchangedCount == censusBefore.entries.length
#guard diffProgress.isStrictImprovement == true
#guard diffProgress.reachedZero == false

private def censusZero : DeclineCensus :=
  DeclineCensus.ofOutcomes [.compiled "App.main", .compiled "App.helper"]

#guard censusZero.isZeroDecline == true
#guard censusZero.declinedCount == 0
#guard censusZero.byCategory == []
#guard censusZero.byCode == []
#guard (DeclineCensus.diff censusAfter censusZero).reachedZero == true
#guard (DeclineCensus.diff censusAfter censusZero).isStrictImprovement == true

/-- Regression detection: introducing a new decline marks `isStrictImprovement == false`. -/
private def censusRegressed : DeclineCensus :=
  DeclineCensus.ofOutcomes
    [ .compiled "App.main"
    , .declined (DeclineEntry.ofErr "App.newFail"
        { stage := .fir, code := "fir.closures", message := "unlowered closure" })
    ]

#guard (DeclineCensus.diff censusZero censusRegressed).isStrictImprovement == false
#guard (DeclineCensus.diff censusZero censusRegressed).introduced.length == 1

/-- JSON and Markdown rendering sanity checks. -/
private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#guard containsSubstr censusBefore.renderJson "ixcc/decline-census/1"
#guard containsSubstr censusBefore.renderJson "\"declinedCount\": 7"
#guard containsSubstr censusBefore.renderJson "\"own\""
#guard containsSubstr censusBefore.renderJson "App.badOwn"
#guard containsSubstr censusBefore.toMarkdown "# IxCC Decline Census"
#guard containsSubstr censusBefore.toMarkdown "DECLINES PRESENT"
#guard containsSubstr censusBefore.toMarkdown "own.borrow-escape"
#guard containsSubstr censusZero.toMarkdown "ZERO DECLINES"
#guard containsSubstr diffProgress.renderJson "ixcc/decline-census-diff/1"
#guard containsSubstr diffProgress.renderJson "\"strictImprovement\": true"
#guard containsSubstr diffProgress.toMarkdown "# IxCC Decline Census Diff"

end IxCCTests.Sys.PanicTests

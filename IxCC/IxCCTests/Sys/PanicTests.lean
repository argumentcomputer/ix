import IxCC.Sys.Panic.Proof
import IxCC.Tool.DeclineCensus
import IxCCTests.GuardRunner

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

set_option compiler.extract_closed false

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

private def _guard_1 (_ : Unit) : Bool :=
  PanicComp.pureEval samplePanicFree == 26
private def _guard_2 (_ : Unit) : Bool :=
  (PanicComp.eval .continue samplePanicFree) == { outcome := .value 26, trace := [] }
private def _guard_3 (_ : Unit) : Bool :=
  (PanicComp.eval .abort samplePanicFree) == { outcome := .value 26, trace := [] }
private def _guard_4 (_ : Unit) : Bool :=
  (PanicComp.eval .abort samplePanicFree) == (PanicComp.eval .continue samplePanicFree)
private def _guard_5 (_ : Unit) : Bool :=
  (PanicComp.eval .abort samplePanicFree).isPanicFree == true
private def _guard_6 (_ : Unit) : Bool :=
  (PanicComp.eval .abort samplePanicFree).isAborted == false
private def _guard_7 (_ : Unit) : Bool :=
  (PanicComp.eval .abort samplePanicFree).value? == some 26

private def sampleSinglePanic : PanicComp Nat :=
  PanicComp.bind (PanicComp.listGetBang [10, 20] 5) fun x =>
  .ret (x + 7)

private def _guard_8 (_ : Unit) : Bool :=
  PanicComp.pureEval sampleSinglePanic == 7
private def _guard_9 (_ : Unit) : Bool :=
  (PanicComp.eval .continue sampleSinglePanic).outcome == .value 7
private def _guard_10 (_ : Unit) : Bool :=
  (PanicComp.eval .continue sampleSinglePanic).trace ==
    [⟨"index 5 out of bounds for list of length 2"⟩]
private def _guard_11 (_ : Unit) : Bool :=
  (PanicComp.eval .abort sampleSinglePanic) ==
    { outcome := .aborted 101 ⟨"index 5 out of bounds for list of length 2"⟩
      trace := [⟨"index 5 out of bounds for list of length 2"⟩] }
private def _guard_12 (_ : Unit) : Bool :=
  (PanicComp.eval .abort sampleSinglePanic).isAborted == true
private def _guard_13 (_ : Unit) : Bool :=
  (PanicComp.eval .abort sampleSinglePanic).value? == none

private def sampleMultiPanic (extraMsg : String) : PanicComp Nat :=
  PanicComp.bind (PanicComp.assertOrPanic true "ok") fun _ =>
  PanicComp.bind (PanicComp.panicCore "first failure" (40 : Nat)) fun a =>
  PanicComp.bind (PanicComp.panicCore extraMsg (2 : Nat)) fun b =>
  .ret (a + b)

-- Under `.continue`, all panic events are recorded in order and the kernel value `42` is preserved.
private def _guard_14 (_ : Unit) : Bool :=
  PanicComp.pureEval (sampleMultiPanic "second failure") == 42
private def _guard_15 (_ : Unit) : Bool :=
  (PanicComp.eval .continue (sampleMultiPanic "second failure")) ==
    { outcome := .value 42
      trace := [⟨"first failure"⟩, ⟨"second failure"⟩] }

-- Under `.abort`, evaluation stops at the first panic (`exit 101`, singleton trace) and ignores the continuation.
private def _guard_16 (_ : Unit) : Bool :=
  (PanicComp.eval .abort (sampleMultiPanic "second failure")) ==
    { outcome := .aborted panicExitCode ⟨"first failure"⟩
      trace := [⟨"first failure"⟩] }
private def _guard_17 (_ : Unit) : Bool :=
  (PanicComp.eval .abort (sampleMultiPanic "second failure")) ==
    (PanicComp.eval .abort (sampleMultiPanic "completely different continuation"))
private def _guard_18 (_ : Unit) : Bool :=
  (PanicComp.eval .abort (sampleMultiPanic "second failure")).trace.length == 1

private def sampleArrayOob : PanicComp Nat :=
  PanicComp.arrayGetBang #[1, 2, 3] 9

private def _guard_19 (_ : Unit) : Bool :=
  (PanicComp.eval .abort sampleArrayOob).outcome ==
    .aborted 101 ⟨"index 9 out of bounds for array of size 3"⟩
private def _guard_20 (_ : Unit) : Bool :=
  (PanicComp.eval .continue sampleArrayOob).outcome == .value 0

/-! ## 2. `IxCC.Sys.Prog` Bridge (`panicAbortProg`, `withPanicAbort`, `PanicProg`) -/

private def evBoom : PanicEvent := ⟨"division by zero"⟩
private def boomBytes : ByteArray := panicStderrBytes evBoom

private def _guard_21 (_ : Unit) : Bool :=
  boomBytes.data == ("panic: division by zero\n").toUTF8.data
private def _guard_22 (_ : Unit) : Bool :=
  Prog.next (panicAbortProg evBoom) [] == .request (.write Fd.stderr boomBytes)
private def _guard_23 (_ : Unit) : Bool :=
  Prog.next (panicAbortProg evBoom) [.writeOk boomBytes.size] == .request (.exitGroup 101)
private def _guard_24 (_ : Unit) : Bool :=
  Prog.next (panicAbortProg evBoom) [.writeOk 0] == .request (.exitGroup 101)
private def _guard_25 (_ : Unit) : Bool :=
  Prog.next (panicAbortProg evBoom) [.err .epipe] == .request (.exitGroup 101)
private def _guard_26 (_ : Unit) : Bool :=
  Prog.next (panicAbortProg evBoom) [.writeOk (boomBytes.size + 1)] ==
    .badAnswer (.write Fd.stderr boomBytes) (.writeOk (boomBytes.size + 1))

private def emitOkProg (n : Nat) : Prog Unit :=
  Prog.bind (Prog.write Fd.stdout (s!"ok:{n}\n").toUTF8) fun _ =>
    Prog.exitGroup 0

-- Panic-free `runPanicInProg`: `.abort` and `.continue` emit identical `stdout` + `exit(0)` traces.
private def _guard_27 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [] ==
    .request (.write Fd.stdout ("ok:26\n").toUTF8)
private def _guard_28 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [.writeOk 6] ==
    .request (.exitGroup 0)
private def _guard_29 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [] ==
    Prog.next (runPanicInProg .continue samplePanicFree emitOkProg) []
private def _guard_30 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort samplePanicFree emitOkProg) [.writeOk 6] ==
    Prog.next (runPanicInProg .continue samplePanicFree emitOkProg) [.writeOk 6]

-- Panicking `runPanicInProg .abort`: emits `stderr` panic + `exit(101)`, never runs `emitOkProg`.
private def _guard_31 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort (sampleMultiPanic "later") emitOkProg) [] ==
    .request (.write Fd.stderr ("panic: first failure\n").toUTF8)
private def _guard_32 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .abort (sampleMultiPanic "later") emitOkProg) [.writeOk 21] ==
    .request (.exitGroup 101)

-- Under `.continue`, `runPanicInProg` preserves kernel value `42` and runs `emitOkProg 42`.
private def _guard_33 (_ : Unit) : Bool :=
  Prog.next (runPanicInProg .continue (sampleMultiPanic "later") emitOkProg) [] ==
    .request (.write Fd.stdout ("ok:42\n").toUTF8)

/-- Interactive `PanicProg`: syscall before panic executes; panic under `.abort` stops before later syscalls. -/
private def interactivePanicProg : PanicProg Unit :=
  .call (.write Fd.stdout ("step1\n").toUTF8) fun _ =>
    .panicCore "boom" (99 : Nat) fun v =>
      .call (.write Fd.stdout (s!"after:{v}\n").toUTF8) fun _ =>
        .ret ()

private def _guard_34 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactivePanicProg) [] ==
    .request (.write Fd.stdout ("step1\n").toUTF8)
private def _guard_35 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6] ==
    .request (.write Fd.stderr ("panic: boom\n").toUTF8)
private def _guard_36 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6, .writeOk 12] ==
    .request (.exitGroup 101)
private def _guard_37 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactivePanicProg) [.writeOk 6, .err .epipe] ==
    .request (.exitGroup 101)

-- Under `.continue`, `interactivePanicProg` continues with `default = 99` to `"after:99\n"`.
private def _guard_38 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .continue interactivePanicProg) [.writeOk 6] ==
    .request (.write Fd.stdout ("after:99\n").toUTF8)
private def _guard_39 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .continue interactivePanicProg) [.writeOk 6, .writeOk 9] ==
    .done

/-- Panic-free `PanicProg`: identical traces under `.abort` and `.continue`. -/
private def interactiveCleanProg : PanicProg Unit :=
  .call (.write Fd.stdout ("clean\n").toUTF8) fun _ => .ret ()

private def _guard_40 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactiveCleanProg) [] ==
    Prog.next (PanicProg.lower .continue interactiveCleanProg) []
private def _guard_41 (_ : Unit) : Bool :=
  Prog.next (PanicProg.lower .abort interactiveCleanProg) [.writeOk 6] ==
    Prog.next (PanicProg.lower .continue interactiveCleanProg) [.writeOk 6]

/-- Static confinement witness: `interactivePanicProg` uses only `.write` and `.exitGroup`. -/
example (policy : PanicPolicy) :
    Prog.UsesOnly (fun t => t = .write ∨ t = .exitGroup)
      (PanicProg.lower policy interactivePanicProg) := by
  apply PanicProg.usesOnly_lower policy (Or.inl rfl) (Or.inr rfl)
  exact ⟨Or.inl rfl, fun _ _ => ⟨Or.inl rfl, fun _ => trivial⟩⟩

/-! ## 3. `IxCC.Tool.DeclineCensus`: Classification, Accounting, Diffing & Rendering -/

private def _guard_42 (_ : Unit) : Bool :=
  classifyStageCode .admit "relevant-axiom" == .admit
private def _guard_43 (_ : Unit) : Bool :=
  classifyStageCode .admit "unsafe" == .admit
private def _guard_44 (_ : Unit) : Bool :=
  classifyStageCode .ingress "decode" == .admit
private def _guard_45 (_ : Unit) : Bool :=
  classifyStageCode .erase "erase-recursor" == .erase
private def _guard_46 (_ : Unit) : Bool :=
  classifyStageCode .anf "anf.entry" == .anf
private def _guard_47 (_ : Unit) : Bool :=
  classifyStageCode .anf "defun.captures" == .anf
private def _guard_48 (_ : Unit) : Bool :=
  classifyStageCode .fir "fir.closures" == .fir
private def _guard_49 (_ : Unit) : Bool :=
  classifyStageCode .fir "own.borrow-escape" == .own
private def _guard_50 (_ : Unit) : Bool :=
  classifyStageCode .rt "rt.fnparam" == .rt
private def _guard_51 (_ : Unit) : Bool :=
  classifyStageCode .rt "rt.dispatch" == .rt
private def _guard_52 (_ : Unit) : Bool :=
  classifyStageCode .select "select.call" == .backend
private def _guard_53 (_ : Unit) : Bool :=
  classifyStageCode .alloc "alloc.reg" == .backend
private def _guard_54 (_ : Unit) : Bool :=
  classifyStageCode .stacking "stacking.symbols" == .backend
private def _guard_55 (_ : Unit) : Bool :=
  classifyStageCode .x86 "x86.check" == .backend
private def _guard_56 (_ : Unit) : Bool :=
  classifyStageCode .elf "elf.check" == .backend
private def _guard_57 (_ : Unit) : Bool :=
  classifyStageCode .exe "exe.entry" == .backend
private def _guard_58 (_ : Unit) : Bool :=
  classifyStageCode .cert "cert.parse" == .tooling
private def _guard_59 (_ : Unit) : Bool :=
  classifyStageCode .cli "cli.args" == .tooling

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

private def _guard_60 (_ : Unit) : Bool :=
  censusBefore.totalDecls == 9
private def _guard_61 (_ : Unit) : Bool :=
  censusBefore.compiledCount == 2
private def _guard_62 (_ : Unit) : Bool :=
  censusBefore.declinedCount == 7
private def _guard_63 (_ : Unit) : Bool :=
  censusBefore.compiledCount + censusBefore.declinedCount == censusBefore.totalDecls
private def _guard_64 (_ : Unit) : Bool :=
  sumCategoryCounts censusBefore.byCategory == censusBefore.declinedCount
private def _guard_65 (_ : Unit) : Bool :=
  sumCodeCounts censusBefore.byCode == censusBefore.declinedCount
private def _guard_66 (_ : Unit) : Bool :=
  censusBefore.isZeroDecline == false
private def _guard_67 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .admit == 2
private def _guard_68 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .erase == 1
private def _guard_69 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .anf == 1
private def _guard_70 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .own == 1
private def _guard_71 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .rt == 1
private def _guard_72 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .backend == 1
private def _guard_73 (_ : Unit) : Bool :=
  censusBefore.countOfCategory .fir == 0
private def _guard_74 (_ : Unit) : Bool :=
  censusBefore.countOfCode .admit "relevant-axiom" == 2
private def _guard_75 (_ : Unit) : Bool :=
  censusBefore.countOfCode .anf "defun.captures" == 1
private def _guard_76 (_ : Unit) : Bool :=
  censusBefore.countOfCode .fir "own.borrow-escape" == 1
private def _guard_77 (_ : Unit) : Bool :=
  censusBefore.countOfStage .admit == 2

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

private def _guard_78 (_ : Unit) : Bool :=
  diffProgress.beforeDeclined == 7
private def _guard_79 (_ : Unit) : Bool :=
  diffProgress.afterDeclined == 2
private def _guard_80 (_ : Unit) : Bool :=
  diffProgress.resolved.length == 5
private def _guard_81 (_ : Unit) : Bool :=
  diffProgress.unchangedCount == 2
private def _guard_82 (_ : Unit) : Bool :=
  diffProgress.introduced.length == 0
private def _guard_83 (_ : Unit) : Bool :=
  diffProgress.resolved.length + diffProgress.unchangedCount == censusBefore.entries.length
private def _guard_84 (_ : Unit) : Bool :=
  diffProgress.isStrictImprovement == true
private def _guard_85 (_ : Unit) : Bool :=
  diffProgress.reachedZero == false

private def censusZero : DeclineCensus :=
  DeclineCensus.ofOutcomes [.compiled "App.main", .compiled "App.helper"]

private def _guard_86 (_ : Unit) : Bool :=
  censusZero.isZeroDecline == true
private def _guard_87 (_ : Unit) : Bool :=
  censusZero.declinedCount == 0
private def _guard_88 (_ : Unit) : Bool :=
  censusZero.byCategory == []
private def _guard_89 (_ : Unit) : Bool :=
  censusZero.byCode == []
private def _guard_90 (_ : Unit) : Bool :=
  (DeclineCensus.diff censusAfter censusZero).reachedZero == true
private def _guard_91 (_ : Unit) : Bool :=
  (DeclineCensus.diff censusAfter censusZero).isStrictImprovement == true

/-- Regression detection: introducing a new decline marks `isStrictImprovement == false`. -/
private def censusRegressed : DeclineCensus :=
  DeclineCensus.ofOutcomes
    [ .compiled "App.main"
    , .declined (DeclineEntry.ofErr "App.newFail"
        { stage := .fir, code := "fir.closures", message := "unlowered closure" })
    ]

private def _guard_92 (_ : Unit) : Bool :=
  (DeclineCensus.diff censusZero censusRegressed).isStrictImprovement == false
private def _guard_93 (_ : Unit) : Bool :=
  (DeclineCensus.diff censusZero censusRegressed).introduced.length == 1

/-- JSON and Markdown rendering sanity checks. -/
private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def _guard_94 (_ : Unit) : Bool :=
  containsSubstr censusBefore.renderJson "ixcc/decline-census/1"
private def _guard_95 (_ : Unit) : Bool :=
  containsSubstr censusBefore.renderJson "\"declinedCount\": 7"
private def _guard_96 (_ : Unit) : Bool :=
  containsSubstr censusBefore.renderJson "\"own\""
private def _guard_97 (_ : Unit) : Bool :=
  containsSubstr censusBefore.renderJson "App.badOwn"
private def _guard_98 (_ : Unit) : Bool :=
  containsSubstr censusBefore.toMarkdown "# IxCC Decline Census"
private def _guard_99 (_ : Unit) : Bool :=
  containsSubstr censusBefore.toMarkdown "DECLINES PRESENT"
private def _guard_100 (_ : Unit) : Bool :=
  containsSubstr censusBefore.toMarkdown "own.borrow-escape"
private def _guard_101 (_ : Unit) : Bool :=
  containsSubstr censusZero.toMarkdown "ZERO DECLINES"
private def _guard_102 (_ : Unit) : Bool :=
  containsSubstr diffProgress.renderJson "ixcc/decline-census-diff/1"
private def _guard_103 (_ : Unit) : Bool :=
  containsSubstr diffProgress.renderJson "\"strictImprovement\": true"
private def _guard_104 (_ : Unit) : Bool :=
  containsSubstr diffProgress.toMarkdown "# IxCC Decline Census Diff"


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Sys.PanicTests"
  r.check "L35" (_guard_1 ())
  r.check "L36" (_guard_2 ())
  r.check "L37" (_guard_3 ())
  r.check "L38" (_guard_4 ())
  r.check "L39" (_guard_5 ())
  r.check "L40" (_guard_6 ())
  r.check "L41" (_guard_7 ())
  r.check "L47" (_guard_8 ())
  r.check "L48" (_guard_9 ())
  r.check "L49" (_guard_10 ())
  r.check "L51" (_guard_11 ())
  r.check "L54" (_guard_12 ())
  r.check "L55" (_guard_13 ())
  r.check "L64" (_guard_14 ())
  r.check "L65" (_guard_15 ())
  r.check "L70" (_guard_16 ())
  r.check "L73" (_guard_17 ())
  r.check "L75" (_guard_18 ())
  r.check "L80" (_guard_19 ())
  r.check "L82" (_guard_20 ())
  r.check "L89" (_guard_21 ())
  r.check "L90" (_guard_22 ())
  r.check "L91" (_guard_23 ())
  r.check "L92" (_guard_24 ())
  r.check "L93" (_guard_25 ())
  r.check "L94" (_guard_26 ())
  r.check "L102" (_guard_27 ())
  r.check "L104" (_guard_28 ())
  r.check "L106" (_guard_29 ())
  r.check "L108" (_guard_30 ())
  r.check "L112" (_guard_31 ())
  r.check "L114" (_guard_32 ())
  r.check "L118" (_guard_33 ())
  r.check "L128" (_guard_34 ())
  r.check "L130" (_guard_35 ())
  r.check "L132" (_guard_36 ())
  r.check "L134" (_guard_37 ())
  r.check "L138" (_guard_38 ())
  r.check "L140" (_guard_39 ())
  r.check "L147" (_guard_40 ())
  r.check "L149" (_guard_41 ())
  r.check "L161" (_guard_42 ())
  r.check "L162" (_guard_43 ())
  r.check "L163" (_guard_44 ())
  r.check "L164" (_guard_45 ())
  r.check "L165" (_guard_46 ())
  r.check "L166" (_guard_47 ())
  r.check "L167" (_guard_48 ())
  r.check "L168" (_guard_49 ())
  r.check "L169" (_guard_50 ())
  r.check "L170" (_guard_51 ())
  r.check "L171" (_guard_52 ())
  r.check "L172" (_guard_53 ())
  r.check "L173" (_guard_54 ())
  r.check "L174" (_guard_55 ())
  r.check "L175" (_guard_56 ())
  r.check "L176" (_guard_57 ())
  r.check "L177" (_guard_58 ())
  r.check "L178" (_guard_59 ())
  r.check "L201" (_guard_60 ())
  r.check "L202" (_guard_61 ())
  r.check "L203" (_guard_62 ())
  r.check "L204" (_guard_63 ())
  r.check "L205" (_guard_64 ())
  r.check "L206" (_guard_65 ())
  r.check "L207" (_guard_66 ())
  r.check "L208" (_guard_67 ())
  r.check "L209" (_guard_68 ())
  r.check "L210" (_guard_69 ())
  r.check "L211" (_guard_70 ())
  r.check "L212" (_guard_71 ())
  r.check "L213" (_guard_72 ())
  r.check "L214" (_guard_73 ())
  r.check "L215" (_guard_74 ())
  r.check "L216" (_guard_75 ())
  r.check "L217" (_guard_76 ())
  r.check "L218" (_guard_77 ())
  r.check "L240" (_guard_78 ())
  r.check "L241" (_guard_79 ())
  r.check "L242" (_guard_80 ())
  r.check "L243" (_guard_81 ())
  r.check "L244" (_guard_82 ())
  r.check "L245" (_guard_83 ())
  r.check "L246" (_guard_84 ())
  r.check "L247" (_guard_85 ())
  r.check "L252" (_guard_86 ())
  r.check "L253" (_guard_87 ())
  r.check "L254" (_guard_88 ())
  r.check "L255" (_guard_89 ())
  r.check "L256" (_guard_90 ())
  r.check "L257" (_guard_91 ())
  r.check "L267" (_guard_92 ())
  r.check "L268" (_guard_93 ())
  r.check "L274" (_guard_94 ())
  r.check "L275" (_guard_95 ())
  r.check "L276" (_guard_96 ())
  r.check "L277" (_guard_97 ())
  r.check "L278" (_guard_98 ())
  r.check "L279" (_guard_99 ())
  r.check "L280" (_guard_100 ())
  r.check "L281" (_guard_101 ())
  r.check "L282" (_guard_102 ())
  r.check "L283" (_guard_103 ())
  r.check "L284" (_guard_104 ())
  r.finish

end IxCCTests.Sys.PanicTests

import IxCC.Cfg.Rc.Proof.Array.CellsCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsUniq
import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Cfg.Rc.Proof.Array.CellsLimbs
import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.Cfg.Rc.Proof.Array.CellsCompare
import IxCC.Cfg.Rc.Proof.NatCtorFree
import IxCC.Exe.Cert.NatCells
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.Proof.CheckN
import IxCC.Cfg.Rc.Proof.Array.UniqOps
import IxCC.Cfg.Rc.Proof.Array.RawControl
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Rt.Rc.Gen.Proof.IncrementCaller
import IxCC.Rt.Rc.Gen.Proof.ReserveBump
import IxCC.Rt.Rc.Gen.Proof.ReserveFree
import IxCC.Cfg.Rc.Proof.NatCells.PackedStores
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate
import IxCC.Cfg.Rc.Proof.NatCells.BoxEval
import IxCC.Cfg.Rc.Proof.NatCells.BoxRun
import IxCC.Recheck.Rc.Proof.UnifiedSoundBig
import IxCC.Cfg.Rc.Proof.Array.CellsEntry
import IxCC.Cfg.Rc.Proof.Array.CellsCompareRaw
import IxCC.Cfg.Rc.Proof.Array.CellsPrimPow
import IxCC.Cfg.Rc.Proof.NatCells.WordLits
import IxCC.Cfg.Rc.Proof.NatCells.PackedLits
import IxCC.Cfg.Rc.Proof.Array.CellsCompareBounded
import IxCC.Cfg.Rc.Proof.Array.CellsEdgeMono
import IxCC.Cfg.Rc.Proof.Array.CellsGuarded
import IxCC.Cfg.Rc.Proof.Array.CellsGuardedDec
import IxCC.Cfg.Rc.Proof.Array.CellsFastLeaf
import IxCC.Cfg.Rc.Proof.Array.CellsLibrary
import IxCC.Cfg.Rc.Proof.NatCells.LibraryGate
import IxCC.Cfg.Rc.Proof.NatCells.BigLitGate
import IxCC.Cfg.Rc.Proof.NatCells.RawResultGate
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsStepPrim
import IxCC.Cfg.Rc.Proof.NatCells.PackedToList
import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafDec
import IxCC.Cfg.Rc.Proof.Array.CellsRawDst
import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.BigNat.Proof.NatLibEqns
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTagged
import IxCC.Cfg.Rc.Proof.Array.CellsEntryAbi
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed
import IxCC.Cfg.Rc.Proof.Array.CellsCoerceTagged
import IxCC.Cfg.Rc.Proof.Array.CellsDescent
import IxCC.Cfg.Rc.Proof.Array.CellsSlowTrans
import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsInstrTagged
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryLayout
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsCtlSwitch
import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps
import IxCC.Cfg.Rc.Proof.Array.CellsLeafLimbs
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsEnvEnter
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryTransfer
import IxCC.Cfg.Rc.Proof.Array.CellsStage
import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec
import IxCC.Cfg.Rc.Proof.Array.CellsStageSim
import IxCC.Cfg.Rc.Proof.Array.CellsCtlEdge
import IxCC.Cfg.Rc.Proof.Array.CellsCtlFused
import IxCC.Cfg.Rc.Proof.Array.CellsStageLibrary
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGates
import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsCtlRet
import IxCC.Cfg.Rc.Proof.Array.CellsStepArg
import IxCC.Cfg.Rc.Proof.Array.CellsRcUnique
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsStepAlloc
import IxCC.Cfg.Rc.Proof.Array.CellsStepProj
import IxCC.Cfg.Rc.Proof.Array.CellsStepProjModel
import IxCC.Cfg.Rc.Proof.Array.CellsCtlDispatch
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuse
import IxCC.Cfg.Rc.Proof.Array.CellsStepWord
import IxCC.Cfg.Rc.Proof.Array.CellsCtlSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGuard
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsPhysical
import IxCC.Cfg.Rc.Proof.Array.CellsResultLib
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsTableFacts
import IxCC.Cfg.Rc.Proof.Array.CellsEntryResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsResultMap
import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsAllocResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlJumpResult
import IxCC.Cfg.Rc.Proof.Array.CellsCanDup
import IxCC.Cfg.Rc.Proof.Array.CellsBindContinue
import IxCC.Cfg.Rc.Proof.Array.CellsPrimModel
import IxCC.Cfg.Rc.Proof.Array.CellsPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlTailResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCaseResult
import IxCC.Cfg.Rc.Proof.Array.CellsCallResult
import IxCC.Own.Plain.Proof.NewArrAtResult
import IxCC.Cfg.Rc.Proof.Array.CellsProgramOkOf
import IxCC.Cfg.Rc.Proof.Array.CellsCallArgs
import IxCC.Cfg.Rc.Proof.Array.CellsCallOwned
import IxCC.Cfg.Rc.Proof.Array.CellsRcSlot
import IxCC.Cfg.Rc.Proof.Array.CellsFrameAtBlock
import IxCC.Cfg.Rc.Proof.Array.CellsCmpFacts
import IxCC.Cfg.Rc.Proof.Array.CellsRowHelpers
import IxCC.Cfg.Rc.Proof.Array.CellsRcResetResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuseResult
import IxCC.Cfg.Rc.Proof.Array.CellsWordResult
import IxCC.Cfg.Rc.Proof.Array.CellsProjResult
import IxCC.Cfg.Rc.Proof.Array.CellsArrSat
import IxCC.Cfg.Rc.Proof.Array.CellsArrPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsWholeCode
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryEntry
import IxCC.Cfg.Rc.Proof.Array.CellsLibrarySim
import IxCC.Cfg.Rc.Proof.Array.CellsSound
import IxCC.Recheck.Rc.Proof.CellsReplayParts
import IxCC.Recheck.Rc.Proof.CellsObjectSound
import IxCC.Recheck.Rc.Proof.CellsExeSound
import IxCC.Recheck.Rc.Proof.CellsReplaySound
import IxCC.Recheck.Codec.CellsCertRoundTrip
import IxCC.Exe.Cert.Proof.CellsCheck
import IxCC.Rt.Rc.Proof.LayListCells
import IxCC.Recheck.Rc.Proof.CellsBytesSound
import IxCC.Exe.Cells.BytesExe

/-! # Fences: the big-`Nat` mode fails closed (lane N, R-2b)

Every text verifier entry refuses an ownership certificate under the big-`Nat` mode's tag
(`Own.Plain.Certificate.formatNatCells`) until the machine-level theorem at `true` exists
(`IxCC/Exe/Cert/NatCells.lean`). Each statement within the three standard axioms. -/

/-- info: 'IxCC.Own.Plain.Certificate.decodeFull_natCells' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.decodeFull_natCells

/-- info: 'IxCC.Own.Plain.Certificate.admit_natCells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admit_natCells

/-- info: 'IxCC.Own.Plain.Certificate.admitContract_natCells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitContract_natCells

/-- info: 'IxCC.Recheck.RcReplay.runFrontUnified_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFrontUnified_natCells

/-- info: 'IxCC.Recheck.RcReplay.runUnified_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runUnified_natCells

/-- info: 'IxCC.Recheck.RcReplay.runArrFirFront_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runArrFirFront_natCells

/-- info: 'IxCC.Recheck.RcReplay.runArrFir_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runArrFir_natCells

/-- info: 'IxCC.Recheck.OptReplay.runOptRc_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRc_natCells

/-- info: 'IxCC.Exe.Cert.replayRouteCert_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.replayRouteCert_natCells

/-! The tag is not one of the default tags, so no default certificate is read as the mode. -/
example : IxCC.Own.Plain.Certificate.formatNatCells ≠ IxCC.Own.Plain.Certificate.format ∧
    IxCC.Own.Plain.Certificate.formatNatCells ≠ IxCC.Own.Plain.Certificate.formatV2 ∧
    IxCC.Own.Plain.Certificate.formatNatCells ≠ IxCC.Own.Plain.Certificate.formatV3 := by
  decide

/-! R-2b-1: no natural's cell in the counted heap (`Rt/Rc/Proof/NoNatCell.lean`; on the array-free
route `Cfg/Rc/Proof/Physical/Bridge/NoNatCell.lean`). -/

/-- info: 'IxCC.Own.noNatCell_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.noNatCell_default

/-- info: 'IxCC.Own.noNatCell_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.noNatCell_empty

/-- info: 'IxCC.Own.NoNatCell.natIn_lit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.natIn_lit

/-- info: 'IxCC.Own.NoNatCell.asNat_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.asNat_val

/-! R-2b-1: the readback's fuel bound in either mode (no premise), and the array wrappers that read
an index or a count by `PVal.asNat`, in either mode on a heap with no natural's cell; today's
statements are their instances at the default mode. -/

/-- info: 'IxCC.Rt.Rc.Procs.Readback.toFir_totalLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.Readback.toFir_totalLive

/-- info: 'IxCC.Rt.Rc.Array.wrapGet_spec_okN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapGet_spec_okN

/-- info: 'IxCC.Rt.Rc.Array.wrapGet_spec_trapN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapGet_spec_trapN

/-- info: 'IxCC.Rt.Rc.Array.wrapSet_spec_okN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapSet_spec_okN

/-- info: 'IxCC.Rt.Rc.Array.wrapSet_spec_trapN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapSet_spec_trapN

/-- info: 'IxCC.Rt.Rc.Array.wrapReplicate_specN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapReplicate_specN

/-- info: 'IxCC.Rt.Rc.Array.wrapExtract_specN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapExtract_specN

/-- info: 'IxCC.Rt.Rc.Array.wrapCopySlice_specN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapCopySlice_specN

/-- info: 'IxCC.Rt.Rc.Array.arr_wrapper_specN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arr_wrapper_specN

/-! R-2b-1 (2b): the default reading of a heap with no natural's cell, the hook for test elision, and the
big mode's scalar primitive (`Rt/Rc/Proof/NoNatCell.lean`, `Cfg/Rc/Proof/Physical/Bridge/ScalarNat.lean`). -/

/-- info: 'IxCC.Own.NoNatCell.toFir_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.toFir_eq

/-- info: 'IxCC.Own.NoNatCell.den_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.den_iff

/-- info: 'IxCC.Own.NoNatCell.natIn_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.natIn_eq

/-- info: 'IxCC.Own.NoNatCell.asCtor_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.asCtor_eq

/-- info: 'IxCC.Own.NoNatCell.asArr_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.asArr_eq

/-- info: 'IxCC.Own.immFact_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.immFact_of

/-! R-2b-1 (2c groundwork): the program gate with the checker in the mode, proof-side (`Cfg/Rc/Proof/CheckN.lean`). -/

/-- info: 'IxCC.Cfg.Rc.checkProgramN_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkProgramN_false

/-- info: 'IxCC.Cfg.Rc.checkScopedProgramN_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkScopedProgramN_false

/-- info: 'IxCC.Cfg.Rc.checkProgramN_parts' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkProgramN_parts

/-- info: 'IxCC.Cfg.Rc.checkScopedProgramN_generate' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkScopedProgramN_generate

/-- info: 'IxCC.Cfg.Rc.checkScopedProgramN_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkScopedProgramN_dense

/-- info: 'IxCC.Cfg.Rc.checkScopedProgramN_ownedParts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkScopedProgramN_ownedParts

/-! Today's gate is the mode-indexed gate at the default mode. -/
example : @IxCC.Cfg.Rc.checkScopedProgram = @IxCC.Cfg.Rc.checkScopedProgramN false := rfl

/-! R-2b-1 (2b, machine level): `x := op args` on the machine in either mode (`Physical/Bridge/ScalarOutcomesN.lean`), and the gate readers it uses in either mode. -/

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_source_boundsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_source_boundsN

/-! R-2b-1 (2c): every case of the array-free route's physical simulation in either mode (`…N`), the
simulation over the typing context (`eval_physicalN`, `checked_physicalN`) and the entry theorems
(`entry_eval_simN`, `entry_eval_refinesN`) from `CodeAdmission … natCells`; the helpers they read (the gate
in the mode, the entry activation, the default reading of the machine-side heap facts). -/

/-- info: 'IxCC.Cfg.Rc.checkCode_bindN' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkCode_bindN

/-- info: 'IxCC.Cfg.Rc.checked_names_fullN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checked_names_fullN

/-- info: 'IxCC.Cfg.Proof.step_callN' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Proof.step_callN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_entry_stepN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_entry_stepN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_entry_blockN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_entry_blockN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_entry_atN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_entry_atN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_bind_realN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_bind_realN

/-- info: 'IxCC.Cfg.Rc.Native.checked_binding_realN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.checked_binding_realN

/-- info: 'IxCC.Cfg.Rc.Native.checked_prefix_cursorN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.checked_prefix_cursorN

/-- info: 'IxCC.Cfg.Rc.Native.layout_ctor_at_indexN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.layout_ctor_at_indexN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_owned_bodyN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_owned_bodyN

/-! Array heap compatibility and the unique-array wrappers in either heap mode. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrHeapCtorOk.evalArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrHeapCtorOk.evalArr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.LiveBack.of_evalArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.LiveBack.of_evalArr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrActivation.declare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrActivation.declare

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_wrapEnsureUniq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_wrapEnsureUniq_spec

/-! A raw word bind and a switch in either heap mode. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.CursorRaw.step_word_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.CursorRaw.step_word_any

/-- info: 'IxCC.Cfg.Rc.Proof.Array.CursorRaw.switch_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.CursorRaw.switch_step

namespace IxCC.Cfg.Rc.Proof.Array

example (tables : RTables) : ArrHeapCtorOk tables ({} : Own.Heap true) := arrHeapCtorOk_empty tables

example (F : Fir.Program) (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (main clock : Nat) : ArrPhysicalAtClock F P config pairs main clock =
      ArrPhysicalAtClock F P config pairs main clock (natCells := false) := rfl

example (F : Fir.Program) (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (main clock : Nat) (joins : List Fir.JEntry) (code : Own.Plain.Code) :
    ArrPhysicalCode F P config pairs main clock joins code =
      ArrPhysicalCode F P config pairs main clock joins code (natCells := false) := rfl

end IxCC.Cfg.Rc.Proof.Array

/-! The library checks of the cell route (`Cfg.Rc.NatCells`), on programs built in memory. The
entry `f0 a b := f1 a b` takes two limbs; `f1` (constant `c11`) is the helper under test. A helper
that applies a growing `Nat` operation to a limb read as a natural is refused by name, directly,
through a copy, and through a callee's parameter; subtraction of such naturals, an addition whose
certified result stays below `2^64`, and index arithmetic pass. A helper reached from both the
library and another root is refused by name. -/

namespace IxCCTests.Fences.NatCellsLibrary

open IxCC

def prog (funs : List Fir.Fun) (exports : List Fir.FunId := [0]) : Fir.Program :=
  { funs := Src.NatMap.ofDense funs, size := funs.length, exports, ctors := [], known := {} }

def entry : Fir.Fun :=
  { key := .const 10 [], params := [(0, .word), (1, .word)], vars := 3,
    body := .bind 2 (.call 1 [.var 0, .var 1]) (.ret (.var 2)) }

def helper (vars : Nat) (body : Fir.Code) : Fir.Fun :=
  { key := .const 11 [], params := [(0, .word), (1, .word)], vars, body }

def toNat (x a : Fir.Var) (k : Fir.Code) : Fir.Code :=
  .bind x (.prim (.word .w64 .toNat) [.var a]) k

def nat (x : Fir.Var) (op : Lam.Prim) (as : List Fir.Arg) (k : Fir.Code) : Fir.Code :=
  .bind x (.prim op as) k

/-- `libraryWordRefusal` over the functions reached from the entry `f0`. -/
def wordRefusal (F : Fir.Program) : Option String :=
  Cfg.Rc.NatCells.libraryWordRefusal F (Cfg.Rc.ArrayNative.verifiedArrLayout F).cert
    ((Cfg.Rc.NatCells.reachFrom F [0]).toList.map (·.1))

def startsWith (s : Option String) (pre : String) : Bool :=
  s.any (·.startsWith pre)

/-- `a.toNat + b.toNat`. -/
def plantedAdd : Fir.Program :=
  prog [entry, helper 5 <| toNat 2 0 <| toNat 3 1 <|
    nat 4 .natAdd [.var 2, .var 3] (.ret (.var 4))]

#guard startsWith (wordRefusal plantedAdd) "natRep.libraryOverflow: f1 (constant c11): x4 := "

/-- `let c := a.toNat; c * b.toNat`. -/
def plantedCopyMul : Fir.Program :=
  prog [entry, helper 6 <| toNat 2 0 <| toNat 3 1 <| .bind 4 (.arg (.var 2)) <|
    nat 5 .natMul [.var 4, .var 3] (.ret (.var 5))]

#guard startsWith (wordRefusal plantedCopyMul) "natRep.libraryOverflow: f1 (constant c11): x5 := "

/-- `f2 a.toNat b.toNat` with `f2 p q := p + q` (constant `c12`). -/
def plantedCallee : Fir.Program :=
  prog [entry, helper 5 <| toNat 2 0 <| toNat 3 1 <|
      .bind 4 (.call 2 [.var 2, .var 3]) (.ret (.var 4)),
    { key := .const 12 [], params := [(0, .tobj), (1, .tobj)], vars := 3,
      body := nat 2 .natAdd [.var 0, .var 1] (.ret (.var 2)) }]

#guard startsWith (wordRefusal plantedCallee) "natRep.libraryOverflow: f2 (constant c12): x2 := "

/-- `a.toNat - b.toNat`: not growing. -/
def limbSub : Fir.Program :=
  prog [entry, helper 5 <| toNat 2 0 <| toNat 3 1 <|
    nat 4 .natSub [.var 2, .var 3] (.ret (.var 4))]

#guard (wordRefusal limbSub).isNone

/-- `a.toNat + b.toNat` on 32-bit words: the certified result is below `2^64`. -/
def halfAdd : Fir.Program :=
  prog [entry, helper 5 <| .bind 2 (.prim (.word .w32 .toNat) [.var 0]) <|
    .bind 3 (.prim (.word .w32 .toNat) [.var 1]) <|
    nat 4 .natAdd [.var 2, .var 3] (.ret (.var 4))]

#guard (wordRefusal halfAdd).isNone

/-- `(a.toNat >>> 1) + 1`: the shift's result is not a limb read as a natural. -/
def indexAdd : Fir.Program :=
  prog [entry, helper 5 <| toNat 2 0 <| nat 3 .natShr [.var 2, .lit (.nat 1)] <|
    nat 4 .natAdd [.var 3, .lit (.nat 1)] (.ret (.var 4))]

#guard (wordRefusal indexAdd).isNone

/-- A second root `f2` (constant `c12`) that calls the helper `f1` or not. -/
def shared (callsHelper : Bool) : Fir.Program :=
  prog (exports := [0, 2]) [entry, helper 5 <| toNat 2 0 <| toNat 3 1 <|
      nat 4 .natSub [.var 2, .var 3] (.ret (.var 4)),
    { key := .const 12 [], params := [(0, .word), (1, .word)], vars := 3,
      body := if callsHelper then .bind 2 (.call 1 [.var 0, .var 1]) (.ret (.var 2))
        else .ret (.lit (.nat 0)) }]

#guard startsWith
  (Cfg.Rc.NatCells.librarySharing (shared true) (Cfg.Rc.NatCells.reachFrom (shared true) [0]) [0])
  "natRep.librarySharing: f1 (constant c11) is reached both from the program and from the Nat library"

#guard (Cfg.Rc.NatCells.librarySharing (shared false)
  (Cfg.Rc.NatCells.reachFrom (shared false) [0]) [0]).isNone

/-! `libraryCellRefusal`: a `Nat` primitive of a library function, lowered tagged, that may meet a
limb cell. A tagged operand with no bound below `2^64` compared with a literal from `2^63` on is
refused by name; an index comparison with a small literal passes. A comparison whose operands are
all certified below `2^64` reads them raw (`Rt.NatCells.compareReadsRaw`) and passes, with or
without raw registers: a limb read as a natural compared with a large literal, and a word carried
in a constructor field compared with a literal or with another such field. A comparison with one
operand not bounded below `2^64` is lowered tagged: refused in the library, and in a program a
slow edge to the library entry. A limb's shift is refused with no raw register. -/

/-- `libraryCellRefusal` over the functions reached from `f0`, under the cells layout of the
verified layout of `F` with no word-defined register, or under a layout with no raw register
(`raw := false`). -/
def cellRefusal (F : Fir.Program) (raw : Bool := true) : Option String :=
  let L := Cfg.Rc.ArrayNative.verifiedArrLayout F
  Cfg.Rc.NatCells.libraryCellRefusal F
    (if raw then Cfg.Rc.NatCells.cellsLayout {} L else { cert := L.cert })
    ((Cfg.Rc.NatCells.reachFrom F [0]).toList.map (·.1))

/-- Whether `x := op as` of the helper `f1` of `F` is lowered raw (`rawLowered`) under the cells
layout of `cellRefusal`. -/
def helperRaw (F : Fir.Program) (x : Fir.Var) (op : Lam.Prim) (as : List Fir.Arg) : Bool :=
  let L := Cfg.Rc.NatCells.cellsLayout {} (Cfg.Rc.ArrayNative.verifiedArrLayout F)
  match F.fun? 1 with
  | some fd => Cfg.Rc.NatCells.rawLowered L (Cfg.Rc.NatCells.regShapes L 1 fd) 1 x op as
  | none => false

/-- `a < 2^63` on the helper's parameter. -/
def bigLitCompare : Fir.Program :=
  prog [entry, helper 3 <| nat 2 .natBlt [.var 0, .lit (.nat (2 ^ 63))] (.ret (.var 2))]

#guard startsWith (cellRefusal bigLitCompare) "natRep.libraryOverflow: f1 (constant c11): x2 := "

/-- `a.toNat < 2^63`: both operands below `2^64`. -/
def rawBigLitCompare : Fir.Program :=
  prog [entry, helper 4 <| toNat 2 0 <| nat 3 .natBlt [.var 2, .lit (.nat (2 ^ 63))] (.ret (.var 3))]

#guard (cellRefusal rawBigLitCompare).isNone

#guard (cellRefusal rawBigLitCompare (raw := false)).isNone

#guard helperRaw rawBigLitCompare 3 .natBlt [.var 2, .lit (.nat (2 ^ 63))]

/-- `a < 5`: an index comparison. -/
def smallLitCompare : Fir.Program :=
  prog [entry, helper 3 <| nat 2 .natBlt [.var 0, .lit (.nat 5)] (.ret (.var 2))]

#guard (cellRefusal smallLitCompare).isNone

/-- `a.toNat < b`: `b` has no bound below `2^64`, so the comparison is lowered tagged. -/
def mixedCompare : Fir.Program :=
  prog [entry, helper 4 <| toNat 2 0 <| nat 3 .natBlt [.var 2, .var 1] (.ret (.var 3))]

#guard startsWith (cellRefusal mixedCompare)
  "natRep.libraryOverflow: f1 (constant c11): x3 := "

#guard !helperRaw mixedCompare 3 .natBlt [.var 2, .var 1]

/-- A two-field constructor. -/
def boxCtor : Fir.CtorInfo :=
  { key := .src 12, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

/-- `prog` with the constructor `boxCtor`. -/
def progBox (funs : List Fir.Fun) : Fir.Program :=
  { prog funs with ctors := [{ key := .src 12, tag := 0, arity := 2 }] }

/-- `(a.toNat, b.toNat)` built, its fields read back, then `k`. -/
def fields (k : Fir.Code) : Fir.Code :=
  toNat 2 0 <| toNat 3 1 <| .bind 4 (.ctor boxCtor [.var 2, .var 3]) <|
    .bind 5 (.proj 4 (.src 12) 0) <| .bind 6 (.proj 4 (.src 12) 1) k

/-- A word carried in a constructor field compared with a literal. -/
def fieldLitCompare : Fir.Program :=
  progBox [entry, helper 8 <| fields <| nat 7 .natBeq [.var 5, .lit (.nat 0)] (.ret (.var 7))]

#guard (cellRefusal fieldLitCompare).isNone

#guard helperRaw fieldLitCompare 7 .natBeq [.var 5, .lit (.nat 0)]

/-- Two words carried in constructor fields compared. -/
def fieldFieldCompare : Fir.Program :=
  progBox [entry, helper 8 <| fields <| nat 7 .natBlt [.var 5, .var 6] (.ret (.var 7))]

#guard (cellRefusal fieldFieldCompare).isNone

#guard helperRaw fieldFieldCompare 7 .natBlt [.var 5, .var 6]

/-- A word carried in a constructor field compared with `b`, not bounded below `2^64`. -/
def fieldOpenCompare : Fir.Program :=
  progBox [entry, helper 8 <| fields <| nat 7 .natBlt [.var 5, .var 1] (.ret (.var 7))]

#guard startsWith (cellRefusal fieldOpenCompare)
  "natRep.libraryOverflow: f1 (constant c11): x7 := "

#guard !helperRaw fieldOpenCompare 7 .natBlt [.var 5, .var 1]

/-- `a.toNat >>> 1`. -/
def limbShift : Fir.Program :=
  prog [entry, helper 4 <| toNat 2 0 <| nat 3 .natShr [.var 2, .lit (.nat 1)] (.ret (.var 3))]

#guard startsWith (cellRefusal limbShift (raw := false))
  "natRep.libraryOverflow: f1 (constant c11): x3 := "

end IxCCTests.Fences.NatCellsLibrary

/-! Value representation of naturals in the cell layout. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.natWord_cells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.natWord_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.natWord_cells_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.natWord_cells_rep

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.argKnown_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.argKnown_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.immResult_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.immResult_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.immVarsOf_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.immVarsOf_bind

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.tagTest_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.tagTest_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untagW_narrow_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untagW_narrow_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untagW_w64_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untagW_w64_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.toRaw_star_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.toRaw_star_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incWrapper_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incWrapper_returns

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incCall_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incCall_enter

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incOperands_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incOperands_run

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incCalls_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incCalls_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_keep

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_shared

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.ensureUniq_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.slowBlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.slowBlock_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.slowBlock_dec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.slowBlock_dec_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.entryResult_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.entryResult_unique

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.setCell_alloc_setCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.setCell_alloc_setCell

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.natRep_of_placeNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.natRep_of_placeNat

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.wrapOfLimbs_natRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.wrapOfLimbs_natRep

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.wrapToLimbs_natRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.wrapToLimbs_natRep

/-- info: 'IxCC.Own.Plain.eval_natCtorFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.eval_natCtorFree

/-- info: 'IxCC.Own.Plain.evalCall_natCtorFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalCall_natCtorFree

/-- info: 'IxCC.Own.Plain.evalRhs_succ_of_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalRhs_succ_of_free

/-- info: 'IxCC.Cfg.Rc.step_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.step_free

/-- info: 'IxCC.Cfg.Rc.cfgFree_of_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.cfgFree_of_gate

/-- info: 'IxCC.Cfg.Rc.run_natCtorFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.run_natCtorFree

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.leafCounted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.leafCounted_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.rootWrapper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.rootWrapper_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compareOf_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compareOf_sem

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compare_select_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compare_select_eval

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.NatCellView.big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.NatCellView.big

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compare_big_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compare_big_right

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compare_big_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compare_big_left

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.install_fresh_cell_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.install_fresh_cell_kept

/-- info: 'IxCC.Rt.Rc.Array.decArr_release_unified_tags_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_release_unified_tags_kept

/-- info: 'IxCC.Rt.Rc.Array.recycle_unique_leaf_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.recycle_unique_leaf_kept

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.extract_packed_unified_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.extract_packed_unified_kept

/-- info: 'IxCC.Rt.Rc.Array.ReservedKept.set' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ReservedKept.set

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.copySlice_boxed_unified_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.copySlice_boxed_unified_kept

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.copySlice_packed_unified_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.copySlice_packed_unified_kept

/-- info: 'IxCC.Cfg.Rc.WordDefs.packedStoreRefusedCode_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.WordDefs.packedStoreRefusedCode_sound

/-- info: 'IxCC.Cfg.Rc.WordDefs.checkPackedStores_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.WordDefs.checkPackedStores_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.boxingRefusedInstr_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.boxingRefusedInstr_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.boxingRefusedTerm_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.boxingRefusedTerm_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.wordBoxingRefusal_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.wordBoxingRefusal_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.boxBind_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.boxBind_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.eval_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.run_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.round_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.round_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.readbackBig_toFir_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.readbackBig_toFir_cells

/-- info: 'IxCC.Recheck.RcReplay.arrReturned_observeBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.arrReturned_observeBig

/-- info: 'IxCC.Recheck.RcReplay.arrReturned_viewBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.arrReturned_viewBig

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.placeNatArgs_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.placeNatArgs_ready

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compareWide_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compareWide_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fusedWideRaw_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fusedWideRaw_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.evalPrim_decision_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.evalPrim_decision_word

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untagW_w64_to_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untagW_w64_to_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_pow_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_pow_star

/-- info: 'IxCC.Cfg.Rc.NatCells.WordLits.checkWordDefs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.WordLits.checkWordDefs_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.WordLits.step_wl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.WordLits.step_wl

/-- info: 'IxCC.Cfg.Rc.NatCells.WordLits.stateWL_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.WordLits.stateWL_root

/-- info: 'IxCC.Cfg.Rc.NatCells.WordLits.reach_wl_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.WordLits.reach_wl_checked

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.compareRaw_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.compareRaw_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.edgeMono_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.edgeMono_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.guarded_entry_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.guarded_entry_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.projCells_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.projCells_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untested_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untested_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untested_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untested_cover

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedLits.packedStores_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedLits.packedStores_cfg

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedLits.evalArr_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedLits.evalArr_new

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedLits.packedGetWord_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedLits.packedGetWord_of

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedLits.eval_arr_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedLits.eval_arr_mem

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.guarded_dec_entry_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.guarded_dec_entry_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.evalPrim_bool_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.evalPrim_bool_word

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.beq_word_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.beq_word_iff

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untested_beq_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untested_beq_pre

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untested_imm_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untested_imm_pre

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_peel

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natSub

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.overflowTo_run_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.overflowTo_run_same

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedToList.packedToList_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedToList.packedToList_cfg

/-- info: 'IxCC.Cfg.Rc.NatCells.PackedToList.packedToListRefusal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.PackedToList.packedToListRefusal_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.reachFrom_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.reachFrom_closed

/-- info: 'IxCC.Cfg.Rc.NatCells.libraryRefusal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.libraryRefusal_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerNative_libraryOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerNative_libraryOk

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_spec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.function_library' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.function_library

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.holds_libraryStops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.holds_libraryStops

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.libStop_reaches_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.libStop_reaches_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natAdd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natMul

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natLand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natLand

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natLor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natLor

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natXor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natXor

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natPred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natPred

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natShr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natShr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natShl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natShl

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeafDec_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeafDec_cmp

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeafDec_natBeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeafDec_natBeq

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.inc_live_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.inc_live_back

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incList_live_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incList_live_back

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.inc_arrKinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.inc_arrKinds

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.EntryHeap.live_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.EntryHeap.live_fwd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.placeNat_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.placeNat_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.transfer

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.liveArrKind_of_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.liveArrKind_of_ready

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellWords.of_fusedWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellWords.of_fusedWords

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.fails

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.untagLow_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.untagLow_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.toRawLow_star_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.toRawLow_star_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.toRawLowArgs_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.toRawLowArgs_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked64Cells_counted_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked64Cells_counted_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.deliverCells_raw_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.deliverCells_raw_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.rawDst_tail_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.rawDst_tail_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerNative_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerNative_parts

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerPublic_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerPublic_parts

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.of_lowerPublic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.of_lowerPublic

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.lowered

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.init

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.place

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.refl

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.LiveArrKind.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.LiveArrKind.unique

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.balance_of_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.balance_of_ready

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_noArr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_noArr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.incList_live_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.incList_live_fwd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.slowHeap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.slowHeap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_slowHeap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_slowHeap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_arr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_arr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_natAdd' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_natAdd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_natMul' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_natMul

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.rawDst_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.rawDst_split

/-- info: 'IxCC.BigNat.NatEntry.add_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.add_eqn

/-- info: 'IxCC.BigNat.NatEntry.sub_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.sub_eqn

/-- info: 'IxCC.BigNat.NatEntry.land_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.land_eqn

/-- info: 'IxCC.BigNat.NatEntry.lor_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.lor_eqn

/-- info: 'IxCC.BigNat.NatEntry.xor_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.xor_eqn

/-- info: 'IxCC.BigNat.NatEntry.ble_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.ble_eqn

/-- info: 'IxCC.BigNat.NatEntry.blt_eqn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.blt_eqn

/-- info: 'IxCC.BigNat.NatEntry.mul_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.mul_eqn

/-- info: 'IxCC.BigNat.NatEntry.div_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.div_eqn

/-- info: 'IxCC.BigNat.NatEntry.mod_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.mod_eqn

/-- info: 'IxCC.BigNat.NatEntry.pow_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.pow_eqn

/-- info: 'IxCC.BigNat.NatEntry.gcd_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.gcd_eqn

/-- info: 'IxCC.BigNat.NatEntry.shiftLeft_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.shiftLeft_eqn

/-- info: 'IxCC.BigNat.NatEntry.shiftRight_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.shiftRight_eqn

/-- info: 'IxCC.BigNat.NatEntry.pred_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.pred_eqn

/-- info: 'IxCC.BigNat.NatEntry.beq_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.BigNat.NatEntry.beq_eqn

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natDiv

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natMod

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natGcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.fastLeaf_natGcd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_value

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_pred

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_dec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_nat_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_nat_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_dec_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_dec_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.consumedFromFir_of_consumeAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.consumedFromFir_of_consumeAll

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.consumedFromFir_of_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.consumedFromFir_of_admission

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.overflowTo_run_noFail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.overflowTo_run_noFail

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.mem_untested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.mem_untested

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.lowerFunctions_entryAbi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.lowerFunctions_entryAbi

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.toTaggedCells_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.toTaggedCells_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coerceTagged_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coerceTagged_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.slowArg_natRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.slowArg_natRep

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.mono_coerceArgs_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.mono_coerceArgs_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.slowTerminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.slowTerminates

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.slowTerminatesFir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.slowTerminatesFir

/-- info: 'IxCC.Fir.Descent.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Descent.check_sound

/-- info: 'IxCC.Fir.Descent.slowTerminates_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Descent.slowTerminates_of_check

/-- info: 'IxCC.Cfg.Rc.NatCells.descent_of_lowerFunctions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.descent_of_lowerFunctions

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans_ext

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.trans_same

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.primCells_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.primCells_grows

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natTagged_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natTagged_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_cmpTagged_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_cmpTagged_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.LoweredCells.libraryStops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.LoweredCells.libraryStops

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.functionCells'_funLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.functionCells'_funLayout

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.libClose_failsHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.libClose_failsHeap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsLibCursor.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsLibCursor.cons

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert_of

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.insert_raw

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.bind_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.bind_of

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.mono

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.switch_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.switch_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.TestedWord.of_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.TestedWord.of_last

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.switchCells_nil_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.switchCells_nil_eq

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_entryHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_entryHeap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_placeNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsHeapState.of_placeNat

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_newBodies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_newBodies

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_evalArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.of_evalArr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coerceCtl_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coerceCtl_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coerceAtCtl_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coerceAtCtl_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coerceCtl_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coerceCtl_some

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.asArr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.PackedLitsAt.asArr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.bindParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsEnvRel.bindParams

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.Star.libStopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.Star.libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.Reaches.libStopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.Reaches.libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.of_libStopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.of_libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.step_libStopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.step_libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.funBlocks_func' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.funBlocks_func

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_inc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_inc_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_dec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_dec_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_free_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_free_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_tagCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_tagCall

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_inlined_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_inlined_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_accepted_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_accepted_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.jump_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.jump_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.trap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.edgeCells_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.edgeCells_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coercedJump_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coercedJump_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.fused_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.fused_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.limbStores_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.limbStores_exec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_library' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_library

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsStageRaw_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsStageRaw_cursor

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_user

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_cursor

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerPublic_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_lowerPublic_stage

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FusedDoneCells.of_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FusedDoneCells.of_last

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_libStopped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsStage_libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsSourceStage_arrRuntimeFuncs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsSourceStage_arrRuntimeFuncs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_sim'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_sim'

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_cmpRaw_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_cmpRaw_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natRawDst_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natRawDst_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natRaw64_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_natRaw64_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_call

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.coerceCallSpec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.coerceCallSpec_of

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.call_return_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.call_return_star

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.callee_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.callee_tables

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.callee_user' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.callee_user

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.call_wordRet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.call_wordRet

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.ret

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.tail_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.tail_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg_copy

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_arg_zero

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_uniqCall_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_uniqCall_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_nat_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_nat_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_arr_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_arr_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_dropSlot_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_dropSlot_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_wrapper_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_wrapper_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_alloc

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_proj

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.rawNat64_not_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.rawNat64_not_wide

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellSlots_stored' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellSlots_stored

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_alloc_ctor_wrapper_step'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_alloc_ctor_wrapper_step'

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_switch_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_switch_dispatch

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_reset_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_reset_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_reuse_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_reuse_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FunOk.isWord_of_plainPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FunOk.isWord_of_plainPrim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_true

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_word_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_word

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.projModel_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.projModel_of_eval

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.switch_step_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.switch_step_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.wordBox_of_shapes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.wordBox_of_shapes

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_keepsVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_keepsVar

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_hkeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_hkeeps

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_hcmpx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_hcmpx

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_htag64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_htag64

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_hb64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_hb64

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_hval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_hval

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_hden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_hden

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_rawLowered_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_rawLowered_compare

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_rawLowered_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_rawLowered_nat

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_below64_of_regShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_below64_of_regShapes

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_htag64_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_htag64_guarded

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_foldTagged_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_foldTagged_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_foldRaw_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_foldRaw_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.countedLit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.countedLit_spec

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.lit_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.lit_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.litRun_soe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.litRun_soe

/-- info: 'IxCC.Cfg.Rc.NatCells.bigLitRefusal_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.bigLitRefusal_sound

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_bigLit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_bigLit

/-- info: 'IxCC.Cfg.Rc.NatCells.InstrLitOk.hlit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.InstrLitOk.hlit

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.prefix

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.of_failsHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.of_failsHeap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FailsHeap.prefix

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsShapeState.bind_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsShapeState.bind_update

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.eval_physical_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.eval_physical_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_bind_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_bind_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_declare_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_declare_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.declare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.declare

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.libStopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.libStopped

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.funFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.funFacts

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.lowerFunctions_defsNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.lowerFunctions_defsNodup

/-- info: 'IxCC.Src.NatMap.invNestedB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.invNestedB_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsLayout_varWidth_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsLayout_varWidth_sub

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsL_varWidth_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsL_varWidth_sub

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_dummyTagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_dummyTagged

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_regBoundOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_regBoundOk

/-- info: 'IxCC.Src.NatMap.invB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.invB_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.funs_inv_of_invB' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.funs_inv_of_invB

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_entry_activation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_entry_activation

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.enter

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsShape_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsShape_entry

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.consumeFunction_blockAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.consumeFunction_blockAt

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.consumedBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.consumedBlock

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_trap_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_trap_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_ret_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_ret_result

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_rawResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_rawResult

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.rawResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.rawResult

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.tcallRawResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.tcallRawResult

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_prim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_compare_bools' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_compare_bools

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.instrRaw_prim_true

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_layoutKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_layoutKeys

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_regBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_regBound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.programOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.programOk

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.retFit_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.retFit_of

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_argsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_argsFit

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_owned

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_inc_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_inc_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_dec_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_dec_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_dropSlot_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_dropSlot_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_prim_fitArgsN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_prim_fitArgsN

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_prim_inputsKindOkN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_prim_inputsKindOkN

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_prim_resValRepOkN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_prim_resValRepOkN

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsFrameState.at_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsFrameState.at_block

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.FusedDoneCells.at_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.FusedDoneCells.at_head

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.TestedWord.at_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.TestedWord.at_head

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_mapInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_mapInv

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_entryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_entryAt

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_entrySites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_entrySites

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.getFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.getFit

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.funsInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.funsInv

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.varWidth_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.varWidth_sub

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.dummyTagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.dummyTagged

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.regBoundOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.regBoundOk

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.entrySites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.entrySites

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_regBound_adm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_regBound_adm

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.operand_opd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.operand_opd

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_cmp_operands_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_cmp_operands_lt

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.arrValueCtorOk_of_evalPrim' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.arrValueCtorOk_of_evalPrim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_jump_body_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_jump_body_refs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_bindAll_get_entryUniqueParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_bindAll_get_entryUniqueParams

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_packedStores' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_packedStores

/-- info: 'IxCC.Cfg.Rc.NatCells.lowerFunctions_packedToList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.lowerFunctions_packedToList

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedStores

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedOfList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedOfList

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedToList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.packedToList

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.varsInvNested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsAdmission.varsInvNested

/-- info: 'IxCC.Cfg.Rc.Proof.Array.lookupJ_own_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.lookupJ_own_mem

/-- info: 'IxCC.Own.Plain.scalar_prim_step_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.scalar_prim_step_refs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_sharedIncLoop_exec_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_sharedIncLoop_exec_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_reset_wrapper_shared_exec_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_reset_wrapper_shared_exec_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_evalArgs_mem_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_evalArgs_mem_den

/-- info: 'IxCC.Cfg.Rc.Proof.Array.toFirList_to_dens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.toFirList_to_dens

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_ctor_ne_arrN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_ctor_ne_arrN

/-- info: 'IxCC.Own.Plain.succ_proj_step_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.succ_proj_step_refs

/-- info: 'IxCC.Own.Plain.rhs_step_nonprimN_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.rhs_step_nonprimN_refs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.later_succ_bind' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.later_succ_bind

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsResultAt_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsResultAt_of_eq

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.retMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsResultAt.retMap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_arg_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_arg_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_fieldless_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_fieldless_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUnique_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUnique_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_arrK_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_ensureUniq_arrK_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_jump_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_jump_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.canDup_of_den_cells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.canDup_of_den_cells

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.canDup_avail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsActivation.canDup_avail

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.arrFusedCtorOk_bind_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.arrFusedCtorOk_bind_live

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_bind_continue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_bind_continue

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_model

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsShape_prim_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsShape_prim_bind

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_tail_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_tail_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_at

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.prim_bools' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.prim_bools

/-- info: 'IxCC.Own.Plain.evalArr_newArr_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_newArr_eq_loc

/-- info: 'IxCC.Own.Plain.evalArr_newArrsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_newArrsAt

/-- info: 'IxCC.Own.Plain.listCtors_hlc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.listCtors_hlc

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_call_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_wrapper_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_alloc_wrapper_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_ctorOk_of_validReuseN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_ctorOk_of_validReuseN

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.EntriesCover.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.EntriesCover.get

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.litFold_of_compareOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.litFold_of_compareOf

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.below64_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.below64_insert

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_none

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_case_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_case_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.SlowStep.history

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.arrBodyCtorOk_natBody' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.arrBodyCtorOk_natBody

/-! Public array-route lemmas reused by the cells rows, positional box gate, and array-op boxing. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.canDup_of_den_unified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.canDup_of_den_unified

/-- info: 'IxCC.Cfg.Rc.Proof.Array.valsRepOk_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.valsRepOk_get

/-- info: 'IxCC.Cfg.Rc.Proof.Array.checked_ensureUniq_realN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.checked_ensureUniq_realN

/-- info: 'IxCC.Cfg.Rc.Proof.Array.checked_ensureUniq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.checked_ensureUniq_real

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_ensureUnique_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_ensureUnique_continuation

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ensureUnique_avail_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ensureUnique_avail_sub

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ensureUnique_avail_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ensureUnique_avail_self

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ctx_setImm_avail_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ctx_setImm_avail_ne

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrConsume_ensureUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrConsume_ensureUnique

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrOp_abi_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrOp_abi_expected

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrSetUniq_abi_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrSetUniq_abi_expected

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrPushUniq_abi_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrPushUniq_abi_expected

/-- info: 'IxCC.Rt.Rc.Array.ArrStopOk.eq_heap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrStopOk.eq_heap

/-- info: 'IxCC.Cfg.Rc.NatCells.TaggedArgsOk.wordFree_of_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.TaggedArgsOk.wordFree_of_nil

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.taggedArgs_of_params' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.taggedArgs_of_params

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.arrOpTagged_matches_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.arrOpTagged_matches_runtime

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.boxBind_arr_tagged_not_isW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.boxBind_arr_tagged_not_isW

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.argsFit_of_tagArgs' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.argsFit_of_tagArgs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_reset_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_reset_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_reuse_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_reuse_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_prim_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_word_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_word_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_proj_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_proj_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_callSat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.CellsCursor.step_callSat

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.evalArr_satVals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.evalArr_satVals

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.arrCallOutcomeK_replicate_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.arrCallOutcomeK_replicate_big

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsTablesOf_satParams_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsTablesOf_satParams_arr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_arrPrim_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_arrPrim_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_entries

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_none

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.entryOk_of_librarySim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.entryOk_of_librarySim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.entryDecOk_of_librarySim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.entryDecOk_of_librarySim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_librarySim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_librarySim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_object_call_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_placedExport_object_call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_placedExport_object_call_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_rootWrapper_object_call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_rootWrapper_object_call_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_drop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_drop_sound

/-- info: 'IxCC.Recheck.RcReplay.runCells_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runCells_parts

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_parts

/-- info: 'IxCC.Recheck.RcReplay.cells_linkedAt_callBig_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_linkedAt_callBig_refines

/-- info: 'IxCC.Recheck.RcReplay.cells_opt_linkedAt_callBig_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_opt_linkedAt_callBig_refines

/-- info: 'IxCC.Recheck.RcReplay.cells_opt_linkedAt_callBig_refines_of_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_opt_linkedAt_callBig_refines_of_none

/-- info: 'IxCC.Recheck.RcReplay.cells_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.cells_opt_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_opt_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.cells_src_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_src_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.cells_src_opt_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_src_opt_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.cells_src_opt_exe_showsBig_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.cells_src_opt_exe_showsBig_of_none

/-- info: 'IxCC.Recheck.RcReplay.runCells_linkedAt_callBig_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runCells_linkedAt_callBig_refines

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_linkedAt_callBig_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_linkedAt_callBig_refines

/-- info: 'IxCC.Recheck.RcReplay.runCells_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runCells_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.runCells_exeInput_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runCells_exeInput_showsBig

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_exeInput_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_exeInput_showsBig

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_exeInput_showsBig_of_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_exeInput_showsBig_of_nil

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_lib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_lib

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.libEntrySim_of_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.libEntrySim_of_admission

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cellsEntriesCover_of_admission

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_natLib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.checked_physical_cells_of_natLib

/-- info: 'IxCC.Recheck.RcReplay.decodeCells_encodeCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.decodeCells_encodeCells

/-- info: 'IxCC.Recheck.RcReplay.decodeCellsOpt_encodeCellsOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.decodeCellsOpt_encodeCellsOpt

/-- info: 'IxCC.Exe.Cert.verifyCellsExeBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsExeBytes_sound

/-- info: 'IxCC.Exe.Cert.verifyCellsOptExeBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCellsOptExeBytes_sound

/-- info: 'IxCC.Rt.Rc.Proof.bytesArrEntry_sim_fir_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.bytesArrEntry_sim_fir_cells

/-- info: 'IxCC.Rt.Rc.Proof.bytesListEntry_sim_fir_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.bytesListEntry_sim_fir_cells

/-- info: 'IxCC.Recheck.RcReplay.soundCellsBytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundCellsBytes_at

/-- info: 'IxCC.Recheck.RcReplay.soundOptCellsBytes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundOptCellsBytes_at

/-- info: 'IxCC.Exe.Bytes.Cells.byte_exe_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Cells.byte_exe_trailer_allT

/-- info: 'IxCC.Exe.Bytes.Cells.byte_exe_opt_trailer_allT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Bytes.Cells.byte_exe_opt_trailer_allT

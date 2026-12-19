import IxCC.Cfg.Rc.Proof.PtrEqReflect
import IxCC.Cfg.Rc.Proof.PtrEq
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Cfg.Rc.Proof.Array.CellsSound
import IxCC.Recheck.Rc.Proof.CellsReplaySound

/-! Exact axiom fences for certified x86-64 `ptrEq` reflexivity short-circuiting
(`Cfg.Rc.PtrEq`, `Cfg.Rc.Proof.PtrEqReflect`, `Cfg.Rc.Proof.PtrEq`), wired into both
the plain-RC (`Array.Sound`, `Recheck.RcReplay.UnifiedSound`) and counted-cells
(`CellsSound`, `CellsReplaySound`) lowering stacks.

Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-! ### FIR Reflexivity Checker & Clock-Bounded Reflection (`Proof.PtrEqReflect`) -/

/-- info: 'IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq

/-- info: 'IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq_clocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq_clocked

/-- info: 'IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq_clocked_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.evalCall_refl_of_checkReflEq_clocked_simple

/-- info: 'IxCC.Cfg.Rc.PtrEq.evalCall_refl_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.evalCall_refl_exact

/-! ### Physical Word Injectivity, Depth Bound & Fast-Path LIR Execution (`Proof.PtrEq`) -/

/-- info: 'IxCC.Cfg.Rc.PtrEq.fir_eq_of_word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.fir_eq_of_word_eq

/-- info: 'IxCC.Cfg.Rc.PtrEq.ctorDepth_le_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.ctorDepth_le_region

/-- info: 'IxCC.Cfg.Rc.PtrEq.evalCall_refl_or_timeout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.evalCall_refl_or_timeout

/-- info: 'IxCC.Cfg.Rc.PtrEq.ptrEq_fastPath_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.PtrEq.ptrEq_fastPath_star

/-! ### End-to-End Plain-RC & Counted-Cells Soundness With `PtrEq` Guards -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

/-- info: 'IxCC.Recheck.RcReplay.soundUnified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundUnified

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_placedExport_object_call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_placedExport_object_call_sound

/-- info: 'IxCC.Recheck.RcReplay.runCells_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runCells_exe_showsBig

/-- info: 'IxCC.Recheck.RcReplay.runOptCells_exe_showsBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runOptCells_exe_showsBig

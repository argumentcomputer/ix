import IxCC.Exe.Cert.NatCells
import IxCC.Cfg.Rc.Proof.Physical.Bridge.NoNatCell
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarNat
import IxCC.Cfg.Rc.Proof.CheckN
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarOutcomesN
import IxCC.Cfg.Rc.Proof.Physical.EntryEval
import IxCC.Cfg.Rc.Proof.Array.UniqOps
import IxCC.Cfg.Rc.Proof.Array.RawControl

/-! # Fences: the big-`Nat` mode fails closed (lane N, R-2b)

Every text verifier entry refuses an ownership certificate under the big-`Nat` mode's tag
(`Own.Plain.Certificate.formatNatCells`) until the machine-level theorem at `true` exists
(`IxCC/Exe/Cert/NatCells.lean`). Each statement within the three standard axioms. -/

/-- info: 'IxCC.Own.Plain.Certificate.decodeFull_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.decodeFull_natCells

/-- info: 'IxCC.Own.Plain.Certificate.admit_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admit_natCells

/-- info: 'IxCC.Own.Plain.Certificate.admitContract_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitContract_natCells

/-- info: 'IxCC.Recheck.RcReplay.runFront_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFront_natCells

/-- info: 'IxCC.Recheck.RcReplay.run_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.run_natCells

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

/-- info: 'IxCC.Exe.Cert.verifyCertSinglePass_natCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyCertSinglePass_natCells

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

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.noNatCell' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.noNatCell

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

/-- info: 'IxCC.Own.NoNatCell.natArgsIn_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.natArgsIn_eq

/-- info: 'IxCC.Own.Plain.natArgs_denN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.natArgs_denN

/-- info: 'IxCC.Own.Plain.primResult_immUniqN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.primResult_immUniqN

/-- info: 'IxCC.Own.Plain.primResult_args_immUniqN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.primResult_args_immUniqN

/-- info: 'IxCC.Own.Plain.evalPrim_of_primResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalPrim_of_primResult

/-- info: 'IxCC.Own.Plain.evalPrim_keeps_noNatCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalPrim_keeps_noNatCell

/-- info: 'IxCC.Cfg.Rc.step_prim_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.step_prim_true

/-- info: 'IxCC.Cfg.Rc.step_prim_true_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.step_prim_true_small

/-- info: 'IxCC.Cfg.Rc.step_prim_true_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.step_prim_true_big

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

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.primitive_result_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.primitive_result_true

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.primitive_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.primitive_resultN

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.checked_binding_boundsN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.checked_binding_boundsN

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

/-- info: 'IxCC.Rt.Rc.Gen.HeapLive.toDefault' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.HeapLive.toDefault

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.toDefault' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.toDefault

/-- info: 'IxCC.Own.Rc.HeapOk.toDefault' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Own.Rc.HeapOk.toDefault

/-- info: 'IxCC.Own.NoNatCell.evalRhs_toDefault' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.NoNatCell.evalRhs_toDefault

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

/-- info: 'IxCC.Cfg.Rc.Native.Spec.Activation.return_valueN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.Activation.return_valueN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_owned_bodyN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_owned_bodyN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.entry_activationN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.entry_activationN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.self_entry_activationN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.self_entry_activationN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_returnN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_returnN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_trapN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_trapN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_declareN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_declareN

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.argument_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.argument_resultN

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.fieldless_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.fieldless_resultN

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.projection_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.projection_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.allocation_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.allocation_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_incN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_incN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_decN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_decN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_dropSlotN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_dropSlotN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_reuseN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_reuseN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.physical_resetN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.physical_resetN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.jump_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.jump_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.case_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.case_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.call_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.call_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.tail_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.tail_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.bind_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.bind_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.eval_physicalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.eval_physicalN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.checked_physicalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.checked_physicalN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.entry_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.entry_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.main_entry_resultN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.main_entry_resultN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.entry_eval_simN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.entry_eval_simN

/-- info: 'IxCC.Cfg.Rc.Native.Spec.entry_eval_refinesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.entry_eval_refinesN

/-! Today's top theorems of the array-free route are the mode-indexed ones at the default mode. -/
example : @IxCC.Cfg.Rc.Native.Spec.eval_physical = @IxCC.Cfg.Rc.Native.Spec.eval_physicalN false := rfl
example : @IxCC.Cfg.Rc.Native.Spec.checked_physical = @IxCC.Cfg.Rc.Native.Spec.checked_physicalN false := rfl
example : @IxCC.Cfg.Rc.Native.Spec.entry_eval_sim = @IxCC.Cfg.Rc.Native.Spec.entry_eval_simN false := rfl
example : @IxCC.Cfg.Rc.Native.Spec.entry_eval_refines = @IxCC.Cfg.Rc.Native.Spec.entry_eval_refinesN false := rfl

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

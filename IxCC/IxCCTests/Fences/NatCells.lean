import IxCC.Exe.Cert.NatCells
import IxCC.Cfg.Rc.Proof.Physical.Bridge.NoNatCell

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

/-! R-2b-1: no natural's cell in the counted heap (`Cfg/Rc/Proof/Physical/Bridge/NoNatCell.lean`). -/

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.noNatCell_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.noNatCell_default

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.noNatCell_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.noNatCell_empty

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.noNatCell' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.HeapCtorOk.noNatCell

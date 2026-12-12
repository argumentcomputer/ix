import IxCC.Recheck.BigNatReplay

/-! Exact axiom fences for certified `--bignat` replay (`IxCC.Recheck.BigNatReplay`).
Every theorem and replay definition depends strictly on subsets of
`[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Recheck.BigNatReplay.bigNatLibDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.bigNatLibDigest

/-- info: 'IxCC.Recheck.BigNatReplay.bigNatProvenance_uncertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.bigNatProvenance_uncertified

/-- info: 'IxCC.Recheck.BigNatReplay.checkBigNatLibNoOvf_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.checkBigNatLibNoOvf_sound

/-- info: 'IxCC.Recheck.BigNatReplay.program_splitCriticalEdges_noNatOverflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.program_splitCriticalEdges_noNatOverflow

/-- info: 'IxCC.Recheck.BigNatReplay.splitCriticalEdges_func' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.splitCriticalEdges_func

/-- info: 'IxCC.Recheck.BigNatReplay.lowerRepBig_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.lowerRepBig_shape

/-- info: 'IxCC.Recheck.BigNatReplay.runFront_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.runFront_spec

/-- info: 'IxCC.Recheck.BigNatReplay.eraseWithArrays_eq_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.eraseWithArrays_eq_erase

/-- info: 'IxCC.Recheck.BigNatReplay.front_fir_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.front_fir_refines

/-- info: 'IxCC.Recheck.BigNatReplay.front_fir_eq_recheck_runFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.front_fir_eq_recheck_runFir

/-- info: 'IxCC.Recheck.BigNatReplay.front_rep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.front_rep_sound

/-- info: 'IxCC.Recheck.BigNatReplay.runFront_noNatOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.runFront_noNatOverflow

/-- info: 'IxCC.Recheck.BigNatReplay.checkOptPart_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.checkOptPart_spec

/-- info: 'IxCC.Recheck.BigNatReplay.checkOptPart_func' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.checkOptPart_func

/-- info: 'IxCC.Recheck.BigNatReplay.checkOptPart_sim_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.checkOptPart_sim_at

/-- info: 'IxCC.Recheck.BigNatReplay.run_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_parts

/-- info: 'IxCC.Recheck.BigNatReplay.run_driver_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_driver_exists

/-- info: 'IxCC.Recheck.BigNatReplay.run_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_init

/-- info: 'IxCC.Recheck.BigNatReplay.run_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_root

/-- info: 'IxCC.Recheck.BigNatReplay.run_noNatOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_noNatOverflow

/-- info: 'IxCC.Recheck.BigNatReplay.call_sim_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.call_sim_export

/-- info: 'IxCC.Recheck.BigNatReplay.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.run_sound

/-- info: 'IxCC.Recheck.BigNatReplay.bigNatProcIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.bigNatProcIds

/-- info: 'IxCC.Recheck.BigNatReplay.checkBigNatWithReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BigNatReplay.checkBigNatWithReading

/-- info: 'IxCC.Recheck.DefAsserts.stmtWritesRcHeader_immortal_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.stmtWritesRcHeader_immortal_false

/-- info: 'IxCC.Recheck.DefAsserts.stmtWritesRcHeader_promote_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.stmtWritesRcHeader_promote_true

/-- info: 'IxCC.Recheck.DefAsserts.checkNoRc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkNoRc_sound

/-- info: 'IxCC.Recheck.DefAsserts.checkNoAlloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkNoAlloc_sound

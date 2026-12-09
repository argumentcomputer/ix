import IxCC.Recheck.Split.Proof

/-! Required axiom fences for the split recheck (`IxCC.Recheck.Split.Proof`): the equalities of the split
runs with the monolithic ones (`runSplit_eq`, `runOptSplit_eq`, `runOptRcSplit_eq`, `runRcSplit_eq`,
`runRcUnifiedSplit_eq`, their memoised forms) that `--split-recheck` rests on, and the soundness
corollaries.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Recheck.Split.backHalfSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.backHalfSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.backHalfSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.backHalfSplit_eq

/-- info: 'IxCC.Recheck.Split.backTypedSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.backTypedSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.backTypedSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.backTypedSplit_eq

/-- info: 'IxCC.Recheck.Split.checkAllUnitsMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.checkAllUnitsMemo_eq

/-- info: 'IxCC.Recheck.Split.checkFuncUnitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.checkFuncUnitMemo_eq

/-- info: 'IxCC.Recheck.Split.runOptRcSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runOptRcSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runOptRcSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runOptRcSplit_eq

/-- info: 'IxCC.Recheck.Split.runOptSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runOptSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runOptSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runOptSplit_eq

/-- info: 'IxCC.Recheck.Split.runRcSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runRcSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runRcSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runRcSplit_eq

/-- info: 'IxCC.Recheck.Split.runRcUnifiedSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runRcUnifiedSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runRcUnifiedSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runRcUnifiedSplit_eq

/-- info: 'IxCC.Recheck.Split.runSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runSplitMemo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplitMemo_sound

/-- info: 'IxCC.Recheck.Split.runSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_eq

/-- info: 'IxCC.Recheck.Split.runSplit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound

/-- info: 'IxCC.Recheck.Split.runSplit_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_at

/-- info: 'IxCC.Recheck.Split.runSplit_sound_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_bytes

/-- info: 'IxCC.Recheck.Split.runSplit_sound_ctor0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_ctor0

/-- info: 'IxCC.Recheck.Split.runSplit_sound_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_nat

/-- info: 'IxCC.Recheck.Split.runSplit_sound_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_of_eval

/-- info: 'IxCC.Recheck.Split.runSplit_sound_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runSplit_sound_unchanged

/-- info: 'IxCC.Recheck.Split.runTypedSplitMemo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runTypedSplitMemo_eq

/-- info: 'IxCC.Recheck.Split.runTypedSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Split.runTypedSplit_eq

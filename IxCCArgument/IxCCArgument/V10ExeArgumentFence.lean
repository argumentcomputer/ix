import IxCCArgument.V10ExeArgument

set_option autoImplicit false

/-! # Axiom Fence & Negative Controls for `IxCCArgument.V10ExeArgument`

Every theorem exported by `IxCCArgument.V10ExeArgument` depends strictly on at most
`[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero global axioms. -/

/-- info: 'IxCC.Argument.V10.exeArgPolicy_allows_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.exeArgPolicy_allows_eq_true_iff

/-- info: 'IxCC.Argument.V10.isRxLoadSegment_eq_true_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.isRxLoadSegment_eq_true_spec

/-- info: 'IxCC.Argument.V10.artBoundToElfRx_eq_true_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.artBoundToElfRx_eq_true_spec

/-- info: 'IxCC.Argument.V10.v7Header_decode_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.v7Header_decode_ok_spec

/-- info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_ok_spec

/--
info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_recheck_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_recheck_kind

/--
info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_requireZk_forces_f902' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_requireZk_forces_f902

/--
info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_zero_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_zero_disclosure

/-- info: 'IxCC.Argument.V10.v10_exe_argument_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.V10.v10_exe_argument_capstone

/--
info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_legacy_ixstark7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_legacy_ixstark7

/--
info: 'IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_bad_claim_commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.Argument.V10.verifyV10ExeArgumentBundle_rejects_bad_claim_commit

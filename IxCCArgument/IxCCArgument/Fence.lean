import IxCCArgument.ReadClosed
import IxCCArgument.RestrictLit
import IxCCArgument.InertSilent

/-! # The argument package's axiom fence: every theorem presented as proved uses at most the
three standard axioms (`#guard_msgs`). The hypotheses `CircuitComposedWith X` (the export asked of
IxVM; the frozen `CircuitComposed` is `X = True`) and `IxVMReadsIxCC X` (the bridge) are named
`Prop`s, not axioms. -/

/-- info: 'IxCC.Argument.EnvTable.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.EnvTable.unique

/-- info: 'IxCC.Argument.inLogic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.inLogic_iff

/-- info: 'IxCC.Argument.outsideLogicAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.outsideLogicAt_iff

/-- info: 'IxCC.Argument.inertUseSilent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.inertUseSilent_iff

/-- info: 'IxCC.Argument.seedsAre_iff_seedList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.seedsAre_iff_seedList

/-- info: 'IxCC.Argument.loaded_record_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.loaded_record_agrees

/-- info: 'IxCC.Argument.loaded_blob_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.loaded_blob_agrees

/-- info: 'IxCC.Argument.table_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.table_agrees

/-- info: 'IxCC.Argument.circuitComposedWith_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.circuitComposedWith_true

/-- info: 'IxCC.Argument.CircuitComposedWith.forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.CircuitComposedWith.forget

/-- info: 'IxCC.Argument.CircuitComposedWith.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.CircuitComposedWith.mono

/-- info: 'IxCC.Argument.ixvmAccepts_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.ixvmAccepts_of_run

/-- info: 'IxCC.Argument.admits_of_ixvm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.admits_of_ixvm

/-- info: 'IxCC.Argument.admits_of_ixvm_selfHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.admits_of_ixvm_selfHashed

/-- info: 'IxCC.Argument.hasModel_of_restricts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.hasModel_of_restricts

/-- info: 'IxCC.Argument.find?_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.find?_agree

/-- info: 'IxCC.Argument.restricts_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.restricts_of_facts

/-- info: 'IxCC.Argument.claimedEnv_nodup' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Argument.claimedEnv_nodup

/-- info: 'IxCC.Argument.keysOf_eq_heldIn' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Argument.keysOf_eq_heldIn

/-- info: 'IxCC.Argument.readEnv_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readEnv_closure

/-- info: 'IxCC.Argument.readEnvClosed_of_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readEnvClosed_of_keys

/-- info: 'IxCC.Argument.denotes_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.denotes_monoL

/-- info: 'IxCC.Argument.denotesList_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.denotesList_monoL

/-- info: 'IxCC.Argument.fits_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.fits_monoL

/-- info: 'IxCC.Argument.gradedBy_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.gradedBy_monoL

/-- info: 'IxCC.Argument.restrictLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.restrictLit

/-! ## Inert use is silent, with the record kinds (`IxCCArgument.EnvAdmission`, `IxCCArgument.InertSilent`) -/

/-- info: 'IxCC.Argument.silentKind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.silentKind_iff

/-- info: 'IxCC.Argument.silentRole_of_silentKind' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Argument.silentRole_of_silentKind

/-- info: 'IxCC.Argument.silentAtB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.silentAtB_iff

/-- info: 'IxCC.Argument.inertUseSilent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.inertUseSilent_iff

/-- info: 'IxCC.Argument.inert_cases' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Argument.inert_cases

/-- info: 'IxCC.Argument.compilerTrustOpaque_cases' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Argument.compilerTrustOpaque_cases

/-- info: 'IxCC.Argument.stdAxiomOkF_sorryAx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.stdAxiomOkF_sorryAx

/-- info: 'IxCC.Argument.checkDeclC_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.checkDeclC_silent

/-- info: 'IxCC.Argument.annotStepC_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.annotStepC_silent

/-- info: 'IxCC.Argument.annotDeclStep_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.annotDeclStep_silent

/-- info: 'IxCC.Argument.installRun_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.installRun_silent

/-- info: 'IxCC.Argument.readRecord_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readRecord_silent

/-- info: 'IxCC.Argument.canonical_decode_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.canonical_decode_agrees

/-- info: 'IxCC.Argument.foldl_bind_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.foldl_bind_names

/-- info: 'IxCC.Argument.bindingsOf_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.bindingsOf_names

/-- info: 'IxCC.Argument.readRecord_silent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readRecord_silent_bound

/-- info: 'IxCC.Argument.streamContext_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.streamContext_roles

/-- info: 'IxCC.Argument.option_bind_eq_some' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Argument.option_bind_eq_some

/-- info: 'IxCC.Argument.resolve_eq_member_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.resolve_eq_member_singleton

/-- info: 'IxCC.Argument.bound_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.bound_unique

/-- info: 'IxCC.Argument.mem_bound_of_addressOf?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.mem_bound_of_addressOf?

/-- info: 'IxCC.Argument.readRecord_silent_of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readRecord_silent_of_table

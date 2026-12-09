import IxCC.Recheck.Rc.RawReplay
import IxCC.VerifySound

/-! Exact axiom fences for pure algebraic plain-RC replay (`IxCC.Recheck.Rc.RawReplay`)
and the production soundness verifier core (`IxCC.VerifySound`). Every theorem
depends only on standard Lean axioms `⊆ [propext, Classical.choice, Quot.sound]`.
The `IxCCCorrect.VerifySound` theorems (`verifySound_sound`, `verifySound_tier1Core`,
`layoutIs_of_build`, `groundShapePred_sound`) carry matching exact fences inside
`IxCCCorrect/VerifySound.lean` so that `IxCCTests.Proofs` preserves the production
import boundary (`IxCC.Tools.BuildGraph`). -/

/-- info: 'IxCC.Recheck.RcReplay.decodeRawBodyMap_to_bodyMap?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.decodeRawBodyMap_to_bodyMap?

/-- info: 'IxCC.Recheck.RcReplay.decodeRawBorrows_to_borrowMap?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.decodeRawBorrows_to_borrowMap?

/-- info: 'IxCC.Recheck.RcReplay.decodeRawUniqs_to_uniqMap?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.decodeRawUniqs_to_uniqMap?

/-- info: 'IxCC.Recheck.RcReplay.admitRaw_to_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.admitRaw_to_admit

/-- info: 'IxCC.Recheck.RcReplay.runFrontRaw_to_runFront' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFrontRaw_to_runFront

/-- info: 'IxCC.Recheck.RcReplay.backTypedRaw_to_backTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.backTypedRaw_to_backTyped

/-- info: 'IxCC.Recheck.RcReplay.runRawFull_to_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRawFull_to_run

/-- info: 'IxCC.Recheck.RcReplay.runRaw_to_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_to_run

/-- info: 'IxCC.Recheck.RcReplay.runRaw_object_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_object_refines

/-- info: 'IxCC.Recheck.RcReplay.runRaw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_sound

/-- info: 'IxCC.Recheck.RcReplay.runRaw_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_sound_at

/-- info: 'IxCC.Recheck.RcReplay.runRaw_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_budget

/-- info: 'IxCC.Recheck.RcReplay.runRaw_paramTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_paramTotal

/-- info: 'IxCC.Recheck.RcReplay.runRaw_plain_exe_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRaw_plain_exe_sound

/-- info: 'IxCC.fragmentRaw_to_fragment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.fragmentRaw_to_fragment

/-- info: 'IxCC.inputRaw_to_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.inputRaw_to_input

/-- info: 'IxCC.buildExeK_to_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.buildExeK_to_build

/-- info: 'IxCC.verifySoundCore_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundCore_ok

/-- info: 'IxCC.replayOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.replayOne_zero

/-- info: 'IxCC.replayOne_plainRc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.replayOne_plainRc

/-- info: 'IxCC.fragmentRawExt_of_fragmentRaw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.fragmentRawExt_of_fragmentRaw

/-- info: 'IxCC.verifySoundObjExtCore_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundObjExtCore_ok

/-- info: 'IxCC.Replayed.checkDefAsserts_plainRc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Replayed.checkDefAsserts_plainRc_eq

/-- info: 'IxCC.Replayed.checkDefAsserts_rcOpt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Replayed.checkDefAsserts_rcOpt_eq

/-- info: 'IxCC.verifySoundCoreWithAsserts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundCoreWithAsserts_ok

/-- info: 'IxCC.verifySoundObjExtCoreWithAsserts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifySoundObjExtCoreWithAsserts_ok

/-- info: 'IxCC.checkArtifactShape_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.checkArtifactShape_ok

/-- info: 'IxCC.checkReplayShape_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.checkReplayShape_ok

/-- info: 'IxCC.Exe.Cert.verifyExeBytesTyped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesTyped_sound

/-- info: 'IxCC.opt_sound_of_neverWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.opt_sound_of_neverWrong

/-- info: 'IxCC.rcOpt_sound_of_neverWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.rcOpt_sound_of_neverWrong

/-- info: 'IxCC.verifyExeBytesShapeChecked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifyExeBytesShapeChecked_sound

/-- info: 'IxCC.Exe.Cert.verifyExeBytesTyped_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesTyped_sound_at

/-- info: 'IxCC.Exe.Cert.verifyExeBytes_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytes_sound_at

/-- info: 'IxCC.verifyExeBytesShapeChecked_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifyExeBytesShapeChecked_sound_at

/-- info: 'IxCC.verifyExeBytesCertified_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifyExeBytesCertified_sound_at


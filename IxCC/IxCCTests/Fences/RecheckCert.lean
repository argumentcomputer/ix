import IxCC.Recheck.BinaryCert
import IxCC.Recheck.Proof.BinaryCert
import IxCC.Recheck.Proof.DefAssertsNoRc
import IxCC.Recheck.Proof.UnboxedCheck
import IxCC.Target.VerifyOnly
import IxCC.VerifySound

/-! Required axiom fences for the binary certificate codec (`IxCC.Recheck.Proof.BinaryCert`), the
semantic `@[no_rc]` and written-contract bridges (`IxCC.Recheck.Proof.DefAssertsNoRc`), the unboxed
check (`IxCC.Recheck.Proof.UnboxedCheck`), the verify-only admission (`IxCC.Target.VerifyOnly`) and the
certificate-level check of `verify-exe` (`verifyExeBytesCertified_sound`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_eval_export_refines_reclaims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_eval_export_refines_reclaims

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured_spec

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc_spec

/-- info: 'IxCC.Recheck.DefAsserts.runUnifiedHonoured_writtenHonoured_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.runUnifiedHonoured_writtenHonoured_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.checkUnboxed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.UnboxedCheck.checkUnboxed_sound

/-- info: 'IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.funcHasBoxedOrTaggedFallback_false_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.UnboxedCheck.funcHasBoxedOrTaggedFallback_false_spec

/-- info: 'IxCC.Target.VerifyOnly.admitClosure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Target.VerifyOnly.admitClosure_sound

/-- info: 'IxCC.verifyExeBytesCertified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.verifyExeBytesCertified_sound

/-- info: 'IxCC.Recheck.BinaryCert.binaryCert_ct_verified_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BinaryCert.binaryCert_ct_verified_preserved

/-- info: 'IxCC.Recheck.BinaryCert.decodeBinaryCert_records_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BinaryCert.decodeBinaryCert_records_consistent

/-- info: 'IxCC.Recheck.BinaryCert.decode_encode_binaryCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.BinaryCert.decode_encode_binaryCert

/-- info: 'IxCC.Recheck.BinaryCert.toCertBackHalf_rejects_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.BinaryCert.toCertBackHalf_rejects_mismatch

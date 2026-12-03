import Ix.Cert.IxVMBridge.EndToEnd
import Ix.Cert.IxVMBridge.RootFacts

set_option autoImplicit false

/-! # Axioms of the IxVM end-to-end statements

Pins the axioms the headline statements of `Ix.Cert.IxVMBridge` reach. A change fails the
build. -/

/-- info: 'Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase

/-- info: 'Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase

/-- info: 'Ix.Cert.IxVMBridge.prob_twoBatch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.prob_twoBatch_le

/-- info: 'Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness

/-- info: 'Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end

/-- info: 'Ix.Cert.IxVMBridge.claimsFor_ixvmClaimsBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.claimsFor_ixvmClaimsBytes

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks

/-- info: 'Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_fastChecks

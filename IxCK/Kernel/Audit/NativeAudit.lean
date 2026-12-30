import IxCK.Kernel.Audit.FinalCapstones
import IxCK.Kernel.Audit.NativeCapstones
import IxCK.Kernel.Audit.NativeSelfTest
import IxCK.Kernel.Audit.Axioms

/-!
# Exact axiom audit for `Native`, `NativeSeq`, `NativeABI`, and raw-Ixon-bytes `Final`/`Native` entries
-/

#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_has_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesFinal_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_strongModel_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_has_model_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_no_proof_of_False_of [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesSilent_no_proof_of_Empty_of [propext, Classical.choice, Quot.sound]


#guard_module_axioms
  IxCK.Kernel.Checker.NativeTypes
  IxCK.Kernel.Checker.Native
  IxCK.Kernel.Checker.NativeABI
  IxCK.Kernel.Verify.NativeTypes
  IxCK.Kernel.Verify.NativeCore
  IxCK.Kernel.Verify.Native
  IxCK.Kernel.Verify.Cached.NativeRef
  IxCK.Kernel.Verify.Cached.NativeABIRefCore
  IxCK.Kernel.Verify.Cached.NativeABIRef
  IxCK.Kernel.Audit.NativeCapstones
  IxCK.Kernel.Audit.NativeSelfTest


#guard_kernel_axioms Ix.Kernel.nativeABI_of_tasksAccepted [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.Ix.Kernel.nativeABI_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.Ix.Kernel.nativeABI_strongModel_selftest_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.Ix.Kernel.nativeABI_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABI_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.Ix.Kernel.nativeABICached_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.Ix.Kernel.nativeABICached_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeABICached_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkHDeclPairCachedExpected_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeEnvAddBatch_trace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeEnvAddBatch_oversized_byteLen [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeCheckBatch_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.nativeCheckBatchCached_sound [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms Ix.Kernel.checkDeclsNative_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNative_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeq_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeq_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNative_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNative_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeFrom_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeFrom_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeSeq_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsNativeSeq_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclNative_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeBatch_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclNativeSeq_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclsNativeSeqLoop_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkHDeclPairCached_sound [propext, Classical.choice, Quot.sound]


#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNative_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_Empty [propext, Classical.choice, Quot.sound]


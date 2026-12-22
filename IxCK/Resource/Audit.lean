import IxCK.Resource.Proof.CheckSound
import IxCK.Resource.Proof.CanonBridge
import IxCK.Kernel.Audit.Axioms

/-!
# Mode-Soundness Certification Audit (`IxCK.Resource.Audit`)

Pins the exact transitive axiom boundaries of every certified mode-soundness
deliverable (`defaultOk`, `readsRespectErasure`, `check_sound_modeOk`, `f4`,
`checkSound`, the oracle-to-canonical bridge `CanonBridge`, and the strengthened
`f4_strong` / `checkSound_canon` / `checkSound_canon_strong` theorems), and
audits every safe declaration under `IxCK.Resource.Proof` against the standard
logical axioms `[propext, Classical.choice, Quot.sound]`.
-/

#guard_module_axioms_under IxCK.Resource.Proof

#guard_kernel_axioms IxCK.Resource.Proof.defaultOk [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.readsRespectErasure [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.check_sound_modeOk [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.f4 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCK.Resource.Proof.checkDecls_envWF [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.annotateCore_bridge [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.isEquiv_zero_false_not_all_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oWhnf_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oInfer_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.ctorShapes_WScoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oTypeClass_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oNodeClass_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.readProg_classifier_congr_on [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.readProg_classifier_congr [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracle_type_eq_canonA [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracle_node_eq_canonA [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.reads_to_readsCanonA [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canonA [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracle_type_eq_canon_on [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracle_node_eq_canon_on [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.reads_to_readsCanon [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canon [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canon_of_checkDecls [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canon_respectsErasure [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracleCanonBridgeOn_empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracleCompleteAOn_sort_inhabited [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.oracleCanonBridgeOn_sort_inhabited [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.BehavioralAt_imm_bits [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.ArgOkExt_arrow_inhabited [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.f4_strong [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_strong [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canonA_strong [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCK.Resource.Proof.checkSound_canon_strong [propext, Classical.choice, Quot.sound]

/-- info: 'IxCK.Resource.Proof.defaultOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.defaultOk

/-- info: 'IxCK.Resource.Proof.readsRespectErasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.readsRespectErasure

/-- info: 'IxCK.Resource.Proof.check_sound_modeOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.check_sound_modeOk

/-- info: 'IxCK.Resource.Proof.f4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.f4

/-- info: 'IxCK.Resource.Proof.checkSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound

/-- info: 'IxCK.Resource.Proof.checkDecls_envWF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkDecls_envWF

/-- info: 'IxCK.Resource.Proof.oTypeClass_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.oTypeClass_sound

/-- info: 'IxCK.Resource.Proof.oNodeClass_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.oNodeClass_sound

/-- info: 'IxCK.Resource.Proof.readProg_classifier_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.readProg_classifier_congr

/-- info: 'IxCK.Resource.Proof.reads_to_readsCanonA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.reads_to_readsCanonA

/-- info: 'IxCK.Resource.Proof.checkSound_canonA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canonA

/-- info: 'IxCK.Resource.Proof.reads_to_readsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.reads_to_readsCanon

/-- info: 'IxCK.Resource.Proof.checkSound_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canon

/-- info: 'IxCK.Resource.Proof.checkSound_canon_of_checkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canon_of_checkDecls

/-- info: 'IxCK.Resource.Proof.checkSound_canon_respectsErasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canon_respectsErasure

/-- info: 'IxCK.Resource.Proof.oracleCanonBridgeOn_sort_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.oracleCanonBridgeOn_sort_inhabited

/-- info: 'IxCK.Resource.Proof.BehavioralAt_imm_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.BehavioralAt_imm_bits

/-- info: 'IxCK.Resource.Proof.f4_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.f4_strong

/-- info: 'IxCK.Resource.Proof.checkSound_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_strong

/-- info: 'IxCK.Resource.Proof.checkSound_canonA_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canonA_strong

/-- info: 'IxCK.Resource.Proof.checkSound_canon_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCK.Resource.Proof.checkSound_canon_strong

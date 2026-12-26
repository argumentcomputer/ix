import Ix.Cert.ProgramBridge.MultiStarkPrograms
import Ix.Cert.ProgramBridge.Claimed
import Ix.Cert.ProgramBridge.CompiledPackage
import Ix.Cert.ProgramBridge.IxVMSound

set_option autoImplicit false

/-! # Axiom audit of the program bridge

The headline statements of `Ix.Cert.ProgramBridge` depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`; the build fails otherwise.
-/

open Lean in
run_cmd do
  let roots : List Name := [
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_ok,
    ``Ix.Cert.ProgramBridge.buildFromExport_id,
    ``Ix.Cert.ProgramBridge.buildExportedOf_id,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertPerChip_ok,
    ``Ix.Cert.ProgramBridge.buildFromCompiled_id,
    ``Ix.Cert.ProgramBridge.buildFromExportPerChip_id,
    ``Ix.Cert.ProgramBridge.buildExportedOfPerChip_id,
    ``Ix.Cert.ProgramBridge.circuitSoundOf_of_sourceSoundOf,
    ``Ix.Cert.ProgramBridge.circuitSoundOf_true,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_spec,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_spec_of_id,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertFromCompiled_spec,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertFromExportPerChip_spec,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertPerChip_spec,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_fixedTableSem,
    ``Ix.Cert.ProgramBridge.programLink_formalKey,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_exact_of_id,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromCompiled,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromExport_perChip,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_fromExport_perChip,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_exact_perChip,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_result_perChip,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_perChip,
    ``Ix.Cert.ProgramBridge.encodeCompiledIxVMPackage_eq_withReplays_none,
    ``Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip_iff,
    ``Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip_spec,
    ``Ix.Cert.ProgramBridge.compiledIxVMKeyPinPerChip_facts_of_checks,
    ``Ix.Cert.ProgramBridge.compiled_package_sound_of_id_per_chip,
    ``Ix.Cert.ProgramBridge.compiled_package_sound_fromExport_per_chip,
    ``Ix.Cert.ProgramBridge.compiled_package_sound_per_chip,
    ``Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_fromExport_perChip,
    ``Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_perChip,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase_obs,
    ``Ix.Cert.ProgramBridge.circuitSound_iff,
    ``Ix.Cert.ProgramBridge.rootChecksOfB_spec,
    ``Ix.Cert.ProgramBridge.rootFactsOf_of_checks,
    ``Ix.Cert.ProgramBridge.programLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.aggrLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.recursionLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.pair_consumer,
    ``Ix.Cert.ProgramBridge.claimFpOf_digestPair_layout,
    ``Ix.Cert.ProgramBridge.memoFacts_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.circuitSoundClaimedOf_of_sourceSoundOf,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase_claimed,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase_claimed_obs,
    ``Ix.Cert.ProgramBridge.retainedOkB_spec,
    ``Ix.Cert.ProgramBridge.fieldArgsBounded_of_retainedOkB]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

/--
info: 'Ix.Cert.ProgramBridge.buildExportedOfPerChip_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.buildExportedOfPerChip_id

/--
info: 'Ix.Cert.ProgramBridge.buildFromExportPerChip_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.buildFromExportPerChip_id

/--
info: 'Ix.Cert.ProgramBridge.formalKeyOfCertPerChip_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.formalKeyOfCertPerChip_spec

/--
info: 'Ix.Cert.ProgramBridge.formalKeyOfCertFromExportPerChip_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.formalKeyOfCertFromExportPerChip_spec

/--
info: 'Ix.Cert.ProgramBridge.programLink_formalKey_perChip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.programLink_formalKey_perChip

/--
info: 'Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromExport_perChip

/--
info: 'Ix.Cert.ProgramBridge.compiled_package_sound_per_chip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.compiled_package_sound_per_chip

/--
info: 'Ix.Cert.ProgramBridge.compiled_package_sound_fromExport_per_chip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.compiled_package_sound_fromExport_per_chip

/--
info: 'Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_perChip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_perChip

/--
info: 'Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.compiledIxVMLink_of_checks_fromExport_perChip

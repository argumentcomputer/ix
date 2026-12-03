import Ix.Cert.ProgramBridge.MultiStarkPrograms
import Ix.Cert.ProgramBridge.Claimed

set_option autoImplicit false

/-! # Axiom audit of the program bridge

The headline statements of `Ix.Cert.ProgramBridge` depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`; the build fails otherwise.
-/

open Lean in
run_cmd do
  let roots : List Name := [
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_ok,
    ``Ix.Cert.ProgramBridge.buildExportedOf_id,
    ``Ix.Cert.ProgramBridge.circuitSoundOf_of_sourceSoundOf,
    ``Ix.Cert.ProgramBridge.circuitSoundOf_true,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_spec,
    ``Ix.Cert.ProgramBridge.formalKeyOfCertOf_fixedTableSem,
    ``Ix.Cert.ProgramBridge.programLink_formalKey,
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

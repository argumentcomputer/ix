import IxCCAiur.Mutable.Elab.WitnessIO
import IxCCAiur.Mutable.Elab.Soundness
import Ix.Frontend.Elab.CircuitEntryV2Proof

set_option autoImplicit false

/-! # Frozen Axiom Audit for `IxCCAiur.Mutable.Elab` (`VerifyElabV2` Goldilocks Multi-STARK)

Audits the exact Lean axiom footprints of every headline theorem across:
- `IxCCAiur.Mutable.Elab.WitnessIO` (certified arbitrary-length witness-stream ingress +
  prefix preservation + Goldilocks Multi-STARK existential NP soundness),
- `Ix.Frontend.Elab.CircuitEntryV2Proof` (pure first-order `VerifyElabV2` entrypoint soundness,
  `ElabClaimV2` wire decoding, Pollack Defenses 1–5, safe `set_option` allowlist, Tier-1 `Prop`
  witness bundle authenticity, paired `ClaimV1.checkEnv` linkage, and negative-control theorems),
- `IxCCAiur.Mutable.Elab.Soundness` (composed end-to-end Goldilocks Multi-STARK &
  certified-optimized Multi-STARK soundness capstones for `VerifyElabV2`).

Every audited theorem depends strictly on a subset of the standard Lean foundational axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero custom axioms, and zero
compiler-trust axioms.
-/

namespace IxCCAiur.Mutable.Elab.Audit

/-! ### 1. Certified Witness-Stream Ingress (`WitnessIO`) -/

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.mkWitnessFunctionsWithCert_singleCall_discipline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.mkWitnessFunctionsWithCert_singleCall_discipline

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_invariants

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_typecheck_of_withoutTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_typecheck_of_withoutTables

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.evalFn_append_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.evalFn_append_backward

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_entry_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_entry_backward

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_stark_sound_goldilocks_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_stark_sound_goldilocks_general

/-- info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general

/-! ### 2. `VerifyElabV2` Pure First-Order Entrypoint Soundness (`CircuitEntryV2Proof`) -/

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateUtf8SourceSafeBytes_eq_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.validateUtf8SourceSafeBytes_eq_sym

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateSafeOptionBytes_implies_entry_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.validateSafeOptionBytes_implies_entry_ok

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.decodeElabClaimV2Core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.decodeElabClaimV2Core_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.witnessTermDigestCore?_eq_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.witnessTermDigestCore?_eq_v2

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_implies_v2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.validateProofWitnessBundleCore_implies_v2_spec

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_app_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.cInferTypeV2_app_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabWitnessedDecl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.elabWitnessedDecl_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_axiom' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_axiom

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_duplicate_name' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_duplicate_name

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.metaIrAddDecl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.metaIrAddDecl_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.validatePairedClaimV1Core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.validatePairedClaimV1Core_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.verifyElabV2MutableEntry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.verifyElabV2MutableEntry_sound

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_proofWitness_on_def' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.elabOneDecl_rejects_proofWitness_on_def

/-- info: 'Ix.Frontend.Elab.CircuitEntryV2Proof.runMetaIrSteps_rejects_impure_opcode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Frontend.Elab.CircuitEntryV2Proof.runMetaIrSteps_rejects_impure_opcode

/-! ### 3. Composed End-to-End Goldilocks Multi-STARK Capstones (`Soundness`) -/

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.scalarOutputMatch_nat_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.scalarOutputMatch_nat_one_eq

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.firRefinesVerifyElabV2_of_exact_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.firRefinesVerifyElabV2_of_exact_eval

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.compileElabV2_typecheck_and_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.compileElabV2_typecheck_and_invariants

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_stark_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_stark_sound_goldilocks

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_opt_stark_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_opt_stark_sound_goldilocks

/-- info: 'IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_opt_stark_extracts_claim_and_defenses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Elab.Soundness.verifyElabV2_mutable_opt_stark_extracts_claim_and_defenses

end IxCCAiur.Mutable.Elab.Audit

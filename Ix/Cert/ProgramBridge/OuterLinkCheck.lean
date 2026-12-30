import Ix.Cert.ProgramBridge.OuterKey
import Ix.Cert.ProgramBridge.OuterLink

set_option autoImplicit false

/-! # The runnable checks of the outer link

`outerLinkChecksB fri bc callableId plan key` decides what the outer link needs beyond the key
computation itself (`outerKeyOfPlan`), on the key's own system `sys`:

* the key of the UNPADDED outer lowering, `formalKeyOf` of `lowerFullInputs` at the profile's
  blowup with unsegmented ROM and the unpadded fixed tables, exists (its fixed tables are proved to
  be the program's maps, `fixedTableSem_of_formalKey_natView`);
* the padded and unpadded lowerings have, circuit by circuit, the same constraints and lookups
  (`loweredAgreeB`): padding changes only the fixed height and the lookup group size of a table;
* the lookup arguments of the fixed tables read only constants and fixed columns
  (`tablesPrepConstB`), and the padded fixed traces of `sys` pad the unpadded ones (`padRelB`);
* the bounds of the outer system (`outerBoundsOkB`) and `sys.maxLogDegree` within the two-adicity.

This module holds definitions only, so a runner can evaluate the checks compiled.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey

/-- **The runnable checks of the outer link** (see the module docstring). -/
def outerLinkChecksB (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (key : Key) : Bool :=
  match fixedMapsOf bc, key.toSystem with
  | .ok fixedMaps, some sys =>
    let romWidths := romWidthsOfPlan bc plan
    let lb := fri.logBlowup
    let tbls := lowerFixedTables (F := Fp) fixedMaps lb
    let nFn := (lowerPlanFunctionsOrdered callableId plan).length
    let tables₀ := (fixedSourceOf ZMod.val bc).fixedTables
    match formalKeyOf (outerPinnedParams fri)
        (lowerFullInputs callableId plan fixedMaps romWidths lb false .vectorized) tables₀ with
    | .ok k₀ =>
      match k₀.toPinnedSystem with
      | some sys₀ =>
        loweredAgreeB (lowerFullSystem callableId plan fixedMaps romWidths lb false 3 .vectorized)
            ((outerInputs fri callableId plan fixedMaps romWidths).map
              (Ix.Cert.MultiStark.KeyGraph.lowerInput lb goldilocksExtDegree)) &&
          tablesPrepConstB tbls &&
          padRelB sys₀ (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ tables₀) sys
            (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc)) nFn tbls.length &&
          outerBoundsOkB sys romWidths &&
          decide (sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
      | none => false
    | .error _ => false
  | _, _ => false

/-- The outer key and the link checks of a program at an outer profile, as `ProgramSpec.buildOuter`
builds them: the checks on the certificate's bytecode, callable numbering and plan. -/
def ProgramSpec.outerChecks (s : ProgramSpec) (fri : FriParams) : Except String (Key × Bool) := do
  let (built, ex, key) ← s.buildOuter fri
  let bc := certBytecodeOf built.2 ex
  pure (key, outerLinkChecksB fri bc (callableIndexOf bc) built.2.plan key)

/-! ## Verify-time outer key-only checks (`W7` / `R19` G3) -/

/-- **Verify-time structural outer key-only check** runnable on outer verifying-key bytes alone
(dispatching to `OuterCompact.outerKeyChecksPinnedVk`). -/
def outerKeyOnlyCheck (zk : Bool) (profile : String) (vkBytes : ByteArray) : Bool :=
  Ix.Cert.MultiStark.OuterCompact.outerKeyChecksPinnedVk zk profile vkBytes

/-- **Verify-time outer key check with fixed traces** runnable on transparent outer verifying-key
bytes and serialized fixed-trace bytes (dispatching to `OuterCompact.outerKeyCheck false`). -/
def outerKeyWithFixedCheck (profile : String) (vkBytes fixedBytes : ByteArray) : Bool :=
  Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixedBytes

/-- Soundness of `outerKeyOnlyCheck false`: discharges every structural, wire, admissibility,
preset, and gate hypothesis for a transparent outer verifying key at verify time. -/
theorem outerKeyOnlyCheck_transparent_spec {profile : String} {vkBytes : ByteArray}
    (h : outerKeyOnlyCheck false profile vkBytes = true) :
    ∃ P pre k sys,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      decodeKey vkBytes = some k ∧
      k.toSystem = some sys ∧
      k.wireOk = true ∧
      k.check = true ∧
      Ix.Cert.MultiStark.OuterCompact.pinnedFixedMetaOk sys k.preprocessedCommit = true ∧
      Cryptix.CertiFRI.Stark.KeyChecks.oneShardSysOk P pre sys false true = true ∧
      Cryptix.CertiFRI.Stark.KeyChecks.oneShardGateOk P sys = true :=
  Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk_spec h

/-- Soundness of `outerKeyWithFixedCheck`: discharges `keyChecksOneShardNoFixed` or
`keyChecksOneShardImported` directly on the decoded transparent outer key and fixed traces. -/
theorem outerKeyWithFixedCheck_spec {profile : String} {vkBytes fixedBytes : ByteArray}
    (h : outerKeyWithFixedCheck profile vkBytes fixedBytes = true) :
    ∃ P pre k,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      decodeKey vkBytes = some k ∧
      (P.keyChecksOneShardNoFixed pre k true = true ∨
        ∃ T, Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixedBytes = some T ∧
          P.keyChecksOneShardImported pre vkBytes T false true = true) := by
  unfold outerKeyWithFixedCheck Ix.Cert.MultiStark.OuterCompact.outerKeyCheck at h
  simp only [Bool.not_false, Bool.true_and] at h
  cases hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile with
  | none => simp [hP] at h
  | some P =>
    cases hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile with
    | none => simp [hP, hpre] at h
    | some pre =>
      cases hd : decodeKey vkBytes with
      | none => simp [hP, hpre, hd] at h
      | some k =>
        simp only [hP, hpre, hd] at h
        refine ⟨P, pre, k, rfl, rfl, rfl, ?_⟩
        split at h
        · exact Or.inl h
        · cases hT : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixedBytes with
          | none => simp [hT] at h
          | some T =>
            simp only [hT] at h
            exact Or.inr ⟨T, rfl, h⟩

section OuterKeyCheckAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.outerKeyOnlyCheck_transparent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerKeyOnlyCheck_transparent_spec

/-- info: 'Ix.Cert.ProgramBridge.outerKeyWithFixedCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerKeyWithFixedCheck_spec

end OuterKeyCheckAxiomFences

end Ix.Cert.ProgramBridge

import Ix.Cert.ProgramBridge.OuterLinkCheck
import Ix.Cert.ProgramBridge.RootFacts
import Ix.Cert.MultiStark.KeyOfPlanSpec
import Ix.Cert.MultiStark.KeyGraphLink

set_option autoImplicit false

/-! # The outer link of the Lean-computed outer key, from runnable checks

`outerLink_formalKey_of_checks`: let `key` be the transparent outer key `outerKeyOfCertOf`
computes from a certificate `buildExportedOf` builds, at an outer FRI profile `fri`, with system
`sys`, and let `T` be the padded fixed traces of the certificate's bytecode under `sys`. If the
outer link checks (`outerLinkChecksB`) and the root checks (`rootChecksOfB`) pass, `key` commits
to the root of `T` and `OuterLink source entry key sys T entryIdx` holds on the field-tuple
arguments of the entry.

`outerRecursionLink_formalKey_of_checks` is its instance at the recursive verifier,
`MultiStark::verify_multi_stark_proof` on two digests.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (callableIndexFast callableIndexFast_eq)

/-! ## The key graph on the unpinned system -/

/-- The circuits of a key's (unpinned) system are the key's circuit records. -/
theorem toSystem_circuits {k : Key} {sys : System Goldilocks Digest}
    (h : k.toSystem = some sys) : sys.circuits = k.circuits.map KeyCircuit.toCircuit := by
  unfold Key.toSystem Key.buildSystem at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl

/-- **The key-graph semantics on the unpinned system of a refining key**
(`keyGraphSem_of_refines` for `Key.toSystem`). -/
theorem keyGraphSem_of_refines_toSystem {key : Key} {lowered : List (CompiledCircuit Fp)}
    {sys : System Goldilocks Digest} (href : KeyGraphRefinesLowering key lowered)
    (hsys : key.toSystem = some sys) :
    Ix.Cert.IxVMBridge.KeyGraphSem sys lowered := by
  have hc := toSystem_circuits hsys
  have hlen : key.circuits.toList.length = lowered.length := href.length_eq
  unfold Ix.Cert.IxVMBridge.KeyGraphSem
  refine ⟨by rw [hc, Array.size_map, ← Array.length_toList, hlen], ?_⟩
  intro ci hci R _ φ v
  have hciK : ci < key.circuits.size := by rw [← Array.length_toList, hlen]; exact hci
  have hR : CircuitRefines key.circuits[ci] lowered[ci] := by
    have := (List.forall₂_iff_get.mp href).2 ci (by rw [Array.length_toList]; exact hciK) hci
    simpa using this
  have hget : sys.circuits.getD ci default = key.circuits[ci].toCircuit := by
    rw [hc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciK]
    rfl
  have hι : ∀ x : Fp, (fun x => φ (Goldilocks.toZMod x)) (toFelt x) = φ x := fun x => by
    simp only [toZMod_toFelt]
  rw [hget]
  unfold Ix.Cert.IxVMBridge.keyNodeVal Ix.Cert.IxVMBridge.loweredExprVal
  refine ⟨fun hz => (hR.zeros (fun x => φ (Goldilocks.toZMod x)) φ hι v).mp hz, ?_⟩
  exact List.Perm.of_eq (hR.lookups (fun x => φ (Goldilocks.toZMod x)) φ hι v)

/-! ## The specs of the key and the checks -/

variable {source : Circuit.System Fp} {id : String → Except String Nat}

theorem outerKeyOfPlan_spec {fri : FriParams} {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    (h : outerKeyOfPlan fri bc callableId plan = .ok key) :
    ∃ fixedMaps k, fixedMapsOf bc = .ok fixedMaps ∧
      formalKeyOf (outerPinnedParams fri)
        (outerInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan))
        (outerTables fri bc) = .ok k ∧
      key = unpinKey k ∧ outerKeyFixedOk key (outerTables fri bc) = true ∧
      outerPlanKeyCheck plan (romWidthsOfPlan bc plan) = true ∧
      fixedTablesCheck bc source callableId = true := by
  unfold outerKeyOfPlan at h
  split at h
  · cases h
  · rename_i fixedMaps hfm
    split at h
    · cases h
    · rename_i k hk
      split at h
      · rename_i h1
        split at h
        · rename_i h2
          split at h
          · rename_i h3
            cases h
            exact ⟨fixedMaps, k, hfm, hk, rfl, h1, h2, h3⟩
          · cases h
        · cases h
      · cases h

theorem outerKeyFixedOk_spec {k : Key} {tables : Array Ix.Cert.MultiStark.FixedTables.Table}
    {sys : System Goldilocks Digest} (h : outerKeyFixedOk k tables = true)
    (hsys : k.toSystem = some sys) :
    k.check = true ∧ k.wireOk = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys tables)] := by
  unfold outerKeyFixedOk at h
  simp only [Bool.and_eq_true, hsys] at h
  obtain ⟨⟨hc, hw⟩, hf⟩ := h
  refine ⟨hc, hw, ?_⟩
  split at hf
  · cases hf
  · rename_i cap hcap
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨hsize, -⟩, hroot⟩ := hf
    rw [hcap]
    congr 1
    apply Array.ext
    · simpa using hsize
    · intro i hi _
      have hi0 : i = 0 := by omega
      subst hi0
      have := hroot
      rw [Array.getElem?_eq_getElem hi] at this
      simpa using this

theorem outerPlanKeyCheck_spec {plan : Grouping.Plan source id} {romWidths : List ℕ}
    (h : outerPlanKeyCheck plan romWidths = true) :
    (circuitNames plan).Nodup ∧ romWidths.Nodup ∧ (∀ w ∈ romWidths, w < 2 ^ 63) ∧
      (∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63) ∧
      (∀ c ∈ allChips plan, checkChipEnables c = true) := by
  simp only [outerPlanKeyCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hr⟩, hlt⟩, hmem⟩, hen⟩ := h
  exact ⟨hn, hr, hlt, hmem, hen⟩

/-- What the outer link checks give, on the key's system `sys`. -/
theorem outerLinkChecksB_spec {fri : FriParams} {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta}
    (h : outerLinkChecksB fri bc callableId plan key = true) (hsys : key.toSystem = some sys)
    (hfm : fixedMapsOf bc = .ok fixedMaps) :
    ∃ k₀ sys₀,
      formalKeyOf (outerPinnedParams fri)
        (lowerFullInputs callableId plan fixedMaps (romWidthsOfPlan bc plan) fri.logBlowup false
          .vectorized) (fixedSourceOf ZMod.val bc).fixedTables = .ok k₀ ∧
      k₀.toPinnedSystem = some sys₀ ∧
      loweredAgreeB
        (lowerFullSystem callableId plan fixedMaps (romWidthsOfPlan bc plan) fri.logBlowup false 3
          .vectorized)
        ((outerInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan)).map
          (Ix.Cert.MultiStark.KeyGraph.lowerInput fri.logBlowup goldilocksExtDegree)) = true ∧
      tablesPrepConstB (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup) = true ∧
      padRelB sys₀ (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ (fixedSourceOf ZMod.val bc).fixedTables) sys
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc))
        (lowerPlanFunctionsOrdered callableId plan).length
        (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup).length = true ∧
      outerBoundsOkB sys (romWidthsOfPlan bc plan) = true ∧
      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  unfold outerLinkChecksB at h
  rw [hfm, hsys] at h
  simp only at h
  split at h
  · rename_i k₀ hk₀
    split at h
    · rename_i sys₀ hs₀
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ha, hp⟩, hr⟩, hb⟩, ht⟩ := h
      exact ⟨k₀, sys₀, hk₀, hs₀, ha, hp, hr, hb, ht⟩
    · cases h
  · cases h

/-! ## The link -/

/-- **The outer link of the Lean-computed outer key, from runnable checks** (see the module
docstring). -/
theorem outerLink_formalKey_of_checks {src : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {key : Key}
    {sys : System Goldilocks Digest}
    (hb : buildExportedOf src entry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [entry] = .ok ex)
    (hk : outerKeyOfCertOf fri cert ex entryIdx = .ok key) (hsys : key.toSystem = some sys)
    (hlink : outerLinkChecksB fri (certBytecodeOf cert ex)
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri (certBytecodeOf cert ex))
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (OuterLink src entry key sys T entryIdx (tupleArgs (widths := widths))
        (tupleWords (widths := widths))) := by
  intro T
  set bc := certBytecodeOf cert ex with hbc
  set cid := callableIndexOf bc with hcid
  rw [callableIndexFast_eq] at hchk
  have R := rootFactsOf_of_checks (rootChecksOfB_spec hchk)
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  have hidOk : ∀ x n, id x = .ok n → n = cid x := fun x n h => buildIdOf_ok (hid ▸ h)
  unfold outerKeyOfCertOf at hk
  simp only at hk
  split at hk
  swap
  · cases hk
  obtain ⟨fixedMaps, k₁, hfm, hk₁, rfl, hfix, hplan, hft⟩ := outerKeyOfPlan_spec hk
  obtain ⟨k₀, sys₀, hk₀, hs₀, hagree, hprep, hpad, hbounds, htwo⟩ :=
    outerLinkChecksB_spec hlink hsys hfm
  obtain ⟨hn, hrn, hrlt, hmem, hen⟩ := outerPlanKeyCheck_spec hplan
  obtain ⟨hrows, hrom, hlk⟩ := outerBoundsOkB_spec hbounds
  /- The key graph of the padded key, on `sys`, read on the unpadded lowering. -/
  have href : KeyGraphRefinesLowering (unpinKey k₁)
      ((outerInputs fri cid cert.plan fixedMaps (romWidthsOfPlan bc cert.plan)).map
        (Ix.Cert.MultiStark.KeyGraph.lowerInput fri.logBlowup goldilocksExtDegree)) := by
    have h := formalKeyOf_refines hk₁
    exact h
  have hsem := keyGraphSem_of_agree hagree (keyGraphSem_of_refines_toSystem href hsys)
  /- The fixed tables: those of the unpadded key, then padded. -/
  have hfmEq := fixedMapsOf_ok hfm
  have hft' := hft
  simp only [fixedTablesCheck, Bool.and_eq_true] at hft'
  have hsem₀ : FixedTableSem sys₀ (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ (fixedSourceOf ZMod.val bc).fixedTables)
      (Depth.system cert.cfg cert.prepared.system) cid
      (lowerPlanFunctionsOrdered cid cert.plan).length
      (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup) := by
    subst hfmEq
    rw [fixedSourceOf_eq_natView] at hk₀ hft' ⊢
    exact fixedTableSem_of_formalKey_natView (romWidths := romWidthsOfPlan bc cert.plan)
      (lb := fri.logBlowup) (segmented := false) (romLayout := .vectorized) ZMod.val bc
      (Depth.system cert.cfg cert.prepared.system) hk₀ hs₀ hft'.1 hft'.2
  have hfixSem := fixedTableSem_of_padRel hsem₀ hprep hpad
  /- The commitment. -/
  obtain ⟨-, -, hroot⟩ := outerKeyFixedOk_spec hfix hsys
  refine ⟨hroot, ⟨{
    logBlowup := fri.logBlowup
    id := id
    cert := cert
    callableId := cid
    idOk := hidOk
    fixedMaps := fixedMaps
    romWidths := romWidthsOfPlan bc cert.plan
    names := hn
    romNodup := hrn
    romWidthsLt := hrlt
    memWidth := hmem
    enables := hen
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfixSem
      exact hfixSem
    rowsBound := hrows
    romBound := hrom
    lookupBound := hlk
    twoMax := htwo
    root := R }⟩⟩

/-- **The recursive verifier's outer link, from runnable checks**: `outerLink_formalKey_of_checks`
at `MultiStark::verify_multi_stark_proof`, whose public input is two digests. -/
theorem outerRecursionLink_formalKey_of_checks {id : String → Except String Nat}
    {cert : CompiledCertOf recursionSource recursionEntry id} {ex : Aiur.Execution.Export Fp}
    {fri : FriParams} {key : Key} {sys : System Goldilocks Digest}
    (hb : buildExportedOf recursionSource recursionEntry MultiStark.functionGroups =
      .ok ⟨id, cert⟩)
    (hex : recursionSource.exportExecution [recursionEntry] = .ok ex)
    (hk : outerKeyOfCertOf fri cert ex recursionEntryIndex = .ok key)
    (hsys : key.toSystem = some sys)
    (hlink : outerLinkChecksB fri (certBytecodeOf cert ex)
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      recursionEntryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri (certBytecodeOf cert ex))
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
        (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))) :=
  outerLink_formalKey_of_checks hb hex hk hsys hlink hchk

end Ix.Cert.ProgramBridge

import Ix.Cert.ProgramBridge.SegOuterKey
import Ix.Cert.ProgramBridge.OuterLinkKey

set_option autoImplicit false

/-! # The segmented link of the Lean-computed hop-1 key, from runnable checks

`SegOuterKey` computes the key of a segmented batch hop (`segOuterKeyOfCertOf`: segmented ROM,
padded fixed tables, the lookup grouping of `LookupGroupPolicy::FriAware`, pinning flag set). This
file proves what that computation gives:

* `keyCircuitOf_refines_of_constraints`: the key circuit `keyCircuitOf` computes from an input
  against ANY lowered circuit with the constraints of `KeyGraph.lowerInput` of that input refines
  that lowered circuit (`CircuitRefines`). `keyCircuitOf_refines` is the case of `lowerInput`
  itself; the lookups of the lowered circuit are matched one by one against the input's, so their
  order and grouping are free;
* `keyCircuitOf_segLowerInput_refines`: the case of the `FriAware` lowering;
* `formalKeyOfWith_refines`, `segOuterKeyOfPlan_refines`: the key refines the policy-aware
  lowering of its inputs, circuit by circuit (`KeyGraphRefinesLowering`);
* `segOuterKeyOfPlan_checks`: the key passes `Key.check` and `Key.wireOk` and has the outer
  parameters with the pinning flag set;
* `segOuterLink_formalKey_of_checks`: for the key `segOuterKeyOfCertOf` computes from a
  certificate `buildExportedOf` builds, with pinned system `sys`, if the link checks
  (`segOuterLinkChecksB`) and the root checks (`rootChecksOfB`) pass, then
  `SegOuterLink source entry key sys T entryIdx` holds on the field-tuple arguments of the entry,
  `T` the padded fixed traces of the certificate's bytecode under `sys`.

The route of the key-graph field: the key refines the `FriAware` lowering of the padded segmented
inputs; that lowering has the constraints and, up to order, the lookups of the legacy lowering
(`keyGraphSem_of_policy`); the legacy lowering of the padded inputs agrees with
`lowerFullSystem … true …` circuit by circuit (`loweredAgreeB`, a runnable check). The fixed
tables: those of the key of the unpadded segmented lowering, then padded (`padRelB`).

The commitment of the key to the root of `T` is not restated here: it is a conjunct of
`Profile.keyChecksPinnedImported`, which the per-hop theorem takes on the key bytes.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.KeyGraph

/-- **A key circuit computed by `keyCircuitOf` against a lowered circuit with the constraints of
`lowerInput` refines that lowered circuit.** The proof of `keyCircuitOf_refines`, which reads the
lowered circuit through its constraints only: its lookups are matched against the input's. -/
theorem keyCircuitOf_refines_of_constraints {logBlowup ext : Nat} {inp : CircuitInput Fp}
    {c : CompiledCircuit Fp} {kc : KeyCircuit}
    (hc : c.constraints = (lowerInput logBlowup ext inp).constraints)
    (h : keyCircuitOf toFelt inp c = .ok kc) :
    CircuitRefines kc c := by
  simp only [keyCircuitOf, bind, Except.bind] at h
  cases hg : compileGraph inp with
  | error _ => simp only [hg] at h; cases h
  | ok g =>
    simp only [hg] at h
    cases hl : c.lookups.mapM (matchLookup inp.lookups g.lookups) with
    | error _ => simp only [hl] at h; cases h
    | ok lks =>
      simp only [hl] at h
      split at h
      · rename_i hplain
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hmatch := mapM_except_forall₂ _ hl
        refine ⟨rfl, rfl, rfl, rfl, hplain, ?_, ?_⟩
        · intro R _ ι embed hι v
          have hcomp : ι ∘ toFelt = ⇑embed := funext hι
          obtain ⟨_, _, _, _, hiff⟩ := compileGraph_sound embed v hg
          have hlow := lowerInput_constraints_iff embed v logBlowup ext inp
          rw [← hc] at hlow
          simp only [sweep_map_mapNode, hcomp]
          refine Iff.trans ?_ (hiff.trans hlow.symm)
          exact forall_congr' fun z => by simp only [List.mem_toArray]
        · intro R _ ι embed hι v
          have hcomp : ι ∘ toFelt = ⇑embed := funext hι
          obtain ⟨_, _, hvals, _, _⟩ := compileGraph_sound embed v hg
          simp only [sweep_map_mapNode, hcomp, Array.toList_map,
            List.map_map]
          have hzip := zip_of_map_eq hvals
          clear hl hg hplain hc
          generalize c.lookups = ls at hmatch ⊢
          induction hmatch with
          | nil => rfl
          | cons hx _ ih =>
            rename_i l id _ _
            simp only [List.map_cons, List.cons.injEq]
            refine ⟨?_, ih⟩
            have := hzip _ (matchLookup_mem hx)
            exact this
      · cases h

end Ix.Cert.MultiStark.FormalKey

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.IxVMBridge (callableIndexFast callableIndexFast_eq)

/-! ## The key refines its policy-aware lowering -/

/-- **One key circuit computed against the `FriAware` lowering of its input refines it.** -/
theorem keyCircuitOf_segLowerInput_refines {fri : FriParams} {inp : CircuitInput Fp}
    {kc : KeyCircuit} (h : keyCircuitOf toFelt inp (segLowerInput fri inp) = .ok kc) :
    CircuitRefines kc (segLowerInput fri inp) :=
  keyCircuitOf_refines_of_constraints (logBlowup := fri.logBlowup) (ext := goldilocksExtDegree)
    (Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy_constraints_eq fri.logBlowup
      goldilocksExtDegree false fri.numQueries .friAware inp) h

theorem formalKeyOfWith_circuits {lower : CircuitInput Fp → CompiledCircuit Fp}
    {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array Ix.Cert.MultiStark.FixedTables.Table} {k : Key}
    (h : formalKeyOfWith lower params inputs tables = .ok k) :
    ∃ cs, (inputs.mapM fun inp => keyCircuitOf toFelt inp (lower inp)) = .ok cs ∧
      k.circuits = cs.toArray := by
  unfold formalKeyOfWith at h
  split at h
  · cases h
  · rename_i cs hcs
    refine ⟨cs, hcs, ?_⟩
    split at h
    · exact (assembleKey_spec h).1
    · split at h
      · cases h
      · rename_i template ht
        exact (withFixedRoot_spec h).1.trans (assembleKey_spec ht).1

/-- **The checks of a key computed by `formalKeyOfWith`**: it passes `Key.check` and
`Key.wireOk` and carries the given parameters. -/
theorem formalKeyOfWith_checks {lower : CircuitInput Fp → CompiledCircuit Fp}
    {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array Ix.Cert.MultiStark.FixedTables.Table} {k : Key}
    (h : formalKeyOfWith lower params inputs tables = .ok k) :
    k.check = true ∧ k.wireOk = true ∧ k.params = params := by
  unfold formalKeyOfWith at h
  split at h
  · cases h
  · split at h
    · obtain ⟨_, hp, _, hchk, hw⟩ := assembleKey_spec h
      exact ⟨hchk, hw, hp⟩
    · split at h
      · cases h
      · rename_i template ht
        obtain ⟨_, hpt, _, _, _⟩ := assembleKey_spec ht
        obtain ⟨_, hpk, hchk, hw, _⟩ := withFixedRoot_spec h
        exact ⟨hchk, hw, hpk.trans hpt⟩

/-- **A key computed by `formalKeyOfWith lower` refines the lowering `lower` of its inputs**,
when every key circuit computed against `lower` of its input refines it. -/
theorem formalKeyOfWith_refines {lower : CircuitInput Fp → CompiledCircuit Fp}
    {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array Ix.Cert.MultiStark.FixedTables.Table} {k : Key}
    (hl : ∀ (inp : CircuitInput Fp) (kc : KeyCircuit),
      keyCircuitOf toFelt inp (lower inp) = .ok kc → CircuitRefines kc (lower inp))
    (h : formalKeyOfWith lower params inputs tables = .ok k) :
    KeyGraphRefinesLowering k (inputs.map lower) := by
  obtain ⟨cs, hcs, hk⟩ := formalKeyOfWith_circuits h
  unfold KeyGraphRefinesLowering
  rw [hk, List.toList_toArray]
  have hf := mapM_except_forall₂ _ hcs
  rw [List.forall₂_map_right_iff]
  exact (hf.imp fun _ _ hx => hl _ _ hx).flip

/-! ## The specs of the key and the checks -/

variable {source : Circuit.System Fp} {id : String → Except String Nat}

theorem segOuterKeyOfPlan_spec {fri : FriParams} {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    (h : segOuterKeyOfPlan fri bc callableId plan = .ok key) :
    ∃ fixedMaps, fixedMapsOf bc = .ok fixedMaps ∧
      formalKeyOfWith (segLowerInput fri) (outerPinnedParams fri)
        (segOuterInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan))
        (outerTables fri bc) = .ok key ∧
      outerPlanKeyCheck plan (romWidthsOfPlan bc plan) = true ∧
      fixedTablesCheck bc source callableId = true := by
  unfold segOuterKeyOfPlan at h
  split at h
  · cases h
  · rename_i fixedMaps hfm
    split at h
    · cases h
    · rename_i k hk
      split at h
      · rename_i h2
        split at h
        · rename_i h3
          cases h
          exact ⟨fixedMaps, hfm, hk, h2, h3⟩
        · cases h
      · cases h

/-- **The key of a segmented batch hop refines the `FriAware` lowering of its inputs.** -/
theorem segOuterKeyOfPlan_refines {fri : FriParams} {bc : Bytecode Fp}
    {callableId : String → Nat} {plan : Grouping.Plan source id} {key : Key}
    {fixedMaps : List FixedMapMeta}
    (h : segOuterKeyOfPlan fri bc callableId plan = .ok key)
    (hfm : fixedMapsOf bc = .ok fixedMaps) :
    KeyGraphRefinesLowering key
      ((segOuterInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan)).map
        (segLowerInput fri)) := by
  obtain ⟨fixedMaps', hfm', hk, -, -⟩ := segOuterKeyOfPlan_spec h
  rw [hfm] at hfm'
  cases hfm'
  exact formalKeyOfWith_refines (fun _ _ hx => keyCircuitOf_segLowerInput_refines hx) hk

/-- **The checks of the key of a segmented batch hop**: `Key.check`, `Key.wireOk`, and the outer
parameters with the stage-1 pinning flag set. -/
theorem segOuterKeyOfPlan_checks {fri : FriParams} {bc : Bytecode Fp}
    {callableId : String → Nat} {plan : Grouping.Plan source id} {key : Key}
    (h : segOuterKeyOfPlan fri bc callableId plan = .ok key) :
    key.check = true ∧ key.wireOk = true ∧ key.params = outerPinnedParams fri := by
  obtain ⟨_, -, hk, -, -⟩ := segOuterKeyOfPlan_spec h
  exact formalKeyOfWith_checks hk

/-- The checks of the key of a certificate (`segOuterKeyOfPlan_checks`). -/
theorem segOuterKeyOfCertOf_checks {src : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {key : Key}
    (h : segOuterKeyOfCertOf fri cert ex entryIdx = .ok key) :
    key.check = true ∧ key.wireOk = true ∧ key.params = outerPinnedParams fri := by
  unfold segOuterKeyOfCertOf at h
  simp only at h
  split at h
  · exact segOuterKeyOfPlan_checks h
  · cases h

/-- **The key of a certificate decodes from its own encoding.** -/
theorem segOuterKeyOfCertOf_decode {src : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {key : Key}
    (h : segOuterKeyOfCertOf fri cert ex entryIdx = .ok key) :
    decodeKey (encodeKey key) = some key := by
  obtain ⟨hc, hw, -⟩ := segOuterKeyOfCertOf_checks h
  exact decodeKey_encodeKey key (Key.wireOk_spec hw) hc

/-- What the segmented link checks give, on the key's pinned system `sys`. -/
theorem segOuterLinkChecksB_spec {fri : FriParams} {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta}
    (h : segOuterLinkChecksB fri bc callableId plan key = true)
    (hsys : key.toPinnedSystem = some sys) (hfm : fixedMapsOf bc = .ok fixedMaps) :
    ∃ k₀ sys₀,
      formalKeyOf (outerPinnedParams fri)
        (lowerFullInputs callableId plan fixedMaps (romWidthsOfPlan bc plan) fri.logBlowup true
          .vectorized) (fixedSourceOf ZMod.val bc).fixedTables = .ok k₀ ∧
      k₀.toPinnedSystem = some sys₀ ∧
      loweredAgreeB
        (lowerFullSystem callableId plan fixedMaps (romWidthsOfPlan bc plan) fri.logBlowup true 3
          .vectorized)
        ((segOuterInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan)).map
          (lowerInput fri.logBlowup goldilocksExtDegree)) = true ∧
      tablesPrepConstB (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup) = true ∧
      padRelB sys₀
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ (fixedSourceOf ZMod.val bc).fixedTables)
        sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc))
        (lowerPlanFunctionsOrdered callableId plan).length
        (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup).length = true ∧
      segKeyRomOkB key (romWidthsOfPlan bc plan)
        ((lowerPlanFunctionsOrdered callableId plan).length +
          (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup).length) = true := by
  unfold segOuterLinkChecksB at h
  rw [hfm, hsys] at h
  simp only at h
  split at h
  · rename_i k₀ hk₀
    split at h
    · rename_i sys₀ hs₀
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hp⟩, hr⟩, hrom⟩ := h
      exact ⟨k₀, sys₀, hk₀, hs₀, ha, hp, hr, hrom⟩
    · cases h
  · cases h

/-! ## The link -/

/-- **The segmented link of the Lean-computed hop-1 key, from runnable checks** (see the module
docstring), with its certificate: the link's numbering and certificate are the ones the key was
computed from, so a check on that certificate (`retainedOkB`) is a check on the link's. -/
theorem segOuterLink_formalKey_of_checks_cert {src : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {key : Key}
    {sys : System Goldilocks Digest}
    (hb : buildExportedOf src entry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [entry] = .ok ex)
    (hk : segOuterKeyOfCertOf fri cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hlink : segOuterLinkChecksB fri (certBytecodeOf cert ex)
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    ∃ L : SegOuterLink src entry key sys
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri (certBytecodeOf cert ex)))
      entryIdx (tupleArgs (widths := widths)) (tupleWords (widths := widths)),
      (⟨L.id, L.cert⟩ : Σ id : String → Except String Nat, CompiledCertOf src entry id) =
        ⟨id, cert⟩ := by
  set bc := certBytecodeOf cert ex with hbc
  set cid := callableIndexOf bc with hcid
  rw [callableIndexFast_eq] at hchk
  have R := rootFactsOf_of_checks (rootChecksOfB_spec hchk)
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  have hidOk : ∀ x n, id x = .ok n → n = cid x := fun x n h => buildIdOf_ok (hid ▸ h)
  unfold segOuterKeyOfCertOf at hk
  simp only at hk
  split at hk
  swap
  · cases hk
  obtain ⟨fixedMaps, hfm, hk₁, hplan, hft⟩ := segOuterKeyOfPlan_spec hk
  obtain ⟨k₀, sys₀, hk₀, hs₀, hagree, hprep, hpad, hromB⟩ :=
    segOuterLinkChecksB_spec hlink hsys hfm
  obtain ⟨hn, hrn, hrlt, hmem, hen⟩ := outerPlanKeyCheck_spec hplan
  obtain ⟨hkeyRom, hlanes⟩ := segKeyRomOkB_spec hromB
  /- The key graph, on the pinned system: the `FriAware` lowering of the padded segmented inputs,
  then the legacy lowering of the same inputs, then the unpadded lowering. -/
  have href : KeyGraphRefinesLowering key
      ((segOuterInputs fri cid cert.plan fixedMaps (romWidthsOfPlan bc cert.plan)).map
        (segLowerInput fri)) :=
    formalKeyOfWith_refines (fun _ _ hx => keyCircuitOf_segLowerInput_refines hx) hk₁
  have hsemP : Ix.Cert.IxVMBridge.KeyGraphSem sys
      ((segOuterInputs fri cid cert.plan fixedMaps (romWidthsOfPlan bc cert.plan)).map
        (Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy fri.logBlowup goldilocksExtDegree
          false fri.numQueries .friAware)) :=
    keyGraphSem_of_refines href hsys
  have hsem := keyGraphSem_of_agree hagree
    (keyGraphSem_of_policy _ fri.logBlowup false fri.numQueries .friAware hsemP)
  /- The fixed tables: those of the unpadded key, then padded. -/
  have hfmEq := fixedMapsOf_ok hfm
  have hft' := hft
  simp only [fixedTablesCheck, Bool.and_eq_true] at hft'
  have hsem₀ : FixedTableSem sys₀
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ (fixedSourceOf ZMod.val bc).fixedTables)
      (Depth.system cert.cfg cert.prepared.system) cid
      (lowerPlanFunctionsOrdered cid cert.plan).length
      (lowerFixedTables (F := Fp) fixedMaps fri.logBlowup) := by
    subst hfmEq
    rw [fixedSourceOf_eq_natView] at hk₀ hft' ⊢
    exact fixedTableSem_of_formalKey_natView (romWidths := romWidthsOfPlan bc cert.plan)
      (lb := fri.logBlowup) (segmented := true) (romLayout := .vectorized) ZMod.val bc
      (Depth.system cert.cfg cert.prepared.system) hk₀ hs₀ hft'.1 hft'.2
  have hfixSem := fixedTableSem_of_padRel hsem₀ hprep hpad
  exact ⟨{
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
    keyRom := hkeyRom
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfixSem
      exact hfixSem
    romLanes := hlanes
    root := R }, rfl⟩

/-- **The segmented link of the Lean-computed hop-1 key, from runnable checks.** -/
theorem segOuterLink_formalKey_of_checks {src : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {key : Key}
    {sys : System Goldilocks Digest}
    (hb : buildExportedOf src entry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [entry] = .ok ex)
    (hk : segOuterKeyOfCertOf fri cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hlink : segOuterLinkChecksB fri (certBytecodeOf cert ex)
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan key = true)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true) :
    Nonempty (SegOuterLink src entry key sys
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri (certBytecodeOf cert ex)))
      entryIdx (tupleArgs (widths := widths)) (tupleWords (widths := widths))) := by
  obtain ⟨L, -⟩ := segOuterLink_formalKey_of_checks_cert hb hex hk hsys hlink hchk
  exact ⟨L⟩

/-! ## Axiom fence -/

/-- info: 'Ix.Cert.MultiStark.FormalKey.keyCircuitOf_refines_of_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.FormalKey.keyCircuitOf_refines_of_constraints

/-- info: 'Ix.Cert.ProgramBridge.segOuterKeyOfPlan_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterKeyOfPlan_refines

/-- info: 'Ix.Cert.ProgramBridge.segOuterKeyOfPlan_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterKeyOfPlan_checks

/-- info: 'Ix.Cert.ProgramBridge.segOuterKeyOfCertOf_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterKeyOfCertOf_decode

/-- info: 'Ix.Cert.ProgramBridge.segOuterLink_formalKey_of_checks_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterLink_formalKey_of_checks_cert

/-- info: 'Ix.Cert.ProgramBridge.segOuterLink_formalKey_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterLink_formalKey_of_checks

end Ix.Cert.ProgramBridge

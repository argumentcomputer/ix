import Ix.Cert.MultiStark.KeyOfPlan
import Ix.Cert.MultiStark.FormalKeySem
import Ix.Cert.MultiStark.FixedTableLink

/-! # The facts of a key computed by `keyOfPlan`

`PlanKeyFacts key plan callableId fixedMaps romWidths` collects what a consumer of a verifying
key needs about the grouping plan it was computed from, at the batch backend's lowering
parameters: the facts `planKeyCheck` decides (`planKeyCheck_sound`) and the refinement of the
lowered system by the key graph (`formalKeyOf_refines_lowerFullSystem`). `keyOfPlan_spec`: a key
computed by `keyOfPlan` has them, with the fixed-map metadata and the ROM widths of the bytecode.
`keyOfPlan_fixedTableSem`: its fixed traces satisfy `FixedTableSem` for the plan's system, from
the fixed-table checks `keyOfPlan` runs (`fixedTablesCheck`).
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)

variable {source : Circuit.System Fp} {id : String → Except String Nat}

/-- **The static facts of a key and a plan**, at the batch backend's lowering parameters
(blowup `2 ^ 2`, segmented memory, extension degree `3`, vectorized ROM). The ROM circuit of the
`j`-th width is circuit `nFn + nTbl + j` of the key, after the `nFn` function circuits and the
`nTbl` fixed-table circuits. -/
structure PlanKeyFacts (key : Key) (plan : Grouping.Plan source id) (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) : Prop where
  names : (circuitNames plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips plan, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((lowerPlanFunctionsOrdered callableId plan).length +
          (lowerFixedTables (F := Fp) fixedMaps 2).length + j) default)
  refines : KeyGraphRefinesLowering key
    (lowerFullSystem callableId plan fixedMaps romWidths 2 true 3 .vectorized)

theorem planKeyCheck_sound {key : Key} {plan : Grouping.Plan source id}
    {callableId : String → Nat} {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    (h : planKeyCheck key plan romWidths
      ((lowerPlanFunctionsOrdered callableId plan).length +
        (lowerFixedTables (F := Fp) fixedMaps 2).length) = true)
    (href : KeyGraphRefinesLowering key
      (lowerFullSystem callableId plan fixedMaps romWidths 2 true 3 .vectorized)) :
    PlanKeyFacts key plan callableId fixedMaps romWidths := by
  simp only [planKeyCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hr⟩, hlt⟩, hmem⟩, hen⟩, hkr⟩, hl⟩ := h
  refine ⟨hn, hr, hlt, hmem, hen, hkr, fun j hj => ?_, href⟩
  have := hl j (List.mem_range.mpr hj)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this

/-- **The facts of a key computed by `keyOfPlan`**: the fixed-map metadata of the bytecode is
well formed, and the key, the plan, the callable numbering, the fixed maps and the ROM widths of
the bytecode satisfy `PlanKeyFacts`. -/
theorem keyOfPlan_spec {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key} (h : keyOfPlan bc callableId plan = .ok key) :
    ∃ fixedMaps, fixedMapsOf bc = .ok fixedMaps ∧
      PlanKeyFacts key plan callableId fixedMaps (romWidthsOfPlan bc plan) := by
  unfold keyOfPlan at h
  cases hfm : fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    refine ⟨fixedMaps, rfl, ?_⟩
    cases hk : formalKeyOf batchKeyParams
        (lowerPlanFunctionsOrdered callableId plan ++
            lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (romWidthsOfPlan bc plan) true .vectorized)
        (fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · rename_i hc
        cases h
        exact planKeyCheck_sound ((Bool.and_eq_true _ _).mp hc).1
          (formalKeyOf_refines_lowerFullSystem
            (params := batchKeyParams) (segmented := true) (romLayout := .vectorized) hk)
      · cases h

/-- **The fixed traces of a key computed by `keyOfPlan`.** With `sys` the key's pinned system and
`T = fixedTrace sys tables` the fixed traces of the bytecode's fixed tables, the key commits to
the root of `T`, or to nothing when no lowered fixed table has rows, and `T` satisfies
`FixedTableSem` for the plan's system `source`, the callable numbering, the function circuits of
the plan and the lowered fixed tables of the bytecode's fixed-map metadata. -/
theorem keyOfPlan_fixedTableSem {bc : Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (h : keyOfPlan bc callableId plan = .ok key) (hsys : key.toPinnedSystem = some sys) :
    ∃ fixedMaps, fixedMapsOf bc = .ok fixedMaps ∧
      (key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables)] ∨
        (key.preprocessedCommit = none ∧
          ∀ (i : Nat) (hi : i < (lowerFixedTables (F := Fp) fixedMaps 2).length),
            ((lowerFixedTables (F := Fp) fixedMaps 2)[i]'hi).preprocessed.height = 0)) ∧
      FixedTableSem sys (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables)
        source callableId (lowerPlanFunctionsOrdered callableId plan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  unfold keyOfPlan at h
  cases hfm : fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    refine ⟨fixedMaps, rfl, ?_⟩
    have hfmEq := fixedMapsOf_ok hfm
    cases hk : formalKeyOf batchKeyParams
        (lowerPlanFunctionsOrdered callableId plan ++
            lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (romWidthsOfPlan bc plan) true .vectorized)
        (fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · rename_i hc
        cases h
        have hft := ((Bool.and_eq_true _ _).mp hc).2
        simp only [fixedTablesCheck, Bool.and_eq_true] at hft
        have hcom := formalKeyOf_commit hk hsys
        subst hfmEq
        rw [fixedSourceOf_eq_natView] at hk hft hcom ⊢
        have hsem := fixedTableSem_of_formalKey_natView (romWidths := romWidthsOfPlan bc plan)
          (lb := 2) (segmented := true) (romLayout := .vectorized) ZMod.val bc source hk hsys
          hft.1 hft.2
        exact ⟨commit_of_fixedTableSem hcom hsys hsem, hsem⟩
      · cases h

/-- **The static facts of a key and a vectorized plan**, at the batch backend's lowering
parameters (blowup `2 ^ 2`, segmented memory, extension degree `3`, vectorized ROM). -/
structure VectorizedPlanKeyFacts (key : Key)
    (vplan : Optimized.Vectorize.VectorizedPlan source id) (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) : Prop where
  validLanesCapped : vplan.checkValidLanesCapped = true
  names : (circuitNames vplan.base).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips vplan.base, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  fnLanes : ∀ (i : ℕ)
    (hi : i < (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length),
    vplan.lanesOf
      ((Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan)[i]'hi).name ≤
      keyCircuitRowWeight (key.circuits.getD i default)
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length +
          (lowerFixedTables (F := Fp) fixedMaps 2).length + j) default)
  refines : KeyGraphRefinesLowering key
    (Optimized.Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths 2 true 3
      .vectorized)

theorem vectorizedPlanKeyCheck_sound {key : Key}
    {vplan : Optimized.Vectorize.VectorizedPlan source id}
    {callableId : String → Nat} {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    (h : vectorizedPlanKeyCheck key callableId vplan romWidths
      ((Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length +
        (lowerFixedTables (F := Fp) fixedMaps 2).length) = true)
    (href : KeyGraphRefinesLowering key
      (Optimized.Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths 2 true 3
        .vectorized)) :
    VectorizedPlanKeyFacts key vplan callableId fixedMaps romWidths := by
  simp only [vectorizedPlanKeyCheck, planKeyCheck, fnCircuitLanesOf, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hvcap, ⟨⟨⟨⟨⟨⟨hn, hr⟩, hlt⟩, hmem⟩, hen⟩, hkr⟩, hrl⟩⟩, hfl⟩ := h
  refine ⟨hvcap, hn, hr, hlt, hmem, hen, hkr, ?_, ?_, href⟩
  · intro i hi
    have hfl' := hfl i (List.mem_range.mpr (by simpa using hi))
    simpa [List.getElem?_eq_getElem hi] using hfl'
  · intro j hj
    have hrl' := hrl j (List.mem_range.mpr hj)
    simpa [List.getElem?_eq_getElem hj] using hrl'

/-- **The facts of a key computed by `keyOfVectorizedPlan`**: the fixed-map metadata of the
bytecode is well formed, and the key, vectorized plan, callable numbering, fixed maps, and ROM
widths satisfy `VectorizedPlanKeyFacts`. -/
theorem keyOfVectorizedPlan_spec {bc : Bytecode Fp} {callableId : String → Nat}
    {vplan : Optimized.Vectorize.VectorizedPlan source id} {key : Key}
    (h : keyOfVectorizedPlan bc callableId vplan = .ok key) :
    ∃ fixedMaps, fixedMapsOf bc = .ok fixedMaps ∧
      VectorizedPlanKeyFacts key vplan callableId fixedMaps (romWidthsOfPlan bc vplan.base) := by
  unfold keyOfVectorizedPlan at h
  cases hfm : fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    refine ⟨fixedMaps, rfl, ?_⟩
    cases hk : formalKeyOf batchKeyParams
        (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan ++
            lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (romWidthsOfPlan bc vplan.base) true .vectorized)
        (fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · rename_i hc
        cases h
        exact vectorizedPlanKeyCheck_sound ((Bool.and_eq_true _ _).mp hc).1
          (formalKeyOf_refines_lowerVectorizedFullSystem
            (params := batchKeyParams) (segmented := true) (romLayout := .vectorized) hk)
      · cases h

/-- **The fixed traces of a key computed by `keyOfVectorizedPlan`.** -/
theorem keyOfVectorizedPlan_fixedTableSem {bc : Bytecode Fp} {callableId : String → Nat}
    {vplan : Optimized.Vectorize.VectorizedPlan source id} {key : Key}
    {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
    (h : keyOfVectorizedPlan bc callableId vplan = .ok key)
    (hsys : key.toPinnedSystem = some sys) :
    ∃ fixedMaps, fixedMapsOf bc = .ok fixedMaps ∧
      (key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables)] ∨
        (key.preprocessedCommit = none ∧
          ∀ (i : Nat) (hi : i < (lowerFixedTables (F := Fp) fixedMaps 2).length),
            ((lowerFixedTables (F := Fp) fixedMaps 2)[i]'hi).preprocessed.height = 0)) ∧
      FixedTableSem sys (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables)
        source callableId
        (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  unfold keyOfVectorizedPlan at h
  cases hfm : fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    refine ⟨fixedMaps, rfl, ?_⟩
    have hfmEq := fixedMapsOf_ok hfm
    cases hk : formalKeyOf batchKeyParams
        (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan ++
            lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (romWidthsOfPlan bc vplan.base) true .vectorized)
        (fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · rename_i hc
        cases h
        have hft := ((Bool.and_eq_true _ _).mp hc).2
        simp only [fixedTablesCheck, Bool.and_eq_true] at hft
        have hcom := formalKeyOf_commit hk hsys
        subst hfmEq
        rw [fixedSourceOf_eq_natView] at hk hft hcom ⊢
        have hsem := fixedTableSem_of_vectorizedFormalKey_natView
          (romWidths := romWidthsOfPlan bc vplan.base)
          (lb := 2) (segmented := true) (romLayout := .vectorized) ZMod.val bc source hk hsys
          hft.1 hft.2
        exact ⟨commit_of_fixedTableSem hcom hsys hsem, hsem⟩
      · cases h

end Ix.Cert.MultiStark.FormalKey

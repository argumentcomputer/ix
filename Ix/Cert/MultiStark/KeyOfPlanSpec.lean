import Ix.Cert.MultiStark.KeyOfPlan
import Ix.Cert.MultiStark.FormalKeySem

/-! # The facts of a key computed by `keyOfPlan`

`PlanKeyFacts key plan callableId fixedMaps romWidths` collects what a consumer of a verifying
key needs about the grouping plan it was computed from, at the batch backend's lowering
parameters: the facts `planKeyCheck` decides (`planKeyCheck_sound`) and the refinement of the
lowered system by the key graph (`formalKeyOf_refines_lowerFullSystem`). `keyOfPlan_spec`: a key
computed by `keyOfPlan` has them, with the fixed-map metadata and the ROM widths of the bytecode.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open CertiFri.P3.Wire (Key)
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
        exact planKeyCheck_sound hc (formalKeyOf_refines_lowerFullSystem
          (params := batchKeyParams) (segmented := true) (romLayout := .vectorized) hk)
      · cases h

end Ix.Cert.MultiStark.FormalKey

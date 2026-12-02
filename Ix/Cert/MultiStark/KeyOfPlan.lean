import Ix.Cert.MultiStark.KeyInputs
import Ix.Cert.MultiStark.FormalKeySem
import Ix.Cert.MultiStark.PinnedVerifier
import Aiur.MultiStarkBridge

/-! # The verifying key of a grouping plan, with the static facts of the plan

`keyOfPlan bc callableId plan` is the verifying key of the batch backend (`batchKeyParams`,
segmented vectorized ROM) for the grouping plan `plan` of a program with execution bytecode `bc`:
`formalKeyOf` of `lowerFullInputs callableId plan (fixedMapsOf bc) (romWidthsOfPlan bc plan)`,
with the fixed tables of `bc`. It fails closed unless the key and the plan pass `planKeyCheck`,
a decision procedure for the static facts a consumer of the key needs about the plan: distinct
circuit names, booleanity of the enables, distinct ROM widths and memory widths below `2 ^ 63`,
every `MEMSEG` width of the key among the ROM widths, and the ROM circuits of the key carrying
at least the vectorized lane count of their width.

`keyOfPlan_spec` collects these facts, with the refinement of the lowered system by the key
graph (`formalKeyOf_refines_lowerFullSystem`), as `PlanKeyFacts`.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open CertiFri.P3.Wire (Key)
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)

variable {source : Circuit.System Fp} {id : String → Except String Nat}

/-- The ROM widths of a plan's program: those of its bytecode if some chip of the plan's system
reads memory. -/
def romWidthsOfPlan (bc : Bytecode Fp) (_plan : Grouping.Plan source id) : List Nat :=
  romWidthsOf bc (source.chips.any fun c => !c.memory.isEmpty)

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

/-- The decision procedure for the facts of `PlanKeyFacts` other than the refinement, with the
ROM circuits of the key starting at circuit `romBase`. -/
def planKeyCheck (key : Key) (plan : Grouping.Plan source id) (romWidths : List Nat)
    (romBase : Nat) : Bool :=
  decide (circuitNames plan).Nodup && decide romWidths.Nodup &&
    romWidths.all (fun w => decide (w < 2 ^ 63)) &&
    (allChips plan).all (fun c => c.memory.all fun m => decide (m.value.words.length < 2 ^ 63)) &&
    (allChips plan).all checkChipEnables &&
    (keyRomWidths key).toList.all (fun w => decide (w ∈ romWidths)) &&
    (List.range romWidths.length).all fun j =>
      decide (romLayoutLanes .vectorized (romWidths.getD j 0) ≤
        keyCircuitRowWeight (key.circuits.getD (romBase + j) default))

/-- **The verifying key of a plan** at the batch backend's parameters, failing closed unless
`planKeyCheck` passes. -/
def keyOfPlan (bc : Bytecode Fp) (callableId : String → Nat) (plan : Grouping.Plan source id) :
    Except String Key := do
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOfPlan bc plan
  let functions := lowerPlanFunctionsOrdered callableId plan
  let fixed := lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup
  let key ← formalKeyOf batchKeyParams
    (functions ++ fixed ++ lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized)
    (fixedSourceOf ZMod.val bc).fixedTables
  if planKeyCheck key plan romWidths (functions.length + fixed.length) then pure key
  else throw "the key and the plan fail planKeyCheck"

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

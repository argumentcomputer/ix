import Aiur.MultiStarkBridgeExt.FixedTables
import Aiur.Optimized.Vectorize.Plan
import Aiur.Optimized.Vectorize.DepthSound

set_option autoImplicit false

namespace Aiur.MultiStarkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping Aiur.Optimized.Vectorize
open Aiur.MultiStarkSpec
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff static_of_checkDepthPlan)

/-! ## Section 4 (`S7-06` Part 2): Vectorized `MultiStarkBridge` Over `lowerVectorizedFullSystem` -/

section S706

variable {F : Type} [Field F] [DecidableEq F]

/-- Trace slice corresponding to `lowerVectorizedPlanFunctionsOrdered callableId vplan`. -/
def vecFnTracesOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (traces : List (CircuitTrace F)) : List (CircuitTrace F) :=
  traces.take (lowerVectorizedPlanFunctionsOrdered callableId vplan).length

/-- Trace slice corresponding to `lowerFixedTables` in `lowerVectorizedFullSystem`. -/
def vecTblTracesOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (traces : List (CircuitTrace F)) : List (CircuitTrace F) :=
  (traces.drop (lowerVectorizedPlanFunctionsOrdered callableId vplan).length).take
    (lowerFixedTables (F := F) fixedMaps logBlowup).length

/-- Trace slice corresponding to `lowerRomCircuitsWithLayout` in `lowerVectorizedFullSystem`. -/
def vecRomTracesOf {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (traces : List (CircuitTrace F)) : List (CircuitTrace F) :=
  traces.drop ((lowerVectorizedPlanFunctionsOrdered callableId vplan).length +
    (lowerFixedTables (F := F) fixedMaps logBlowup).length)

/-- K-lane weighted logical row sum across all function traces of a vectorized system
(`∑_i H_i * K_i`, matching `S7-01`/`S7-02` `MAX_BATCH_ROWS` accounting). -/
def totalWeightedRows {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (traces : List (CircuitTrace F)) : Nat :=
  (List.zipWith (fun inp tr => tr.height * vplan.lanesOf inp.name)
    (lowerVectorizedPlanFunctionsOrdered callableId vplan)
    (vecFnTracesOf callableId vplan traces)).sum

/-- **AIR + LogUp Trace Satisfaction Predicate (`LoweredVectorizedSystemSatisfied`)**
for a complete horizontally vectorized Multi-STARK system emitted by
`Aiur.Optimized.Vectorize.lowerVectorizedFullSystem`. -/
structure LoweredVectorizedSystemSatisfied {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F)) : Prop where
  airOk : List.Forall₂ CircuitAirSatisfied
    (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
      extDegree romLayout)
    traces
  fixedValid : FixedTablesValid source callableId
    (lowerFixedTables (F := F) fixedMaps logBlowup)
    (vecTblTracesOf callableId vplan fixedMaps logBlowup traces)
  enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true
  boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F)
  logupBalanced :
    Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
            extDegree romLayout)
          traces).sum +
        Finsupp.single (encode callableId root) 1 +
        boundaryLedger) = 0

/-- Split `LoweredVectorizedSystemSatisfied` into function, fixed-table, and ROM slices. -/
theorem LoweredVectorizedSystemSatisfied.split {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {vplan : VectorizedPlan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (CircuitTrace F)}
    (hsat : LoweredVectorizedSystemSatisfied callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces) :
    let fnCs := (lowerVectorizedPlanFunctionsOrdered callableId vplan).map (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := vecFnTracesOf callableId vplan traces
    let tblTrs := vecTblTracesOf callableId vplan fixedMaps logBlowup traces
    let romTrs := vecRomTracesOf callableId vplan fixedMaps logBlowup traces
    List.Forall₂ CircuitAirSatisfied fnCs fnTrs ∧
    List.Forall₂ CircuitAirSatisfied tblCs tblTrs ∧
    List.Forall₂ CircuitAirSatisfied romCs romTrs ∧
    (List.zipWith circuitLedger
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces).sum =
      (List.zipWith circuitLedger fnCs fnTrs).sum +
      (List.zipWith circuitLedger tblCs tblTrs).sum +
      (List.zipWith circuitLedger romCs romTrs).sum ∧
    systemLookupBudget fnCs fnTrs ≤
      systemLookupBudget
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  dsimp only
  set fnIn := lowerVectorizedPlanFunctionsOrdered callableId vplan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set romIn := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  set cr := compileRetune (F := F) logBlowup extDegree
  have hfull :
      lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
        extDegree romLayout =
      (fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr := by
    unfold lowerVectorizedFullSystem
    dsimp only
    rw [List.map_append, List.map_append]
    rfl
  have hair := hsat.airOk
  rw [hfull] at hair
  obtain ⟨hFT, hRom⟩ := forall₂_append_left_split hair
  obtain ⟨hFn, hTbl⟩ := forall₂_append_left_split hFT
  have hlenFn : (fnIn.map cr).length = fnIn.length := List.length_map _
  have hlenTbl : (tblIn.map cr).length = tblIn.length := List.length_map _
  have hlenFT : (fnIn.map cr ++ tblIn.map cr).length = fnIn.length + tblIn.length := by
    simp [hlenFn, hlenTbl]
  have hfnEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).take (fnIn.map cr).length =
      vecFnTracesOf callableId vplan traces := by
    unfold vecFnTracesOf
    rw [List.take_take, hlenFT, hlenFn, Nat.min_eq_left (Nat.le_add_right _ _)]
  have htblEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).drop (fnIn.map cr).length =
      vecTblTracesOf callableId vplan fixedMaps logBlowup traces := by
    unfold vecTblTracesOf
    rw [List.drop_take, hlenFT, hlenFn, Nat.add_sub_cancel_left]
  have hromEq : traces.drop (fnIn.map cr ++ tblIn.map cr).length =
      vecRomTracesOf callableId vplan fixedMaps logBlowup traces := by
    unfold vecRomTracesOf
    rw [hlenFT]
  rw [hfnEq] at hFn
  rw [htblEq] at hTbl
  rw [hromEq] at hRom
  have hlenAll : traces.length = ((fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr).length :=
    hair.length_eq.symm
  have hlenFT' : (traces.take (fnIn.map cr ++ tblIn.map cr).length).length =
      (fnIn.map cr ++ tblIn.map cr).length := by
    rw [List.length_take]
    rw [List.length_append] at hlenAll
    omega
  refine ⟨hFn, hTbl, hRom, ?_, ?_⟩
  · rw [hfull, zipWith_append_left_split circuitLedger hlenAll,
      zipWith_append_left_split circuitLedger hlenFT', hfnEq, htblEq, hromEq,
      List.sum_append, List.sum_append]
  · unfold systemLookupBudget
    rw [hfull, zipWith_append_left_split _ hlenAll, zipWith_append_left_split _ hlenFT',
      hfnEq, htblEq, hromEq, List.sum_append, List.sum_append]
    omega

/-- Lane-`j` single-chip assignment extracted from a `K`-lane vectorized physical row `w`,
placing lane `j`'s receive multiplicity `w (K * (c.numVars + 1) + j)` at column `c.numVars + 1`. -/
def vecLaneAssign (c : Chip F) (K : Nat) (w : Nat → F) (j col : Nat) : F :=
  if col = c.numVars + 1 then w (K * (c.numVars + 1) + j)
  else w (j * (c.numVars + 1) + col)

omit [DecidableEq F] in
private theorem denote_vecLaneAssign_inBounds (c : Chip F) (K : Nat) (w : Nat → F) (j : Nat) :
    ∀ (p : Circuit.ArithExpr F), p.inBounds (c.numVars + 1) = true →
      p.denote (vecLaneAssign c K w j) = (shiftExpr (j * (c.numVars + 1)) p).denote w
  | .const _, _ => rfl
  | .var v, hv => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hv
      have hne : v ≠ c.numVars + 1 := Nat.ne_of_lt hv
      simp [Scalar.Circuit.ArithExpr.denote, shiftExpr, vecLaneAssign, hne]
  | .add a b, hab => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab
      simp only [Scalar.Circuit.ArithExpr.denote, shiftExpr,
        denote_vecLaneAssign_inBounds c K w j a hab.1,
        denote_vecLaneAssign_inBounds c K w j b hab.2]
  | .sub a b, hab => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab
      simp only [Scalar.Circuit.ArithExpr.denote, shiftExpr,
        denote_vecLaneAssign_inBounds c K w j a hab.1,
        denote_vecLaneAssign_inBounds c K w j b hab.2]
  | .mul a b, hab => by
      simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab
      simp only [Scalar.Circuit.ArithExpr.denote, shiftExpr,
        denote_vecLaneAssign_inBounds c K w j a hab.1,
        denote_vecLaneAssign_inBounds c K w j b hab.2]

/-- Every lane `j < K` of a row satisfying `lowerVectorizedChip` satisfies
`Aiur.Tiling.Bridge.lower callableId c` at `vecLaneAssign c K (tr.mainRow r) j`. -/
theorem lowerVectorizedChip_rowSatisfied_lanes (callableId : String → Nat)
    (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat) (tr : CircuitTrace F) (r : Nat)
    (hsat : CircuitRowSatisfied
      (compileRetune logBlowup extDegree
        (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)) tr r) :
    ∀ j < K, (Aiur.Tiling.Bridge.lower callableId c).Holds (vecLaneAssign c K (tr.mainRow r) j) := by
  have hcons := (circuitRowSatisfied_retune_compile_iff _ logBlowup extDegree tr r).mp hsat
  have hnot1 : ¬(K ≤ 1) := by omega
  have hnumVars : (Activation.compile c).numVars = c.numVars + 1 := rfl
  have hwfC : ∀ p ∈ (Activation.compile c).constraints, p.inBounds (c.numVars + 1) = true := by
    simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hformed
    exact fun p hp => hformed.1.1.2 p hp
  intro j hj p hp
  unfold Aiur.Tiling.Bridge.lower at hp
  rcases List.mem_append.mp hp with hp | hp
  · have hmem : lowerPoly (shiftExpr (j * (c.numVars + 1)) p) ∈
        (lowerVectorizedChip callableId (Activation.compile c) c.numVars K).constraints := by
      unfold lowerVectorizedChip
      simp only [hnot1, ↓reduceIte, hnumVars, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl ⟨j, List.mem_range.mpr hj, p, hp, rfl⟩
    have h0 := hcons _ hmem
    rw [evalExpr_lowerPoly] at h0
    exact (denote_vecLaneAssign_inBounds c K (tr.mainRow r) j p (hwfC p hp)).trans h0
  · simp only [List.mem_singleton] at hp
    subst hp
    have hmem : AirExpr.mul (.sub (.const (1 : F)) (.main (j * (c.numVars + 1) + c.numVars)))
        (.main (K * (c.numVars + 1) + j)) ∈
        (lowerVectorizedChip callableId (Activation.compile c) c.numVars K).constraints := by
      unfold lowerVectorizedChip
      simp only [hnot1, ↓reduceIte, hnumVars, List.mem_append, List.mem_map]
      exact Or.inr ⟨j, List.mem_range.mpr hj, rfl⟩
    have h0 := hcons _ hmem
    have hne : c.numVars ≠ c.numVars + 1 := by omega
    simpa [CircuitTrace.evalExpr, AirExpr.eval, Scalar.Circuit.ArithExpr.denote,
      vecLaneAssign, hne] using h0

/-- The row LogUp ledger of `lowerVectorizedChip` decomposes as the exact sum over all
`K` lanes `j < K` of `(Aiur.Tiling.Bridge.lower callableId c).rowLedger (vecLaneAssign c K w j)`. -/
theorem lowerVectorizedChip_rowLedger_eq_sum (callableId : String → Nat)
    (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat) (tr : CircuitTrace F) (r : Nat) :
    circuitRowLedger
        (compileRetune logBlowup extDegree
          (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)) tr r =
      ((List.range K).map fun j =>
        (Aiur.Tiling.Bridge.lower callableId c).rowLedger (vecLaneAssign c K (tr.mainRow r) j)).sum := by
  have hnot1 : ¬(K ≤ 1) := by omega
  have hnumVars : (Activation.compile c).numVars = c.numVars + 1 := rfl
  simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hformed
  obtain ⟨⟨⟨⟨hIn, hOut⟩, _⟩, hSends⟩, hMem⟩ := hformed
  rw [circuitRowLedger_retune_compile_eq]
  unfold lowerVectorizedChip
  simp only [hnot1, ↓reduceIte, hnumVars, List.map_append, List.sum_append]
  have hsumFlat : ∀ {α : Type} (xs : List Nat) (g : Nat → List α) (f : α → Ledger F),
      ((xs.flatMap g).map f).sum = (xs.map fun j => ((g j).map f).sum).sum := by
    intro α xs g f
    induction xs with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hsumAdd : ∀ (xs : List Nat) (f g : Nat → Ledger F),
      (xs.map fun j => f j + g j).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  rw [List.map_map, hsumFlat, hsumFlat, ← hsumAdd, ← hsumAdd]
  congr 1
  apply List.map_congr_left
  intro j _
  unfold Aiur.Tiling.Bridge.lower Tiling.Circuit.rowLedger
  simp only [Function.comp_apply, List.cons_append, List.map_cons, List.sum_cons,
    List.map_append, List.sum_append, add_assoc]
  congr 1
  · -- Receive lookup
    simp only [airLookupLedger, AirLookup.pull, Tiling.Lookup.entry, Tiling.Lookup.tuple,
      Aiur.Tiling.Bridge.receiveLookup, CircuitTrace.evalExpr, AirExpr.eval,
      Scalar.Circuit.ArithExpr.denote, vecLaneAssign, ↓reduceIte, zero_sub]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_map, List.nil_append,
      callTag, Aiur.Tiling.Bridge.CALL]
    refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) ?_ ?_))
    · apply List.map_congr_left
      intro v hv
      have hvLt : v < c.numVars + 1 := hIn v hv
      have hne : v ≠ c.numVars + 1 := Nat.ne_of_lt hvLt
      simp [CircuitTrace.evalExpr, AirExpr.eval, Scalar.Circuit.ArithExpr.denote,
        vecLaneAssign, hne]
    · apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply, evalExpr_lowerPoly]
      exact (denote_vecLaneAssign_inBounds c K (tr.mainRow r) j p (hOut p hp)).symm
  · congr 1
    · -- Send lookups
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      have hsIn := hSends s hs
      simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsIn
      simp only [Function.comp_apply, airLookupLedger, AirLookup.push, Tiling.Lookup.entry,
        Tiling.Lookup.tuple, Aiur.Tiling.Bridge.sendLookup, evalExpr_lowerPoly]
      rw [← denote_vecLaneAssign_inBounds c K (tr.mainRow r) j s.enable hsIn.1.2]
      congr 1
      simp only [List.map_append, List.map_cons, List.map_map, List.nil_append,
        CircuitTrace.evalExpr, AirExpr.eval, Scalar.Circuit.ArithExpr.denote,
        callTag, Aiur.Tiling.Bridge.CALL]
      refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) ?_ ?_))
      · apply List.map_congr_left
        intro p hp
        simp only [Function.comp_apply, evalExpr_lowerPoly]
        exact (denote_vecLaneAssign_inBounds c K (tr.mainRow r) j p (hsIn.2 p hp)).symm
      · apply List.map_congr_left
        intro v hv
        have hne : v ≠ c.numVars + 1 := Nat.ne_of_lt (hsIn.1.1 v hv)
        simp [CircuitTrace.evalExpr, AirExpr.eval, Scalar.Circuit.ArithExpr.denote, vecLaneAssign, hne]
    · -- Memory lookups
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro m hm
      have hmIn := hMem m hm
      simp only [MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hmIn
      simp only [Function.comp_apply, lowerRomAccess, shiftMemory, airLookupLedger, AirLookup.push,
        Tiling.Lookup.entry, Tiling.Lookup.tuple, Aiur.Tiling.Bridge.memoryLookup,
        evalExpr_lowerPoly]
      rw [← denote_vecLaneAssign_inBounds c K (tr.mainRow r) j m.enable hmIn.1.2]
      congr 1
      simp only [List.map_cons, List.map_map, List.cons_append, List.nil_append,
        CircuitTrace.evalExpr, AirExpr.eval, Scalar.Circuit.ArithExpr.denote,
        romTag, Aiur.Tiling.Bridge.ROM, eval_lowerPoly, WireValue.map]
      refine congrArg₂ List.cons rfl (congrArg₂ List.cons (by simp) (congrArg₂ List.cons ?_ ?_))
      · exact (denote_vecLaneAssign_inBounds c K (tr.mainRow r) j m.address hmIn.1.1).symm
      · apply List.map_congr_left
        intro p hp
        simp only [Function.comp_apply, evalExpr_lowerPoly]
        exact (denote_vecLaneAssign_inBounds c K (tr.mainRow r) j p (hmIn.2 p hp)).symm

/-- Every circuit in `lowerVectorizedPlanFunctionsOrdered callableId vplan` is a group,
an unvectorized single chip (`lanesOf = 1`), or a certified `K`-lane vectorized single chip
(`e ∈ vplan.entries`, `2 ≤ e.lanes`, `lanesOf = e.lanes`). -/
theorem mem_lowerVectorizedPlanFunctionsOrdered {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (names : (circuitNames vplan.base).Nodup)
    {inp : CircuitInput F} (hmem : inp ∈ lowerVectorizedPlanFunctionsOrdered callableId vplan) :
    (∃ c ∈ vplan.base.singles, vplan.lanesOf c.name = 1 ∧
      inp = lowerSingleChip callableId (Activation.compile c) c.numVars) ∨
    (∃ p ∈ vplan.base.groups, vplan.lanesOf p.checked.layout.name = 1 ∧
      inp = lowerGroupLayout p.checked.layout) ∨
    (∃ e ∈ vplan.entries, e.orig ∈ vplan.base.singles ∧ 2 ≤ e.lanes ∧
      vplan.lanesOf e.orig.name = e.lanes ∧
      inp = lowerVectorizedChip callableId (Activation.compile e.orig) e.orig.numVars e.lanes) := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  have hndSing : (vplan.base.singles.map Chip.name).Nodup := (List.nodup_append.mp names).1
  unfold lowerVectorizedPlanFunctionsOrdered at hmem
  let P : CircuitInput F → Prop := fun x =>
    (∃ c ∈ vplan.base.singles, vplan.lanesOf c.name = 1 ∧
      x = lowerSingleChip callableId (Activation.compile c) c.numVars) ∨
    (∃ p ∈ vplan.base.groups, vplan.lanesOf p.checked.layout.name = 1 ∧
      x = lowerGroupLayout p.checked.layout) ∨
    (∃ e ∈ vplan.entries, e.orig ∈ vplan.base.singles ∧ 2 ≤ e.lanes ∧
      vplan.lanesOf e.orig.name = e.lanes ∧
      x = lowerVectorizedChip callableId (Activation.compile e.orig) e.orig.numVars e.lanes)
  suffices ∀ (chips : List (Chip F)) (acc : List String × List (CircuitInput F)),
      (∀ c ∈ chips, c ∈ source.chips) →
      (∀ x ∈ acc.2, P x) →
      ∀ x ∈ (chips.foldl (fun (acc : List String × List (CircuitInput F)) (chip : Chip F) =>
        let (emittedGroups, out) := acc
        match vplan.base.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
        | some p =>
            let gname := p.checked.layout.name
            if emittedGroups.contains gname then (emittedGroups, out)
            else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
        | none =>
            let k := vplan.lanesOf chip.name
            (emittedGroups, out ++ [lowerVectorizedChip callableId (Activation.compile chip) chip.numVars k]))
        acc).2, P x from
    this source.chips ([], []) (fun _ h => h) (fun _ h => by cases h) inp hmem
  intro chips
  induction chips with
  | nil => intro acc _ hacc; exact hacc
  | cons chip rest ih =>
      intro acc hchips hacc
      simp only [List.foldl_cons]
      apply ih _ (fun c hc => hchips c (List.mem_cons_of_mem _ hc))
      intro x hx
      cases hfind : vplan.base.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
      | some p =>
          simp only [hfind] at hx
          have hp : p ∈ vplan.base.groups := List.mem_of_find?_eq_some hfind
          split_ifs at hx
          · exact hacc x hx
          · rcases List.mem_append.mp hx with hx' | hx'
            · exact hacc x hx'
            · simp only [List.mem_singleton] at hx'
              have hlanes1 : vplan.lanesOf p.checked.layout.name = 1 := by
                unfold VectorizedPlan.lanesOf
                cases hf : vplan.entries.find? (·.orig.name == p.checked.layout.name) with
                | none => rfl
                | some e =>
                    exfalso
                    have heMem := List.mem_of_find?_eq_some hf
                    have heName : e.orig.name = p.checked.layout.name := by simpa using List.find?_some hf
                    have hnotGrp := (hv.2 e heMem).2
                    simp only [Bool.not_eq_true', List.any_eq_false] at hnotGrp
                    have hbad := hnotGrp p hp
                    simp [heName] at hbad
              exact Or.inr (Or.inl ⟨p, hp, hlanes1, hx'⟩)
      | none =>
          simp only [hfind] at hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hacc x hx'
          · simp only [List.mem_singleton] at hx'
            have hchipSrc : chip ∈ source.chips := hchips chip List.mem_cons_self
            have hnotGrp : ¬∃ p ∈ vplan.base.groups, chip ∈ p.sources := by
              rintro ⟨p, hp, hmemP⟩
              rw [← p.checked.certificate.sources_eq] at hmemP
              obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmemP
              have hname : m.name = chip.name := by rw [p.checked.certificate.names m hm, hmEq]
              have hany : p.checked.layout.members.any (·.name == chip.name) = true :=
                List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hname⟩
              exact List.find?_eq_none.mp hfind p hp hany
            have hsingle : chip ∈ vplan.base.singles :=
              (vplan.base.certificate.2.2 chip hchipSrc).resolve_right hnotGrp
            cases hve : vplan.entries.find? (·.orig.name == chip.name) with
            | none =>
                have hlanes1 : vplan.lanesOf chip.name = 1 := by simp [VectorizedPlan.lanesOf, hve]
                rw [hlanes1, lowerVectorizedChip_one] at hx'
                exact Or.inl ⟨chip, hsingle, hlanes1, hx'⟩
            | some e =>
                have heMem := List.mem_of_find?_eq_some hve
                have heName : e.orig.name = chip.name := by simpa using List.find?_some hve
                have heSpec := hv.2 e heMem
                have heSing : e.orig ∈ vplan.base.singles := List.mem_of_find?_eq_some heSpec.1.1.1.1.2
                have hchipEq : chip = e.orig :=
                  List.inj_on_of_nodup_map hndSing hsingle heSing heName.symm
                subst hchipEq
                have hlanesE : vplan.lanesOf e.orig.name = e.lanes := by
                  simp [VectorizedPlan.lanesOf, hve]
                rw [hlanesE] at hx'
                exact Or.inr (Or.inr ⟨e, heMem, hsingle, heSpec.1.1.1.1.1.1, hlanesE, hx'⟩)

/-- A physical function row extracted from `lowerVectorizedPlanFunctionsOrdered`:
either a scalar/grouped `FnRow` (logical weight `1`) or a `K`-lane vectorized physical row
(logical weight `e.lanes`). -/
inductive VecPhysRow (F : Type) [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (vplan : VectorizedPlan source id) where
  | scalar (row : FnRow F vplan.base)
  | vec (e : VectorizedSingle F) (he : e ∈ vplan.entries)
      (hc : e.orig ∈ vplan.base.singles) (w : Nat → F)

/-- Unpack a `VecPhysRow` into its underlying `1` (scalar/group) or `e.lanes` (vectorized)
`FnRow`s over `vplan.base`. -/
def VecPhysRow.unpack {source : Circuit.System F} {id : String → Except String Nat}
    {vplan : VectorizedPlan source id} : VecPhysRow F vplan → List (FnRow F vplan.base)
  | .scalar row => [row]
  | .vec e _ hc w => (List.range e.lanes).map fun j =>
      FnRow.single e.orig hc (vecLaneAssign e.orig e.lanes w j)

/-- Extract physical `VecPhysRow`s from `lowerVectorizedPlanFunctionsOrdered` traces,
tracking exact weighted logical row count, unpacked `FnRow` ledgers, and push-count budget. -/
private theorem extract_vecPhysRows {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (activated : vplan.base.WellFormedActivation)
    (names : (circuitNames vplan.base).Nodup) (logBlowup extDegree : Nat) :
    ∀ (inps : List (CircuitInput F)) (trs : List (CircuitTrace F)),
      (∀ inp ∈ inps, inp ∈ lowerVectorizedPlanFunctionsOrdered callableId vplan) →
      List.Forall₂ CircuitAirSatisfied (inps.map (compileRetune logBlowup extDegree)) trs →
      ∃ physRows : List (VecPhysRow F vplan),
        let fnRows := physRows.flatMap VecPhysRow.unpack
        fnRows.length = (List.zipWith (fun inp tr => tr.height * vplan.lanesOf inp.name) inps trs).sum ∧
        (∀ r ∈ fnRows, r.Holds callableId) ∧
        (fnRows.map (FnRow.ledger callableId)).sum =
          (List.zipWith circuitLedger (inps.map (compileRetune logBlowup extDegree)) trs).sum ∧
        (fnRows.map FnRow.pushCount).sum ≤
          (List.zipWith (fun c tr => tr.height * c.lookups.length)
            (inps.map (compileRetune logBlowup extDegree)) trs).sum
  | [], [], _, _ => ⟨[], rfl, (fun _ h => by cases h), rfl, Nat.zero_le _⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | inp :: inps, tr :: trs, hinps, hsat => by
      obtain ⟨hsatH, hsatT⟩ := List.forall₂_cons.mp hsat
      obtain ⟨rest, hlenR, hholdsR, hledR, hpushR⟩ :=
        extract_vecPhysRows callableId vplan hvalid activated names logBlowup extDegree inps trs
          (fun x hx => hinps x (List.mem_cons_of_mem _ hx)) hsatT
      have hlookLen : (compileRetune logBlowup extDegree inp).lookups.length = inp.lookups.length := by
        unfold compileRetune
        exact ((retune_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree).1).length_eq
      have hflatSingleton : ∀ {α β : Type} (xs : List α) (f : α → β),
          xs.flatMap (fun a => [f a]) = xs.map f := by
        intro α β xs f
        induction xs with
        | nil => rfl
        | cons a as ih => simp [List.flatMap_cons, ih]
      have hsumConst : ∀ {α : Type} (xs : List α) (k : Nat),
          (xs.map fun _ => k).sum = xs.length * k := by
        intro α xs k
        induction xs with
        | nil => simp
        | cons _ as _ => simp [Nat.succ_mul, Nat.add_comm]
      rcases mem_lowerVectorizedPlanFunctionsOrdered callableId vplan hvalid names
          (hinps inp List.mem_cons_self) with
        ⟨c, hc, hlanes1, rfl⟩ | ⟨p, hp, hlanes1, rfl⟩ | ⟨e, he, hc, hge2, hlanesE, rfl⟩
      · let here : List (VecPhysRow F vplan) :=
          (List.range tr.height).map fun r => VecPhysRow.scalar (FnRow.single c hc (tr.mainRow r))
        have hflat : here.flatMap VecPhysRow.unpack =
            (List.range tr.height).map fun r => FnRow.single c hc (tr.mainRow r) := by
          simp only [here, List.flatMap_map, VecPhysRow.unpack]
          exact hflatSingleton _ _
        refine ⟨here ++ rest, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatMap_append, List.length_append, hflat, List.length_map,
            List.length_range, hlenR, List.zipWith_cons_cons, List.sum_cons]
          have hnm : (lowerSingleChip callableId (Activation.compile c) c.numVars).name = c.name := rfl
          rw [hnm, hlanes1, Nat.mul_one]
        · intro r hr
          rw [List.flatMap_append, hflat] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
            exact (lowerSingleChip_rowSatisfied_iff callableId c logBlowup extDegree tr idx).mp
              (hsatH idx (List.mem_range.mp hidx))
          · exact hholdsR r h2
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          exact (lowerSingleChip_rowLedger_eq callableId c logBlowup extDegree tr idx).symm
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hlookLen]
          have hherePush : ((List.range tr.height).map
              (FnRow.pushCount ∘ fun idx => FnRow.single (plan := vplan.base) c hc (tr.mainRow idx))).sum =
              tr.height * (c.sends.length + c.memory.length) := by
            simpa only [Function.comp_def, FnRow.pushCount, List.length_range] using
              hsumConst (List.range tr.height) (c.sends.length + c.memory.length)
          have hle1 : c.sends.length + c.memory.length ≤
              (lowerSingleChip callableId (Activation.compile c) c.numVars).lookups.length := by
            simp [lowerSingleChip, Activation.compile]
          have hmul := Nat.mul_le_mul_left tr.height hle1
          rw [hherePush]
          omega
      · let here : List (VecPhysRow F vplan) :=
          (List.range tr.height).map fun r => VecPhysRow.scalar (FnRow.group p hp (tr.mainRow r))
        have hflat : here.flatMap VecPhysRow.unpack =
            (List.range tr.height).map fun r => FnRow.group p hp (tr.mainRow r) := by
          simp only [here, List.flatMap_map, VecPhysRow.unpack]
          exact hflatSingleton _ _
        refine ⟨here ++ rest, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatMap_append, List.length_append, hflat, List.length_map,
            List.length_range, hlenR, List.zipWith_cons_cons, List.sum_cons]
          have hnm : (lowerGroupLayout p.checked.layout).name = p.checked.layout.name := rfl
          rw [hnm, hlanes1, Nat.mul_one]
        · intro r hr
          rw [List.flatMap_append, hflat] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
            exact (lowerGroupLayout_rowSatisfied_iff p.checked.layout logBlowup extDegree tr idx).mp
              (hsatH idx (List.mem_range.mp hidx))
          · exact hholdsR r h2
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          exact (lowerGroupLayout_rowLedger_eq p.checked.layout logBlowup extDegree tr idx).symm
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hlookLen]
          have hherePush : ((List.range tr.height).map
              (FnRow.pushCount ∘ fun idx => FnRow.group (plan := vplan.base) p hp (tr.mainRow idx))).sum =
              tr.height * p.checked.layout.sends.length := by
            simpa only [Function.comp_def, FnRow.pushCount, List.length_range] using
              hsumConst (List.range tr.height) p.checked.layout.sends.length
          have hle1 : p.checked.layout.sends.length ≤
              (lowerGroupLayout p.checked.layout).lookups.length := by
            simp [lowerGroupLayout]
          have hmul := Nat.mul_le_mul_left tr.height hle1
          rw [hherePush]
          omega
      · have hformedA : (Activation.compile e.orig).wellFormed = true := (activated e.orig hc).2
        let here : List (VecPhysRow F vplan) :=
          (List.range tr.height).map fun r => VecPhysRow.vec e he hc (tr.mainRow r)
        have hflat : here.flatMap VecPhysRow.unpack =
            (List.range tr.height).flatMap fun r =>
              (List.range e.lanes).map fun j =>
                FnRow.single e.orig hc (vecLaneAssign e.orig e.lanes (tr.mainRow r) j) := by
          simp only [here, List.flatMap_map, VecPhysRow.unpack]
        have hsumFlatLed : ∀ (xs : List Nat) (g : Nat → List (FnRow F vplan.base)),
            ((xs.flatMap g).map (FnRow.ledger callableId)).sum =
              (xs.map fun r => ((g r).map (FnRow.ledger callableId)).sum).sum := by
          intro xs g
          induction xs with
          | nil => simp
          | cons a as ihS => simp [List.flatMap_cons, List.map_append, List.sum_append, ihS]
        have hsumFlatPush : ∀ (xs : List Nat) (g : Nat → List (FnRow F vplan.base)),
            ((xs.flatMap g).map FnRow.pushCount).sum =
              (xs.map fun r => ((g r).map FnRow.pushCount).sum).sum := by
          intro xs g
          induction xs with
          | nil => simp
          | cons a as ihS => simp [List.flatMap_cons, List.map_append, List.sum_append, ihS]
        refine ⟨here ++ rest, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_append, List.length_append, hflat, List.length_flatMap, hlenR,
            List.zipWith_cons_cons, List.sum_cons]
          have hnm : (lowerVectorizedChip callableId (Activation.compile e.orig) e.orig.numVars e.lanes).name =
              e.orig.name := by
            unfold lowerVectorizedChip
            split_ifs <;> rfl
          rw [hnm, hlanesE]
          have hlenMap : ((List.range tr.height).map fun r =>
              ((List.range e.lanes).map fun j =>
                FnRow.single (plan := vplan.base) e.orig hc (vecLaneAssign e.orig e.lanes (tr.mainRow r) j)).length).sum =
              tr.height * e.lanes := by
            simpa only [List.length_map, List.length_range] using hsumConst (List.range tr.height) e.lanes
          rw [hlenMap]
        · intro r hr
          rw [List.flatMap_append, hflat] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, hlane⟩ := List.mem_flatMap.mp h1
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlane
            exact lowerVectorizedChip_rowSatisfied_lanes callableId e.orig hformedA hge2
              logBlowup extDegree tr idx (hsatH idx (List.mem_range.mp hidx)) j (List.mem_range.mp hj)
          · exact hholdsR r h2
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, hsumFlatLed,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          rw [List.map_map]
          exact (lowerVectorizedChip_rowLedger_eq_sum callableId e.orig hformedA hge2
            logBlowup extDegree tr idx).symm
        · rw [List.flatMap_append, List.map_append, List.sum_append, hflat, hsumFlatPush,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hlookLen]
          have hherePush :
              ((List.range tr.height).map fun idx =>
                (((List.range e.lanes).map fun j =>
                  FnRow.single (plan := vplan.base) e.orig hc
                    (vecLaneAssign e.orig e.lanes (tr.mainRow idx) j)).map FnRow.pushCount).sum).sum =
              tr.height * (e.lanes * (e.orig.sends.length + e.orig.memory.length)) := by
            have hinner : ∀ idx : Nat,
                (((List.range e.lanes).map fun j =>
                  FnRow.single (plan := vplan.base) e.orig hc
                    (vecLaneAssign e.orig e.lanes (tr.mainRow idx) j)).map FnRow.pushCount).sum =
                e.lanes * (e.orig.sends.length + e.orig.memory.length) := fun _ => by
              rw [List.map_map]
              simpa only [Function.comp_def, FnRow.pushCount, List.length_range] using
                hsumConst (List.range e.lanes) (e.orig.sends.length + e.orig.memory.length)
            simp_rw [hinner]
            simpa only [List.length_range] using
              hsumConst (List.range tr.height) (e.lanes * (e.orig.sends.length + e.orig.memory.length))
          have hle1 : e.lanes * (e.orig.sends.length + e.orig.memory.length) ≤
              (lowerVectorizedChip callableId (Activation.compile e.orig) e.orig.numVars e.lanes).lookups.length := by
            rw [lowerVectorizedChip_lookups_length callableId (Activation.compile e.orig) e.orig.numVars (by omega)]
            have hs : (Activation.compile e.orig).sends.length = e.orig.sends.length := by
              simp [Activation.compile]
            have hm : (Activation.compile e.orig).memory.length = e.orig.memory.length := by
              simp [Activation.compile]
            rw [hs, hm]
            exact Nat.mul_le_mul_left e.lanes (by omega)
          have hmul := Nat.mul_le_mul_left tr.height hle1
          rw [hherePush]
          omega

/-- Assign integer multiplicities to a list of `FnRow`s (representing the `K` lanes of a
vectorized physical row), emitting `0` on inactive lanes and `Balance.weigh` counts on active lanes. -/
private def assignLaneMults {source : Circuit.System F} {id : String → Except String Nat}
    {plan : Grouping.Plan source id} (claimsOf : FnRow F plan → RuleClaims (Message F)) :
    List (Message F) → List (FnRow F plan) →
      List Int × List (RuleClaims (Message F) × Int) × List (Message F)
  | dem, [] => ([], [], dem)
  | dem, r :: rs =>
      if r.isActive then
        let cl := claimsOf r
        let w : Int := (@List.count _ instBEqOfDecidableEq cl.1 dem : Int)
        let dem' := dem.filter fun claim => decide (claim ≠ cl.1)
        let (ms, rules, demOut) := assignLaneMults claimsOf dem' rs
        (w :: ms, (cl, w) :: rules, demOut)
      else
        let (ms, rules, demOut) := assignLaneMults claimsOf dem rs
        (0 :: ms, rules, demOut)

private theorem assignLaneMults_spec {source : Circuit.System F} {id : String → Except String Nat}
    {plan : Grouping.Plan source id} (claimsOf : FnRow F plan → RuleClaims (Message F)) :
    ∀ (dem : List (Message F)) (rs : List (FnRow F plan)),
      let res := assignLaneMults claimsOf dem rs
      res.1.length = rs.length ∧
      res.2.1 = Balance.weigh dem ((rs.filter FnRow.isActive).map claimsOf) ∧
      (∀ (j : Nat) (hj : j < rs.length), rs[j].isActive = false → res.1.getD j 0 = 0) ∧
      Grouping.activeRules ((List.range rs.length).map fun j =>
        if hj : j < rs.length then
          if rs[j].isActive then some (claimsOf rs[j], res.1.getD j 0) else none
        else none) = res.2.1 ∧
      res.2.2 = ((rs.filter FnRow.isActive).map claimsOf).foldl
        (fun d cl => d.filter fun x => decide (x ≠ cl.1)) dem
  | dem, [] => by simp [assignLaneMults, Balance.weigh, Grouping.activeRules]
  | dem, r :: rs => by
      dsimp only
      by_cases hact : r.isActive = true
      · set dem' := dem.filter fun claim => decide (claim ≠ (claimsOf r).1)
        have ih := assignLaneMults_spec claimsOf dem' rs
        dsimp only at ih
        have hres : assignLaneMults claimsOf dem (r :: rs) =
            let res' := assignLaneMults claimsOf dem' rs
            (((@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int)) :: res'.1,
             (claimsOf r, (@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int)) :: res'.2.1,
             res'.2.2) := by
          simp [assignLaneMults, hact, dem']
        rw [hres]
        set res' := assignLaneMults claimsOf dem' rs
        refine ⟨by simp [ih.1], ?_, ?_, ?_, ?_⟩
        · simp only [List.filter_cons, hact, ↓reduceIte, List.map_cons, Balance.weigh]
          exact congrArg ((claimsOf r, (@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int)) :: ·) ih.2.1
        · intro j hj hfalse
          cases j with
          | zero => simp [hact] at hfalse
          | succ j' =>
              have hj' : j' < rs.length := Nat.lt_of_succ_lt_succ hj
              simpa [List.getElem_cons_succ, List.getD_cons_succ] using ih.2.2.1 j' hj' hfalse
        · have hmap :
              ((List.range (r :: rs).length).map fun j =>
                if hj : j < (r :: rs).length then
                  if (r :: rs)[j].isActive then
                    some (claimsOf (r :: rs)[j],
                      ((@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int) :: res'.1).getD j 0)
                  else none
                else none) =
              some (claimsOf r, (@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int)) ::
                ((List.range rs.length).map fun j =>
                  if hj : j < rs.length then
                    if rs[j].isActive then some (claimsOf rs[j], res'.1.getD j 0) else none
                  else none) := by
            change ((List.range (rs.length + 1)).map fun j =>
                if hj : j < (r :: rs).length then
                  if (r :: rs)[j].isActive then
                    some (claimsOf (r :: rs)[j],
                      ((@List.count _ instBEqOfDecidableEq (claimsOf r).1 dem : Int) :: res'.1).getD j 0)
                  else none
                else none) = _
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [List.getElem_cons_zero, hact, ↓reduceIte, List.getD_cons_zero]
            congr 1
            apply List.map_congr_left
            intro k hk
            have hkLt : k < rs.length := List.mem_range.mp hk
            simp [hkLt]
          rw [hmap, Grouping.activeRules_some, ih.2.2.2.1]
        · simp only [List.filter_cons, hact, ↓reduceIte, List.map_cons, List.foldl_cons,
            ih.2.2.2.2, dem']
      · have hactF : r.isActive = false := Bool.eq_false_iff.mpr hact
        have ih := assignLaneMults_spec claimsOf dem rs
        dsimp only at ih
        have hres : assignLaneMults claimsOf dem (r :: rs) =
            let res' := assignLaneMults claimsOf dem rs
            (0 :: res'.1, res'.2.1, res'.2.2) := by
          simp [assignLaneMults, hactF]
        rw [hres]
        set res' := assignLaneMults claimsOf dem rs
        refine ⟨by simp [ih.1], by simp [hactF, ih.2.1], ?_, ?_, ?_⟩
        · intro j hj hfalse
          cases j with
          | zero => rfl
          | succ j' =>
              have hj' : j' < rs.length := Nat.lt_of_succ_lt_succ hj
              simpa [List.getElem_cons_succ, List.getD_cons_succ] using ih.2.2.1 j' hj' hfalse
        · have hmap :
              ((List.range (r :: rs).length).map fun j =>
                if hj : j < (r :: rs).length then
                  if (r :: rs)[j].isActive then
                    some (claimsOf (r :: rs)[j], ((0 : Int) :: res'.1).getD j 0)
                  else none
                else none) =
              none ::
                ((List.range rs.length).map fun j =>
                  if hj : j < rs.length then
                    if rs[j].isActive then some (claimsOf rs[j], res'.1.getD j 0) else none
                  else none) := by
            change ((List.range (rs.length + 1)).map fun j =>
                if hj : j < (r :: rs).length then
                  if (r :: rs)[j].isActive then
                    some (claimsOf (r :: rs)[j], ((0 : Int) :: res'.1).getD j 0)
                  else none
                else none) = _
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [List.getElem_cons_zero, hactF, Bool.false_eq_true, ↓reduceIte]
            congr 1
            apply List.map_congr_left
            intro k hk
            have hkLt : k < rs.length := List.mem_range.mp hk
            simp [hkLt]
          rw [hmap, Grouping.activeRules_none, ih.2.2.2.1]
        · simp [hactF, ih.2.2.2.2]

private theorem balance_weigh_append {α : Type} [DecidableEq α]
    (dem : List α) (xs ys : List (RuleClaims α)) :
    Balance.weigh dem (xs ++ ys) =
      Balance.weigh dem xs ++
      Balance.weigh (xs.foldl (fun d cl => d.filter fun x => decide (x ≠ cl.1)) dem) ys := by
  induction xs generalizing dem with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, Balance.weigh, List.foldl_cons, ih]

/-- Constructive `VecPlanRow` assignment across a list of `VecPhysRow`s mirroring `Balance.weigh`. -/
private def assignVecPhysRows {source : Circuit.System F} {id : String → Except String Nat}
    {vplan : VectorizedPlan source id}
    (claimsOf : FnRow F vplan.base → RuleClaims (Message F))
    (physRowOf : FnRow F vplan.base → Circuit.Row F) :
    List (Message F) → List (VecPhysRow F vplan) →
      List (VecPlanRow F) × List (List (RuleClaims (Message F) × Int))
  | _, [] => ([], [])
  | dem, .scalar row :: rest =>
      if row.isActive then
        let cl := claimsOf row
        let w : Int := (@List.count _ instBEqOfDecidableEq cl.1 dem : Int)
        let dem' := dem.filter fun x => decide (x ≠ cl.1)
        let (vrs, rrs) := assignVecPhysRows claimsOf physRowOf dem' rest
        (.scalar ⟨physRowOf row, w⟩ :: vrs, [(cl, w)] :: rrs)
      else
        assignVecPhysRows claimsOf physRowOf dem rest
  | dem, .vec e he hc w :: rest =>
      let laneFnRows := (VecPhysRow.vec e he hc w).unpack
      let (mults, rules, dem') := assignLaneMults claimsOf dem laneFnRows
      let physRow := Row.ofAssignment e.orig.name (e.lanes * (e.orig.numVars + 1)) w
      let (vrs, rrs) := assignVecPhysRows claimsOf physRowOf dem' rest
      (.vectorized physRow mults :: vrs, rules :: rrs)

/-- **Vectorized Row-to-Memo Bridge (`lowerVectorizedFullSystem_satisfied_implies_checkMemo`):**
From `LoweredVectorizedSystemSatisfied` over `Vectorize.lowerVectorizedFullSystem`, extracts
a `List (VecPlanRow F)` directly from the physical function traces such that:
1. `vplan.weightedRowCount vrows ≤ totalWeightedRows callableId vplan traces` (exact K-lane
   weighted row bound with ZERO tail-padding overhead!);
2. `vplan.checkMemo (Erasure.rawROM rom) root vrows = .ok ()`! -/
theorem lowerVectorizedFullSystem_satisfied_implies_checkMemo
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation) (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredVectorizedSystemSatisfied callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
        extDegree romLayout)
      traces < bound)
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips vplan.base) callableId root bound = true)
    (hctx : source.checkContext
      (Erasure.rawROM (extractWidthROM romWidths romLayout
        (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))) root = .ok ()) :
    ∃ vrows : List (VecPlanRow F),
      vplan.weightedRowCount vrows ≤ totalWeightedRows callableId vplan traces ∧
      vplan.checkMemo
        (Erasure.rawROM (extractWidthROM romWidths romLayout
          (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)))
        root vrows = .ok () := by
  classical
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, hbudFn⟩ := hsat.split
  set fnTrs := vecFnTracesOf callableId vplan traces
  set tblTrs := vecTblTracesOf callableId vplan fixedMaps logBlowup traces
  set romTrs := vecRomTracesOf callableId vplan fixedMaps logBlowup traces
  set rom := extractWidthROM romWidths romLayout romTrs
  obtain ⟨physRows, hfnLen, hfnHolds, hfnLed, hfnPush⟩ :=
    extract_vecPhysRows callableId vplan hvalid activated names logBlowup extDegree
      (lowerVectorizedPlanFunctionsOrdered callableId vplan) fnTrs (fun _ h => h) hFnAir
  set fnRows := physRows.flatMap VecPhysRow.unpack
  set tblLed := (List.zipWith circuitLedger
    ((lowerFixedTables (F := F) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)) tblTrs).sum
  set romLed := (List.zipWith circuitLedger
    ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)) romTrs).sum
  have htblSupp : ∀ t, tblLed t ≠ 0 → t ∈ source.mapClaims.map (encode callableId) :=
    fixedTables_ledger_support callableId fixedMaps logBlowup extDegree tblTrs hTblAir hsat.fixedValid
  have hromSupp : ∀ t, romLed t ≠ 0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨ t.head? = some (memsegTag : F) := by
    have hstep : ∀ (ws : List Nat) (trs : List (CircuitTrace F)),
        List.Forall₂ CircuitAirSatisfied
          ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map
            (compileRetune logBlowup extDegree)) trs →
        ∀ t, (List.zipWith circuitLedger
          ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map
            (compileRetune logBlowup extDegree)) trs).sum t ≠ 0 →
        (∃ e ∈ (Erasure.rawROM (extractWidthROM ws romLayout trs)).entries, t = encodeRom e) ∨
        t.head? = some (memsegTag : F) := by
      intro ws trs hR
      induction ws generalizing trs with
      | nil =>
          cases trs with
          | nil => intro t ht; simp [lowerRomCircuitsWithLayout_eq] at ht
          | cons _ _ => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
      | cons w ws ih =>
          cases trs with
          | nil => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
          | cons tr trs' =>
              rw [lowerRomCircuitsWithLayout_eq] at hR ⊢
              simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                Finsupp.add_apply] at hR ⊢
              obtain ⟨hRH, hRT⟩ := List.forall₂_cons.mp hR
              intro t ht
              by_cases hh : circuitLedger (compileRetune logBlowup extDegree
                  (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented)) tr t = 0
              · rw [hh, zero_add] at ht
                rcases ih trs' (by rw [lowerRomCircuitsWithLayout_eq]; exact hRT) t
                    (by rw [lowerRomCircuitsWithLayout_eq]; exact ht) with ⟨e, he, rfl⟩ | hmem
                · left
                  refine ⟨e, ?_, rfl⟩
                  simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                    List.flatten_cons, List.map_append, List.mem_append] at he ⊢
                  exact Or.inr he
                · exact Or.inr hmem
              · rcases klaneRom_circuitLedger_support w (romLayoutLanes romLayout w) segmented
                    logBlowup extDegree tr hRH t hh with ⟨e, he, rfl⟩ | ⟨_, hhead, _, _⟩
                · left
                  refine ⟨(e.1, Erasure.pack e.2), ?_, rfl⟩
                  simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                    List.flatten_cons, List.map_append, List.mem_append, List.mem_map]
                  exact Or.inl ⟨e, he, rfl⟩
                · exact Or.inr hhead
    exact hstep romWidths romTrs hRomAir
  have hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound := by
    intro e he
    simp only [rom, Erasure.rawROM, extractWidthROM, List.mem_map, List.mem_flatten] at he
    obtain ⟨⟨addr, ws⟩, ⟨xs, hxs, hmem⟩, rfl⟩ := he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxs
    have hlenR : romTrs.length = romWidths.length := by
      have := hRomAir.length_eq
      rw [lowerRomCircuitsWithLayout_eq] at this
      simp at this
      exact this.symm
    have hiLt : i < romWidths.length := by simp [List.length_zipWith, hlenR] at hi; exact hi
    rw [List.getElem_zipWith] at hmem
    have hlenWs : ws.length = romWidths[i] := klaneRomEntries_payload_length _ _ _ hmem
    simpa [Erasure.pack_words, hlenWs] using hromWidths romWidths[i] (List.getElem_mem hiLt)
  have hbalFn : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum + tblLed + romLed +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0 := by
    have h := hsat.logupBalanced
    rwa [hledSplit, ← hfnLed] at h
  have hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound := by
    unfold systemLookupBudget at hbudFn hbudget
    omega
  have hmemValid := fnRows_memory_valid callableId idOk vplan.base hsat.enablesOk root fnRows hfnHolds
    tblLed htblSupp rom romLed hromSupp boundaryLedger hsat.boundaryOk hbalFn small htags
    hpushLenBound hromEntryWidth hmemWidth hshaped
  have hprovider : ∀ {q : Message F}, ¬ source.MapClaim q →
      (q = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        q ∈ (Activation.compile c).requirements a) →
      ∃ row ∈ fnRows, ∃ c a, row.isActive = true ∧ row.activeChipAssign = some (c, a) ∧
        (Activation.compile c).conclusion a = q := fun hns hr =>
    fnRows_provider_exists callableId idOk vplan.base hsat.enablesOk root fnRows hfnHolds
      tblLed htblSupp rom romLed hromSupp boundaryLedger hsat.boundaryOk hbalFn small htags
      hpushLenBound hshaped hns hr
  let claimsOf : FnRow F vplan.base → RuleClaims (Message F) := fun row =>
    match row.activeChipAssign with
    | some (c, a) => ((Activation.compile c).conclusion a, (Activation.compile c).requirements a)
    | none => (root, [])
  let physRowOf : FnRow F vplan.base → Circuit.Row F
    | .single c _ w => Row.ofAssignment c.name (c.numVars + 1) w
    | .group p _ w => Row.ofAssignment p.checked.layout.name p.checked.layout.width w
  let actives := fnRows.filter FnRow.isActive
  let allRules := actives.map claimsOf
  let static : Message F → Bool := fun c => decide (source.MapClaim c)
  let demands := Balance.required static root allRules
  -- Helper: active `FnRow` passes `vplan.base.inspectRow`
  have hinspectAct : ∀ row ∈ fnRows, row.isActive = true →
      vplan.base.inspectRow (Erasure.rawROM rom) (physRowOf row) = .ok (some (claimsOf row)) := by
    intro row hmem hisAct
    obtain ⟨c, a, hact, _, _, _⟩ := FnRow.activeChipAssign_spec callableId (hfnHolds row hmem) hisAct
    have hmemRow := hmemValid row hmem c a hact
    simp only [claimsOf, hact]
    cases row with
    | single c' hc' w =>
        simp only [FnRow.isActive, decide_eq_true_eq] at hisAct
        simp only [FnRow.activeChipAssign, hisAct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hact
        obtain ⟨rfl, rfl⟩ := hact
        obtain ⟨_, formedA⟩ := activated c' hc'
        have hactSat : Scalar.Circuit.Satisfies (Activation.compile c').constraints w :=
          fun q hq => hfnHolds _ hmem q (List.mem_append_left _ hq)
        have hfin := Chip.finiteAssignment formedA w (Erasure.rawROM rom)
        have hvalidA : (Activation.compile c').ValidAssignment (Erasure.rawROM rom) w :=
          ⟨hactSat, hmemRow⟩
        have hchk : (Activation.compile c').checkRow (Erasure.rawROM rom)
            (Row.ofAssignment c'.name (c'.numVars + 1) w) =
            .ok ((Activation.compile c').conclusion w, (Activation.compile c').requirements w) := by
          apply Chip.checkRow_iff.mpr
          refine ⟨⟨formedA, Row.ofAssignment_length _ _ _, hfin.1.mp hvalidA⟩, ?_⟩
          exact Prod.ext hfin.2.1 hfin.2.2
        have hsel1 : (Row.ofAssignment c'.name (c'.numVars + 1) w).assignment c'.numVars = 1 := by
          rw [Row.ofAssignment_agree _ _ _ _ (Nat.lt_succ_self _)]; exact hisAct
        have hnamed : (Row.ofAssignment c'.name (c'.numVars + 1) w).chip = c'.name := rfl
        simp only [physRowOf, Grouping.Plan.inspectRow, hnamed,
          Aiur.Tiling.Bridge.find_single vplan.base hc', hchk, hsel1, ↓reduceIte]
    | group p hp w =>
        simp only [FnRow.isActive, decide_eq_true_eq] at hisAct
        simp only [FnRow.activeChipAssign, hisAct, ↓reduceIte] at hact
        cases hf : p.checked.layout.members.find? (fun n => decide (w n.selector = 1)) with
        | none => simp [hf] at hact
        | some mem =>
            simp only [hf, Option.some.injEq, Prod.mk.injEq] at hact
            obtain ⟨rfl, rfl⟩ := hact
            have hmIn := List.mem_of_find?_eq_some hf
            have hsel : w mem.selector = 1 := by simpa using List.find?_some hf
            have hvalidG : Scalar.Circuit.Satisfies p.checked.layout.constraints w :=
              fun q hq => hfnHolds _ hmem q (List.mem_append_left _ hq)
            exact group_inspect vplan.base names hp hmIn hvalidG hisAct hsel hmemRow
  -- Helper: find? on `vplan.entries` for `e ∈ vplan.entries`
  have hfindEntry : ∀ e ∈ vplan.entries,
      vplan.entries.find? (·.orig.name == e.orig.name) = some e := by
    intro e he
    have go : ∀ {xs : List (VectorizedSingle F)}, (xs.map (·.orig.name)).Nodup → e ∈ xs →
        xs.find? (·.orig.name == e.orig.name) = some e := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
          intro hndX hmem
          simp only [List.map_cons, List.nodup_cons] at hndX
          rcases List.mem_cons.mp hmem with rfl | htail
          · simp
          · have hne : x.orig.name ≠ e.orig.name := fun heq =>
              hndX.1 (List.mem_map.mpr ⟨e, htail, heq.symm⟩)
            simp [beq_false_of_ne hne, ih hndX.2 htail]
    exact go hv.1 he
  -- Prove correctness of `assignVecPhysRows` by induction on `ps : List (VecPhysRow F vplan)`
  have hassign : ∀ (ps : List (VecPhysRow F vplan)) (dem : List (Message F)),
      (∀ pr ∈ ps, pr ∈ physRows) →
      let res := assignVecPhysRows claimsOf physRowOf dem ps
      vplan.weightedRowCount res.1 ≤ (ps.flatMap VecPhysRow.unpack).length ∧
      res.1.mapM (vplan.weighRow (Erasure.rawROM rom)) = .ok res.2 ∧
      res.2.flatten = Balance.weigh dem (((ps.flatMap VecPhysRow.unpack).filter FnRow.isActive).map claimsOf) := by
    intro ps
    induction ps with
    | nil =>
        intro dem _
        simp [assignVecPhysRows, VectorizedPlan.weightedRowCount, Balance.weigh, pure, Except.pure]
    | cons pr rest ih =>
        intro dem hps
        have hprIn : pr ∈ physRows := hps pr List.mem_cons_self
        have hrestIn : ∀ x ∈ rest, x ∈ physRows := fun x hx => hps x (List.mem_cons_of_mem _ hx)
        cases pr with
        | scalar row =>
            have hrowIn : row ∈ fnRows :=
              List.mem_flatMap.mpr ⟨.scalar row, hprIn, List.mem_singleton_self _⟩
            by_cases hact : row.isActive = true
            · set dem' := dem.filter fun x => decide (x ≠ (claimsOf row).1)
              have ihR := ih dem' hrestIn
              dsimp only at ihR ⊢
              simp only [assignVecPhysRows, hact, ↓reduceIte]
              have hweigh : vplan.weighRow (Erasure.rawROM rom)
                  (.scalar ⟨physRowOf row, (@List.count _ instBEqOfDecidableEq (claimsOf row).1 dem : Int)⟩) =
                  .ok [(claimsOf row, (@List.count _ instBEqOfDecidableEq (claimsOf row).1 dem : Int))] := by
                simp only [VectorizedPlan.weighRow, Grouping.Plan.weigh,
                  hinspectAct row hrowIn hact]
              refine ⟨?_, ?_, ?_⟩
              · simp only [VectorizedPlan.weightedRowCount, List.map_cons, List.sum_cons,
                  VectorizedPlan.laneWeight, List.flatMap_cons, VecPhysRow.unpack,
                  List.singleton_append, List.length_cons]
                have h1 : (List.map vplan.laneWeight (assignVecPhysRows claimsOf physRowOf dem' rest).1).sum ≤
                    (rest.flatMap VecPhysRow.unpack).length := ihR.1
                change 1 + (List.map vplan.laneWeight (assignVecPhysRows claimsOf physRowOf dem' rest).1).sum ≤ _
                omega
              · rw [List.mapM_cons, hweigh]
                have hrestM := ihR.2.1
                dsimp only [dem'] at hrestM
                simp only [bind, Except.bind, pure, Except.pure, hrestM]
              · simp only [List.flatten_cons, List.singleton_append, List.flatMap_cons,
                  VecPhysRow.unpack, List.filter_cons, hact, ↓reduceIte,
                  List.map_cons, Balance.weigh]
                exact congrArg
                  ((claimsOf row, (@List.count _ instBEqOfDecidableEq (claimsOf row).1 dem : Int)) :: ·)
                  ihR.2.2
            · have hactF : row.isActive = false := Bool.eq_false_iff.mpr hact
              have ihR := ih dem hrestIn
              dsimp only at ihR ⊢
              simp only [assignVecPhysRows, hactF, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ihR.2.1, ?_⟩
              · simp only [List.flatMap_cons, VecPhysRow.unpack, List.singleton_append, List.length_cons]
                omega
              · simp only [List.flatMap_cons, VecPhysRow.unpack, List.singleton_append,
                  List.filter_cons, hactF, Bool.false_eq_true, ↓reduceIte, ihR.2.2]
        | vec e he hc w =>
            set laneFnRows := (VecPhysRow.vec (vplan := vplan) e he hc w).unpack
            have hlSpec := assignLaneMults_spec claimsOf dem laneFnRows
            set lres := assignLaneMults claimsOf dem laneFnRows
            have ihR := ih lres.2.2 hrestIn
            dsimp only at hlSpec ihR ⊢
            simp only [assignVecPhysRows]
            set physRow := Row.ofAssignment e.orig.name (e.lanes * (e.orig.numVars + 1)) w
            have hfindE := hfindEntry e he
            have hlanesEq : vplan.lanesOf e.orig.name = e.lanes := by
              simp [VectorizedPlan.lanesOf, hfindE]
            have hmultLen : lres.1.length = e.lanes := by
              simpa [laneFnRows, VecPhysRow.unpack] using hlSpec.1
            have heSpec := hv.2 e he
            have hvecChk : checkVectorize (Activation.compile e.orig) e.vec e.lanes = true :=
              heSpec.1.1.2
            have hvecSpec := checkVectorize_spec hvecChk
            obtain ⟨_, formedA⟩ := activated e.orig hc
            have hnumVarsA : (Activation.compile e.orig).numVars = e.orig.numVars + 1 := rfl
            -- Show every lane `j < e.lanes` is valid for `Activation.compile e.orig` in `Erasure.rawROM rom`
            have hlaneValid : ∀ j < e.lanes,
                let laneRow := unpackLaneRow e.orig.name (Activation.compile e.orig).numVars physRow j
                (Activation.compile e.orig).ValidRow (Erasure.rawROM rom) laneRow ∧
                laneRow.assignment e.orig.numVars = vecLaneAssign e.orig e.lanes w j e.orig.numVars ∧
                (laneRow.assignment e.orig.numVars = 1 →
                  ((Activation.compile e.orig).receive laneRow,
                   (Activation.compile e.orig).premises laneRow) =
                  claimsOf (FnRow.single e.orig hc (vecLaneAssign e.orig e.lanes w j))) := by
              intro j hj
              dsimp only
              set laneW := vecLaneAssign e.orig e.lanes w j
              set laneRow := unpackLaneRow e.orig.name (Activation.compile e.orig).numVars physRow j
              have hrowIn : FnRow.single (plan := vplan.base) e.orig hc laneW ∈ fnRows :=
                List.mem_flatMap.mpr ⟨.vec e he hc w, hprIn,
                  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
              have hholdsJ := hfnHolds _ hrowIn
              have hactSat : Scalar.Circuit.Satisfies (Activation.compile e.orig).constraints laneW :=
                fun q hq => hholdsJ q (List.mem_append_left _ hq)
              have hsel01 : laneW e.orig.numVars = 0 ∨ laneW e.orig.numVars = 1 := by
                have h := hactSat (Activation.boolean e.orig.numVars) (by simp [Activation.compile])
                simpa [Activation.boolean, Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] using h
              have hmemJ : ∀ m ∈ (Activation.compile e.orig).memory,
                  MemoryLookup.Valid (Erasure.rawROM rom) laneW m := by
                rcases hsel01 with hoff | hon
                · intro m hm henab
                  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
                  have hguard : (Activation.memory e.orig.numVars m0).enable ∈ Activation.guards e.orig :=
                    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨m0, hm0, rfl⟩))
                  have hsil := hactSat (Activation.silent e.orig.numVars (Activation.memory e.orig.numVars m0).enable)
                    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hguard, rfl⟩)))
                  simp only [Activation.silent, Polynomial.denote_simplify,
                    Scalar.Circuit.ArithExpr.denote, hoff, sub_zero, one_mul] at hsil
                  exact absurd (hsil.symm.trans henab) zero_ne_one
                · exact hmemValid _ hrowIn e.orig laneW (by simp [FnRow.activeChipAssign, hon])
              -- Show `laneRow = Row.ofAssignment e.orig.name (e.orig.numVars + 1) laneW`!
              have hlaneEq : laneRow = Row.ofAssignment e.orig.name (e.orig.numVars + 1) laneW := by
                unfold laneRow unpackLaneRow physRow Row.ofAssignment
                congr 1
                apply List.ext_getElem
                · simp only [hnumVarsA, List.length_take, List.length_drop, List.length_ofFn]
                  have h1 : (j + 1) * (e.orig.numVars + 1) ≤ e.lanes * (e.orig.numVars + 1) :=
                    Nat.mul_le_mul_right _ hj
                  have h2 : j * (e.orig.numVars + 1) + (e.orig.numVars + 1) =
                      (j + 1) * (e.orig.numVars + 1) := by ring
                  omega
                · intro k hk1 hk2
                  have hkLt : k < e.orig.numVars + 1 := by simpa using hk2
                  have hne : k ≠ e.orig.numVars + 1 := Nat.ne_of_lt hkLt
                  simp only [hnumVarsA, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
                    laneW, vecLaneAssign, hne, ↓reduceIte]
              have hfin := Chip.finiteAssignment formedA laneW (Erasure.rawROM rom)
              have hvalidA : (Activation.compile e.orig).ValidAssignment (Erasure.rawROM rom) laneW :=
                ⟨hactSat, hmemJ⟩
              rw [hlaneEq]
              refine ⟨⟨formedA, Row.ofAssignment_length _ _ _, hfin.1.mp hvalidA⟩, ?_, ?_⟩
              · rw [Row.ofAssignment_agree _ _ _ _ (Nat.lt_succ_self _)]
              · intro hon
                rw [Row.ofAssignment_agree _ _ _ _ (Nat.lt_succ_self _)] at hon
                simp only [claimsOf, FnRow.activeChipAssign, hon, ↓reduceIte]
                exact Prod.ext hfin.2.1.symm hfin.2.2.symm
            have hvecValid : e.vec.ValidRow (Erasure.rawROM rom) physRow :=
              (validRow_vec_iff hvecChk (Erasure.rawROM rom)
                (by simp [physRow, hnumVarsA])).mpr (fun j hj => (hlaneValid j hj).1)
            have hvecChkRow : e.vec.checkRow (Erasure.rawROM rom) physRow =
                .ok (e.vec.receive physRow, e.vec.premises physRow) :=
              Chip.checkRow_iff.mpr ⟨hvecValid, rfl⟩
            have hlanesMapM :
                (List.range e.lanes).mapM (fun j => weighVecLane e physRow (lres.1.getD j 0) j) =
                .ok ((List.range laneFnRows.length).map fun j =>
                  if hj : j < laneFnRows.length then
                    if laneFnRows[j].isActive then some (claimsOf laneFnRows[j], lres.1.getD j 0) else none
                  else none) := by
              have hlenL : laneFnRows.length = e.lanes := by simp [laneFnRows, VecPhysRow.unpack]
              have hrange : List.range laneFnRows.length = List.range e.lanes := congrArg List.range hlenL
              rw [hrange]
              have hgo : ∀ (js : List Nat), (∀ j ∈ js, j < e.lanes) →
                  js.mapM (fun j => weighVecLane e physRow (lres.1.getD j 0) j) =
                  .ok (js.map fun j =>
                    if hj : j < laneFnRows.length then
                      if laneFnRows[j].isActive then some (claimsOf laneFnRows[j], lres.1.getD j 0) else none
                    else none) := by
                intro js
                induction js with
                | nil => intro _; rfl
                | cons j jrest ihJ =>
                    intro hjAll
                    have hjLt : j < e.lanes := hjAll j List.mem_cons_self
                    have hjL : j < laneFnRows.length := hlenL ▸ hjLt
                    have hgetJ : laneFnRows[j]'hjL =
                        FnRow.single e.orig hc (vecLaneAssign e.orig e.lanes w j) := by
                      simp [laneFnRows, VecPhysRow.unpack]
                    have hlaneJ := hlaneValid j hjLt
                    have hjWeigh : weighVecLane e physRow (lres.1.getD j 0) j =
                        .ok (if laneFnRows[j].isActive then some (claimsOf laneFnRows[j], lres.1.getD j 0) else none) := by
                      unfold weighVecLane
                      dsimp only
                      rw [hlaneJ.2.1]
                      by_cases hon : vecLaneAssign e.orig e.lanes w j e.orig.numVars = 1
                      · have hactJ : laneFnRows[j].isActive = true := by
                          rw [hgetJ]; simp [FnRow.isActive, hon]
                        simp only [hon, ↓reduceIte, hactJ, Except.ok.injEq, Option.some.injEq,
                          Prod.mk.injEq, and_true]
                        have hcl := hlaneJ.2.2 (hlaneJ.2.1.trans hon)
                        rw [hgetJ]
                        exact hcl
                      · have hactF : laneFnRows[j].isActive = false := by
                          rw [hgetJ]; simp [FnRow.isActive, hon]
                        have hm0 : lres.1.getD j 0 = 0 := hlSpec.2.2.1 j hjL hactF
                        simp only [hon, ↓reduceIte, hm0, hactF, Bool.false_eq_true]
                    rw [List.mapM_cons, hjWeigh]
                    simp only [bind, Except.bind, ihJ (fun k hk => hjAll k (List.mem_cons_of_mem _ hk)),
                      pure, Except.pure, List.map_cons, hjL, ↓reduceDIte]
              exact hgo (List.range e.lanes) (fun j hj => List.mem_range.mp hj)
            have hweighVec : vplan.weighRow (Erasure.rawROM rom) (.vectorized physRow lres.1) =
                .ok lres.2.1 := by
              unfold VectorizedPlan.weighRow
              have hchipName : physRow.chip = e.orig.name := rfl
              simp only [hchipName, hfindE, hmultLen, bne_self_eq_false, Bool.false_eq_true,
                ↓reduceIte, hvecChkRow, hlanesMapM, hlSpec.2.2.2.1]
            refine ⟨?_, ?_, ?_⟩
            · simp only [VectorizedPlan.weightedRowCount, List.map_cons, List.sum_cons,
                VectorizedPlan.laneWeight, List.flatMap_cons, List.length_append]
              have hchipName : physRow.chip = e.orig.name := rfl
              rw [hchipName, hlanesEq]
              have hlenU : (VecPhysRow.vec (vplan := vplan) e he hc w).unpack.length = e.lanes := by
                simp [VecPhysRow.unpack]
              rw [hlenU]
              have h1 : (List.map vplan.laneWeight (assignVecPhysRows claimsOf physRowOf lres.2.2 rest).1).sum ≤
                  (rest.flatMap VecPhysRow.unpack).length := ihR.1
              change e.lanes + (List.map vplan.laneWeight (assignVecPhysRows claimsOf physRowOf lres.2.2 rest).1).sum ≤ _
              omega
            · rw [List.mapM_cons, hweighVec]
              have hrestM := ihR.2.1
              dsimp only [lres, laneFnRows] at hrestM
              simp only [bind, Except.bind, pure, Except.pure, hrestM]
              rfl
            · simp only [List.flatten_cons, List.flatMap_cons, List.filter_append, List.map_append]
              rw [balance_weigh_append, ← hlSpec.2.1, ← hlSpec.2.2.2.2]
              exact congrArg (lres.2.1 ++ ·) ihR.2.2
  obtain ⟨hwtLe, hmapM, hflatEq⟩ := hassign physRows demands (fun _ h => h)
  set res := assignVecPhysRows claimsOf physRowOf demands physRows
  have hcovered : ∀ claim ∈ demands, ∃ rule ∈ allRules, rule.1 = claim := by
    intro claim hclaim
    simp only [demands, Balance.required, List.mem_filter, Bool.not_eq_true', static,
      decide_eq_false_iff_not] at hclaim
    obtain ⟨hmemC, hnotStatic⟩ := hclaim
    have hreq : claim = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        claim ∈ (Activation.compile c).requirements a := by
      rcases List.mem_cons.mp hmemC with rfl | hmemC
      · exact Or.inl rfl
      · obtain ⟨rule, hrule, hcl⟩ := List.mem_flatMap.mp hmemC
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrule
        have hrIn := (List.mem_filter.mp hrow).1
        have hrAct := (List.mem_filter.mp hrow).2
        obtain ⟨c, a, hact, _, _, _⟩ := FnRow.activeChipAssign_spec callableId (hfnHolds row hrIn) hrAct
        simp only [claimsOf, hact] at hcl
        exact Or.inr ⟨row, hrIn, c, a, hact, hcl⟩
    obtain ⟨row, hrow, c, a, hisAct, hact, hconc⟩ := hprovider hnotStatic hreq
    refine ⟨claimsOf row, List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hrow, hisAct⟩, rfl⟩,
      by simp [claimsOf, hact, hconc]⟩
  have hzero : (Balance.accumulator static root res.2.flatten).isZero = true := by
    rw [hflatEq]
    exact Balance.weigh_balanced (static := static) (root := root) hcovered
  refine ⟨res.1, hwtLe.trans (le_of_eq hfnLen), ?_⟩
  unfold VectorizedPlan.checkMemo
  simp only [hctx, hmapM]
  simp only [static] at hzero
  simp only [hzero, ↓reduceIte]

section GoldilocksVectorized

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- **Full Stage-2 Vectorized Multi-STARK → Call-Depth-Bounded Source Evaluation (Goldilocks):**
Composes `batch_stage2_logup_eq_trimmed_sum` + `trimmed_ledger_zero_of_logup_sum` +
`extractWidthROM_valid_unsegmented` + `lowerVectorizedFullSystem_satisfied_implies_checkMemo` +
`Vectorize.depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks` under the
K-lane weighted row sum `totalWeightedRows callableId vplan traces ≤ maxBatchRows`! -/
theorem lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalWeightedRows callableId vplan traces ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalWeightedRows callableId vplan traces *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
      extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
            extDegree romLayout) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredVectorizedSystemSatisfied callableId vplan fixedMaps romWidths logBlowup
      false extDegree romLayout root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbal⟩
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨vrows, hwtLe, hchecked⟩ :=
    lowerVectorizedFullSystem_satisfied_implies_checkMemo callableId idOk vplan hvvalid activated
      names fixedMaps romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth
      hshaped hctx
  obtain ⟨value, heap, heval, hrep⟩ :=
    depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks prepared compiled physical
      certified bits vplan hvvalid activated selected hromValid signed rooted outside
      (hwtLe.trans hrowsBound) hchecked arguments decoded
  have hdepthLe :
      ((vplan.weightedRowCount vrows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalWeightedRows callableId vplan traces *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwtLe)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

end GoldilocksVectorized

end S706


end Aiur.MultiStarkBridge

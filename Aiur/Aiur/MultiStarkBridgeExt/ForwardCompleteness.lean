import Aiur.MultiStarkBridgeExt.FixedTables
import Aiur.Optimized.Depth.Completeness
import Aiur.Optimized.Grouping.Completeness
import Aiur.Optimized.ExactCompleteness

set_option autoImplicit false

namespace Aiur.MultiStarkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff static_of_checkDepthPlan)

/-! ## Section 5 (`S7-03` Link 4): Multi-STARK Forward Completeness

Constructively lifts any accepted grouping memo proof `plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()`
to a full Multi-STARK trace family satisfying `LoweredSystemSatisfied` over `lowerFullSystem`
(supporting both `.scalar` and `.vectorized` ROM layouts), constructs the Stage-2 grouped LogUp
accumulators for any verifier challenges `(β, γ)` with nonzero denominators, and composes the
entire Square 7 forward-completeness chain end to end from `Modules.Prepared.ExactEvalFn` (zero
`ptrEqFree`) through `ModulesArtifact.physical_heap_complete_exact`, `Depth.derives_complete_of_depthCertified`
(and `_noGap`), `Grouping.Plan.checkMemo_complete_unit`, `checkMemo_implies_lowerFullSystem_satisfied`,
and `loweredSystemSatisfied_implies_stage2`. -/

section S703

/-! ### Part 5A: Stage-2 Grouped Rational LogUp Completeness -/

section Stage2Completeness

variable {F K : Type} [Field F] [DecidableEq F] [Field K]

omit [DecidableEq F] in
/-- Constructive per-circuit Stage-2 LogUp accumulators for any `CompiledCircuit` and trace
whose lookup denominators are nonzero at every row. -/
theorem circuitStage2_construct (embed : F →+* K) (β γ : K)
    (c : CompiledCircuit F) (tr : CircuitTrace F)
    (hne : ∀ r < tr.height, ∀ l ∈ c.lookups,
      (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
        (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
        (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    ∃ (acc : Nat → Nat → K) (accInitial accFinal : K),
      CircuitStage2Satisfied embed β γ c tr acc accInitial accFinal := by
  let rowChunks : Nat → List (List (K × K)) := fun r =>
    MultiStarkSpec.chunkList c.lookupGroupSize
      (c.lookups.map fun l =>
        evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
          (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
          (if r + 1 < tr.height then 1 else 0) l)
  let rowSum : Nat → K := fun r => ungroupedLogUpSum (rowChunks r).flatten
  let accInitial : K := 0
  let accFinal : K := ((List.range tr.height).map rowSum).sum
  let acc : Nat → Nat → K := fun r g =>
    ((List.range r).map rowSum).sum + ungroupedLogUpSum ((rowChunks r).take g).flatten
  refine ⟨acc, accInitial, accFinal, ?_⟩
  by_cases h0 : tr.height = 0
  · left
    exact ⟨h0, by simp [accInitial, accFinal, h0]⟩
  · right
    have hpos : 0 < tr.height := Nat.pos_of_ne_zero h0
    refine ⟨⟨hpos, ?_⟩, hne⟩
    intro r hr
    have hnext : acc ((r + 1) % tr.height) 0 + (if r + 1 = tr.height then accFinal - accInitial else 0) =
        ((List.range (r + 1)).map rowSum).sum := by
      by_cases hlast : r + 1 = tr.height
      · simp [hlast, Nat.mod_self, acc, accInitial, accFinal, ungroupedLogUpSum]
      · have hlt : r + 1 < tr.height := by omega
        simp [hlast, Nat.mod_eq_of_lt hlt, acc, ungroupedLogUpSum]
    have hrangeSucc : ((List.range (r + 1)).map rowSum).sum =
        ((List.range r).map rowSum).sum + rowSum r := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change RowLogUpSatisfied (rowChunks r) (acc r) (acc ((r + 1) % tr.height) 0)
      (if r + 1 = tr.height then accFinal - accInitial else 0)
    unfold RowLogUpSatisfied
    cases hrc : rowChunks r with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hrow0 : rowSum r = 0 := by simp [rowSum, hrc, ungroupedLogUpSum]
        have hacc0 : acc r 0 = ((List.range r).map rowSum).sum := by
          simp [acc, ungroupedLogUpSum]
        linear_combination hnext + hrangeSucc + hrow0 - hacc0
    | cons ch0 chs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        intro g hg
        have hg' : g < (rowChunks r).length := by simpa [hrc] using hg
        have hgetEq : (ch0 :: chs)[g]'hg = (rowChunks r)[g]'hg' := by simp [hrc]
        have hne_g : ∀ t ∈ (ch0 :: chs)[g]'hg, t.2 ≠ 0 := by
          intro t ht
          rw [hgetEq] at ht
          have hflat : t ∈ (rowChunks r).flatten :=
            List.mem_flatten.mpr ⟨(rowChunks r)[g]'hg', List.getElem_mem hg', ht⟩
          dsimp only [rowChunks] at hflat
          rw [MultiStarkSpec.chunkList_flatten] at hflat
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hflat
          exact hne r hr l hl
        refine (chunk_constraint_iff_sum_inv hne_g (acc r g) _).mpr ?_
        have htakeSucc : ((rowChunks r).take (g + 1)).flatten =
            ((rowChunks r).take g).flatten ++ (rowChunks r)[g]'hg' := by
          rw [List.take_succ_eq_append_getElem hg', List.flatten_append, List.flatten_singleton]
        rw [hgetEq]
        by_cases hgNext : g + 1 < (ch0 :: chs).length
        · simp only [hgNext, ↓reduceIte]
          dsimp only [acc]
          rw [htakeSucc, ungroupedLogUpSum_append]
          ring
        · simp only [hgNext, ↓reduceIte]
          have hlenEq : g + 1 = (rowChunks r).length := by rw [hrc]; omega
          have htakeAll : (rowChunks r).take (g + 1) = rowChunks r := by
            rw [hlenEq, List.take_length]
          have hflatEq : (rowChunks r).flatten =
              ((rowChunks r).take g).flatten ++ (rowChunks r)[g]'hg' :=
            (congrArg List.flatten htakeAll).symm.trans htakeSucc
          rw [hnext, hrangeSucc]
          dsimp only [acc, rowSum]
          rw [hflatEq, ungroupedLogUpSum_append]
          ring

/-- **Generic Stage-2 Forward Completeness (`trimmed_balance_implies_stage2`):**
For ANY lowered Multi-STARK circuit list (whether from `lowerFullSystem`,
`lowerFullSystemWithPolicy`, or `lowerVectorizedFullSystem`) whose Stage-1 traces have balanced
trimmed LogUp ledger, and for ANY extension field `K`, embedding `embed : F →+* K`, and
challenges `(β, γ)` with nonzero lookup denominators, there exist Stage-2 grouped LogUp
accumulators satisfying `CircuitStage2Satisfied` on every circuit and exact global closure. -/
theorem trimmed_balance_implies_stage2 (embed : F →+* K) (β γ : K)
    (circuits : List (CompiledCircuit F)) (traces : List (CircuitTrace F))
    (rootTuple : List F) (boundaryLedger : Ledger F)
    (hlen : traces.length = circuits.length)
    (hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger circuits traces).sum +
        Finsupp.single rootTuple 1 + boundaryLedger) = 0)
    (hden : ∀ (i : Nat) (hi : i < circuits.length),
      let tr := traces[i]'(hlen ▸ hi)
      ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
        (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
          (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
          (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
      (∀ (i : Nat) (hi : i < circuits.length),
        CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
          (acc i) (accInitial i) (accFinal i)) ∧
      ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ (rootTuple.map embed))⁻¹ +
        ledgerLogUpSum embed β γ boundaryLedger = 0 := by
  classical
  let witness : ∀ i : Nat, (Nat → Nat → K) × K × K := fun i =>
    if hi : i < circuits.length then
      let hex := circuitStage2_construct embed β γ circuits[i] (traces[i]'(hlen ▸ hi)) (hden i hi)
      (Classical.choose hex,
       Classical.choose (Classical.choose_spec hex),
       Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
    else (fun _ _ => 0, 0, 0)
  let acc : Nat → Nat → Nat → K := fun i => (witness i).1
  let accInitial : Nat → K := fun i => (witness i).2.1
  let accFinal : Nat → K := fun i => (witness i).2.2
  have hsat : ∀ (i : Nat) (hi : i < circuits.length),
      CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
        (acc i) (accInitial i) (accFinal i) := by
    intro i hi
    simp only [acc, accInitial, accFinal, witness, hi, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (circuitStage2_construct embed β γ circuits[i] (traces[i]'(hlen ▸ hi)) (hden i hi))))
  refine ⟨acc, accInitial, accFinal, hsat, ?_⟩
  have hsum0 : ledgerLogUpSum embed β γ
      (Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger circuits traces).sum +
          Finsupp.single rootTuple 1 + boundaryLedger)) = 0 := by
    rw [hbal, ledgerLogUpSum_zero]
  rw [ledgerLogUpSum_mapDomain_trimZeros, ledgerLogUpSum_add, ledgerLogUpSum_add,
    ledgerLogUpSum_single, map_one, one_mul, ledgerLogUpSum_list_sum] at hsum0
  have hzip :
      ((List.zipWith circuitLedger circuits traces).map (ledgerLogUpSum embed β γ)) =
      ((List.range circuits.length).map fun i => accFinal i - accInitial i) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < circuits.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
      exact (circuitStage2_delta_eq_ledger embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
        (acc i) (accInitial i) (accFinal i) (hsat i hi)).symm
  rw [← hzip]
  exact hsum0

/-- **Stage-2 Forward Completeness from `LoweredSystemSatisfied` (`loweredSystemSatisfied_implies_stage2`):**
Specializes `trimmed_balance_implies_stage2` directly to any Stage-1 witness satisfying
`LoweredSystemSatisfied` over `lowerFullSystem`. -/
theorem loweredSystemSatisfied_implies_stage2
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger traces)
    (embed : F →+* K) (β γ : K)
    (hden : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout).length),
      let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
      ∀ r < tr.height,
        ∀ l ∈ (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)[i].lookups,
          (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
            (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
            (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
      (∀ (i : Nat)
        (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout).length),
        CircuitStage2Satisfied embed β γ
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
            extDegree romLayout)[i]
          (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
          (acc i) (accInitial i) (accFinal i)) ∧
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ boundaryLedger = 0 :=
  trimmed_balance_implies_stage2 embed β γ _ traces (encode callableId root) boundaryLedger
    hsat.airOk.length_eq.symm hsat.logupBalanced hden

end Stage2Completeness

/-! ### Part 5B: Constructive Stage-1 Trace Synthesis (`checkMemo_implies_lowerFullSystem_satisfied`) -/

section Stage1Completeness

variable {F : Type} [Field F] [DecidableEq F]

/-- Disjointness of a grouping plan's source-chip assignment: no source chip appears both
as a single and inside a group, nor in two distinct groups. Holds for `preparePlan` and
every non-overlapping partition. -/
def PlanDisjoint {source : Circuit.System F} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) : Prop :=
  (∀ c ∈ plan.singles, ∀ p ∈ plan.groups, c ∉ p.sources) ∧
  (∀ p ∈ plan.groups, ∀ q ∈ plan.groups, p ≠ q → ∀ c ∈ p.sources, c ∉ q.sources)

/-- Preprocessed fixed-table matrices satisfying `FixedTablesValid` on every row and
covering every static map claim `mc ∈ source.mapClaims` on at least one non-empty table row. -/
def FixedTablesCover {source : Circuit.System F} (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (tblPreps : List (Nat → Nat → F)) : Prop :=
  let tblInps := lowerFixedTables (F := F) fixedMaps logBlowup
  ∃ hlen : tblPreps.length = tblInps.length,
    (∀ (t : Nat) (ht : t < tblInps.length),
      let inp := tblInps[t]
      0 < inp.preprocessed.height →
      ∀ r < inp.preprocessed.height, ∀ l ∈ inp.lookups,
        l.args.map (fun e => e.eval 0 0 ((tblPreps[t]'(hlen.symm ▸ ht)) r) 0 0 0) ∈
          source.mapClaims.map (encode callableId)) ∧
    (∀ mc ∈ source.mapClaims,
      ∃ (t : Nat) (ht : t < tblInps.length),
        let inp := tblInps[t]
        0 < inp.preprocessed.height ∧
        ∃ r < inp.preprocessed.height, ∃ (j : Nat) (hj : j < inp.lookups.length),
          inp.lookups[j].args.map (fun e => e.eval 0 0 ((tblPreps[t]'(hlen.symm ▸ ht)) r) 0 0 0) =
            encode callableId mc)

omit [DecidableEq F] in
private theorem finsupp_list_sum_apply {α : Type} [DecidableEq α]
    (xs : List (Finsupp α F)) (a : α) :
    xs.sum a = (xs.map fun L => L a).sum := by
  induction xs with
  | nil => simp
  | cons L rest ih => simp [ih]

private theorem mapDomain_sum_list (xs : List (Ledger F)) :
    Finsupp.mapDomain trimZeros xs.sum = (xs.map (Finsupp.mapDomain trimZeros)).sum := by
  induction xs with
  | nil => simp
  | cons L rest ih => simp only [List.sum_cons, List.map_cons, Finsupp.mapDomain_add, ih]

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) (hi1 : i < xs.length) (hi2 : i < ys.length), R xs[i] ys[i]) →
      List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, h, hall =>
      .cons (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (forall₂_of_getElem (by simpa using h) fun i hi1 hi2 =>
          hall (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))

private theorem forall₂_append_pair {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 hr1, h2 => .cons h1 (forall₂_append_pair hr1 h2)

private theorem list_sum_eq_single_nodup {α M : Type} [AddCommMonoid M]
    {xs : List α} (hnd : xs.Nodup) {x0 : α} (hx0 : x0 ∈ xs) (f : α → M)
    (hzero : ∀ x ∈ xs, x ≠ x0 → f x = 0) :
    (xs.map f).sum = f x0 := by
  induction xs with
  | nil => cases hx0
  | cons a rest ih =>
      obtain ⟨haNot, hndR⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx0 with rfl | hxR
      · have hrest : (rest.map f).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hzero z (List.mem_cons_of_mem _ hz) (fun heq => haNot (heq ▸ hz))
        rw [hrest, add_zero]
      · have hne : a ≠ x0 := fun heq => haNot (heq ▸ hxR)
        rw [hzero a List.mem_cons_self hne, zero_add]
        exact ih hndR hxR (fun z hz => hzero z (List.mem_cons_of_mem _ hz))

/-- Generic first-occurrence cancellation over any finite `Nodup` list of slots:
putting `target (key s)` on the first slot with each key and `0` on duplicates produces
total ledger `-target`. -/
private theorem firstSlot_cancel_sum {α : Type} [DecidableEq α]
    (slots : List α) (hnd : slots.Nodup) (key : α → List F) (target : Ledger F)
    (hcover : ∀ k, target k ≠ 0 → ∃ s ∈ slots, key s = k) :
    (slots.map fun s =>
      Finsupp.single (key s)
        (-(if slots.find? (fun s' => decide (key s' = key s)) = some s then
            target (key s)
          else 0))).sum = -target := by
  ext k
  rw [Tiling.System.ledger_list_sum, List.map_map, Finsupp.neg_apply]
  cases hf : slots.find? (fun s' => decide (key s' = k)) with
  | none =>
      have hno : ∀ s ∈ slots, key s ≠ k := by
        intro s hs hkeq
        have := List.find?_eq_none.mp hf s hs
        simp [hkeq] at this
      have ht0 : target k = 0 := by
        by_contra hne
        obtain ⟨s, hs, hkeq⟩ := hcover k hne
        exact hno s hs hkeq
      rw [ht0, neg_zero]
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      simp only [Function.comp_apply, Finsupp.single_apply, eq_comm (a := k), hno s hs, ↓reduceIte]
  | some s0 =>
      have hs0 : s0 ∈ slots := List.mem_of_find?_eq_some hf
      have hkey0 : key s0 = k := by simpa using List.find?_some hf
      have hsingle := list_sum_eq_single_nodup hnd hs0
        (fun s => Finsupp.single (key s)
          (-(if slots.find? (fun s' => decide (key s' = key s)) = some s then
              target (key s)
            else 0)) k)
        (fun s _ hne => by
          by_cases hk : key s = k
          · rw [hk, hf]
            have hne' : ¬ (some s0 = some s) := fun h => hne (Option.some.inj h).symm
            simp [hne']
          · simp [hk])
      simpa only [Function.comp_def, hkey0, hf, ↓reduceIte, Finsupp.single_apply] using hsingle

omit [DecidableEq F] in
private theorem callLedger_zero_of_dynamic {α : Type} [DecidableEq α]
    (static : α → Bool) (root : α) (rules : List (RuleClaims α × Int))
    (hzero : (Balance.accumulator static root rules).isZero = true)
    (q : α) (hdyn : static q = false) :
    ((if root = q then (1 : F) else 0) +
      (rules.map fun r =>
        (if r.1.1 = q then -(r.2 : F) else 0) +
        (r.1.2.map fun p => if p = q then (1 : F) else 0).sum).sum) = 0 := by
  have hval := (Accumulator.isZero_iff _).mp hzero q
  simp only [Balance.accumulator, Accumulator.value_append, Accumulator.value_requires,
    Accumulator.value_provides] at hval
  have hfilt :
      ((Balance.required static root (rules.map Prod.fst)).count q : Int) =
      ((if root = q then (1 : Int) else 0) +
        (rules.map fun r => (r.1.2.map fun p => if p = q then (1 : Int) else 0).sum).sum) := by
    have hcount_filt : ∀ (xs : List α),
        ((xs.filter fun c => !static c).count q : Int) =
          (xs.map fun p => if p = q then (1 : Int) else 0).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          by_cases hxq : x = q
          · subst hxq
            simp only [List.filter_cons, hdyn, Bool.not_false, ↓reduceIte, List.count_cons_self,
              Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, ih]
            omega
          · by_cases hsx : static x = true
            · simp [hsx, hxq, ih]
            · have hsf : static x = false := Bool.eq_false_iff.mpr hsx
              simp [hsf, hxq, ih]
    unfold Balance.required
    rw [hcount_filt]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    clear hval hcount_filt hzero
    induction rules with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
          List.sum_cons]
        exact congrArg (_ + ·) ih
  have hprov :
      Accumulator.value (rules.map fun r => (r.1.1, r.2)) q =
        (rules.map fun r => if r.1.1 = q then r.2 else 0).sum := by
    simp [Accumulator.value, List.map_map, Function.comp_def]
  rw [hfilt, hprov] at hval
  have hcast :
      (((if root = q then (1 : Int) else 0) +
        (rules.map fun r =>
          (if r.1.1 = q then -r.2 else 0) +
          (r.1.2.map fun p => if p = q then (1 : Int) else 0).sum).sum : Int) : F) = 0 := by
    have hint :
        (if root = q then (1 : Int) else 0) +
          (rules.map fun r =>
            (if r.1.1 = q then -r.2 else 0) +
            (r.1.2.map fun p => if p = q then (1 : Int) else 0).sum).sum = 0 := by
      have hsplit :
          (rules.map fun r =>
            (if r.1.1 = q then -r.2 else 0) +
            (r.1.2.map fun p => if p = q then (1 : Int) else 0).sum).sum =
          -(rules.map fun r => if r.1.1 = q then r.2 else 0).sum +
            (rules.map fun r => (r.1.2.map fun p => if p = q then (1 : Int) else 0).sum).sum := by
        clear hval hfilt hprov hzero
        induction rules with
        | nil => simp
        | cons r rest ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ih]
            split_ifs <;> omega
      rw [hsplit]
      omega
    rw [hint, Int.cast_zero]
  have hmapInt : ∀ {β : Type} (xs : List β) (g : β → Int),
      ((xs.map g).sum : F) = (xs.map fun x => (g x : F)).sum := by
    intro β xs g
    induction xs with
    | nil => simp
    | cons x rest ih => simp [ih]
  rw [Int.cast_add, hmapInt] at hcast
  have hrootCast : ((if root = q then (1 : Int) else 0 : Int) : F) =
      if root = q then (1 : F) else 0 := by split_ifs <;> simp
  rw [hrootCast] at hcast
  convert hcast using 2
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [Int.cast_add, hmapInt]
  congr 1
  · split_ifs <;> simp
  · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    split_ifs <;> simp

/-- All circuit names emitted by `lowerPlanFunctionsOrdered` are pairwise distinct whenever
`source.chips` has distinct names and `(circuitNames plan).Nodup`. -/
private theorem lowerPlanFunctionsOrdered_nodup_names {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (hsrcNodup : (source.chips.map Chip.name).Nodup)
    (names : (circuitNames plan).Nodup) :
    ((lowerPlanFunctionsOrdered callableId plan).map CircuitInput.name).Nodup := by
  obtain ⟨_, _, hdisjSG⟩ := List.nodup_append.mp names
  let step : List String × List (CircuitInput F) → Chip F →
      List String × List (CircuitInput F) := fun acc chip =>
    let (emittedGroups, out) := acc
    match plan.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
    | some p =>
        let gname := p.checked.layout.name
        if emittedGroups.contains gname then (emittedGroups, out)
        else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
    | none =>
        (emittedGroups, out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars])
  suffices ∀ (chips : List (Chip F)) (emitted : List String) (out : List (CircuitInput F)),
      (chips.map Chip.name).Nodup →
      (∀ c ∈ chips, c ∈ source.chips) →
      (out.map CircuitInput.name).Nodup →
      (∀ x ∈ out,
        (x.name ∈ emitted ∧ x.name ∈ plan.groups.map (·.checked.layout.name)) ∨
        (x.name ∈ plan.singles.map Chip.name ∧ x.name ∉ chips.map Chip.name)) →
      ((chips.foldl step (emitted, out)).2.map CircuitInput.name).Nodup from
    this source.chips [] [] hsrcNodup (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
  intro chips
  induction chips with
  | nil => intro _ _ _ _ hnd _; exact hnd
  | cons chip rest ih =>
      intro emitted out hndC hsubC hndOut hinv
      obtain ⟨hchipNotInRest, hndRest⟩ := List.nodup_cons.mp hndC
      have hchipSrc : chip ∈ source.chips := hsubC chip List.mem_cons_self
      have hrestSub : ∀ c ∈ rest, c ∈ source.chips :=
        fun c hc => hsubC c (List.mem_cons_of_mem _ hc)
      simp only [List.foldl_cons, step]
      cases hfind : plan.groups.find? fun p =>
          p.checked.layout.members.any (·.name == chip.name) with
      | some p =>
          have hp : p ∈ plan.groups := List.mem_of_find?_eq_some hfind
          by_cases hcont : emitted.contains p.checked.layout.name = true
          · simp only [hcont, ↓reduceIte]
            apply ih emitted out hndRest hrestSub hndOut
            intro x hx
            rcases hinv x hx with hG | ⟨hS, hNot⟩
            · exact Or.inl hG
            · exact Or.inr ⟨hS, fun h => hNot (List.mem_cons_of_mem _ h)⟩
          · simp only [hcont]
            have hnotEmitted : p.checked.layout.name ∉ emitted := by
              intro h; exact hcont (List.contains_iff_mem.mpr h)
            have hnotOut : p.checked.layout.name ∉ out.map CircuitInput.name := by
              intro hmem
              obtain ⟨x, hx, hnm⟩ := List.mem_map.mp hmem
              rcases hinv x hx with ⟨hInE, _⟩ | ⟨hInS, _⟩
              · exact hnotEmitted (hnm ▸ hInE)
              · exact hdisjSG x.name hInS p.checked.layout.name
                  (List.mem_map.mpr ⟨p, hp, rfl⟩) hnm
            have hndOut' : ((out ++ [lowerGroupLayout p.checked.layout]).map CircuitInput.name).Nodup := by
              rw [List.map_append, List.map_singleton, List.nodup_append]
              refine ⟨hndOut, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              change a = p.checked.layout.name at heq
              exact hnotOut (heq ▸ ha)
            apply ih (p.checked.layout.name :: emitted) (out ++ [lowerGroupLayout p.checked.layout])
              hndRest hrestSub hndOut'
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rcases hinv x hx' with ⟨hInE, hInG⟩ | ⟨hInS, hNot⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ hInE, hInG⟩
              · exact Or.inr ⟨hInS, fun h => hNot (List.mem_cons_of_mem _ h)⟩
            · simp only [List.mem_singleton] at hx'
              subst hx'
              exact Or.inl ⟨List.mem_cons_self, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
      | none =>
          have hnotGrp : ¬ ∃ p ∈ plan.groups, chip ∈ p.sources := by
            rintro ⟨p, hp, hmemP⟩
            rw [← p.checked.certificate.sources_eq] at hmemP
            obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hmemP
            have hname : m.name = chip.name := by rw [p.checked.certificate.names m hm, hmEq]
            have hany : p.checked.layout.members.any (·.name == chip.name) = true :=
              List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hname⟩
            exact absurd (List.find?_eq_none.mp hfind p hp) (by simp [hany])
          have hchipSingle : chip ∈ plan.singles :=
            (plan.certificate.2.2 chip hchipSrc).resolve_right hnotGrp
          have hnotOut : chip.name ∉ out.map CircuitInput.name := by
            intro hmem
            obtain ⟨x, hx, hnm⟩ := List.mem_map.mp hmem
            rcases hinv x hx with ⟨_, hInG⟩ | ⟨_, hNot⟩
            · exact hdisjSG chip.name (List.mem_map.mpr ⟨chip, hchipSingle, rfl⟩)
                x.name hInG hnm.symm
            · exact hNot (hnm.symm ▸ List.mem_cons_self)
          have hndOut' :
              ((out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars]).map
                CircuitInput.name).Nodup := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hndOut, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            simp only [List.mem_singleton] at hb
            subst hb
            change a = chip.name at heq
            exact hnotOut (heq ▸ ha)
          apply ih emitted (out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars])
            hndRest hrestSub hndOut'
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · rcases hinv x hx' with hG | ⟨hInS, hNot⟩
            · exact Or.inl hG
            · exact Or.inr ⟨hInS, fun h => hNot (List.mem_cons_of_mem _ h)⟩
          · simp only [List.mem_singleton] at hx'
            subst hx'
            exact Or.inr ⟨List.mem_map.mpr ⟨chip, hchipSingle, rfl⟩, hchipNotInRest⟩

/-- Every single chip `c ∈ plan.singles` appears in `lowerPlanFunctionsOrdered` under `PlanDisjoint`. -/
private theorem mem_lowerPlanFunctionsOrdered_of_single {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (hdisj : PlanDisjoint plan) {c : Chip F} (hc : c ∈ plan.singles) :
    lowerSingleChip callableId (Activation.compile c) c.numVars ∈
      lowerPlanFunctionsOrdered callableId plan := by
  have hcSrc : c ∈ source.chips := List.mem_of_find?_eq_some (plan.certificate.1 c hc)
  have hfindNone :
      (plan.groups.find? fun p => p.checked.layout.members.any (·.name == c.name)) = none := by
    apply List.find?_eq_none.mpr
    intro p hp hany
    obtain ⟨m, hm, hmeq⟩ := List.any_eq_true.mp hany
    have hname : m.origin.name = c.name := by
      have hm1 := p.checked.certificate.names m hm
      have hm2 : m.name = c.name := beq_iff_eq.mp hmeq
      exact hm1.symm.trans hm2
    have hmoSrc : m.origin ∈ p.sources := by
      rw [← p.checked.certificate.sources_eq]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
    have hf1 := plan.certificate.2.1 p hp m.origin hmoSrc
    rw [hname, plan.certificate.1 c hc] at hf1
    have hEq : c = m.origin := Option.some.inj hf1
    exact hdisj.1 c hc p hp (hEq ▸ hmoSrc)
  let step : List String × List (CircuitInput F) → Chip F →
      List String × List (CircuitInput F) := fun acc chip =>
    let (emittedGroups, out) := acc
    match plan.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
    | some p =>
        let gname := p.checked.layout.name
        if emittedGroups.contains gname then (emittedGroups, out)
        else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
    | none =>
        (emittedGroups, out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars])
  have hmono : ∀ (chips : List (Chip F)) (acc : List String × List (CircuitInput F)) (x : CircuitInput F),
      x ∈ acc.2 → x ∈ (chips.foldl step acc).2 := by
    intro chips
    induction chips with
    | nil => intro acc x hx; exact hx
    | cons ch rest ih =>
        intro acc x hx
        simp only [List.foldl_cons, step]
        apply ih
        cases plan.groups.find? fun p => p.checked.layout.members.any (·.name == ch.name) with
        | some p => dsimp only; split_ifs <;> [exact hx; exact List.mem_append_left _ hx]
        | none => exact List.mem_append_left _ hx
  suffices ∀ (chips : List (Chip F)) (acc : List String × List (CircuitInput F)),
      c ∈ chips →
      lowerSingleChip callableId (Activation.compile c) c.numVars ∈ (chips.foldl step acc).2 from
    this source.chips ([], []) hcSrc
  intro chips
  induction chips with
  | nil => intro _ h; cases h
  | cons ch rest ih =>
      intro acc hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · apply hmono
        simp [step, hfindNone]
      · exact ih _ hrest

/-- Every group `p ∈ plan.groups` with at least one member `m ∈ p.checked.layout.members`
appears in `lowerPlanFunctionsOrdered` under `PlanDisjoint` and `(circuitNames plan).Nodup`. -/
private theorem mem_lowerPlanFunctionsOrdered_of_group {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (hdisj : PlanDisjoint plan) (names : (circuitNames plan).Nodup)
    {p : Grouping.Packed F id} (hp : p ∈ plan.groups)
    {m : Grouping.Member F} (hm : m ∈ p.checked.layout.members) :
    lowerGroupLayout p.checked.layout ∈ lowerPlanFunctionsOrdered callableId plan := by
  have hndGrp : (plan.groups.map (·.checked.layout.name)).Nodup := (List.nodup_append.mp names).2.1
  have hmoP : m.origin ∈ p.sources := by
    rw [← p.checked.certificate.sources_eq]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
  have hmoSrc : m.origin ∈ source.chips :=
    List.mem_of_find?_eq_some (plan.certificate.2.1 p hp m.origin hmoP)
  have hfindP :
      (plan.groups.find? fun q => q.checked.layout.members.any (·.name == m.origin.name)) =
        some p := by
    cases hf : plan.groups.find? fun q =>
        q.checked.layout.members.any (·.name == m.origin.name) with
    | none =>
        have hnone := List.find?_eq_none.mp hf p hp
        have hany : p.checked.layout.members.any (·.name == m.origin.name) = true :=
          List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr (p.checked.certificate.names m hm)⟩
        simp [hany] at hnone
    | some q =>
        have hq : q ∈ plan.groups := List.mem_of_find?_eq_some hf
        have hany := List.find?_some hf
        obtain ⟨m', hm', hmEq⟩ := List.any_eq_true.mp hany
        have hm'Name : m'.origin.name = m.origin.name :=
          (q.checked.certificate.names m' hm').symm.trans (beq_iff_eq.mp hmEq)
        have hm'Q : m'.origin ∈ q.sources := by
          rw [← q.checked.certificate.sources_eq]; exact List.mem_map.mpr ⟨m', hm', rfl⟩
        have hfind1 := plan.certificate.2.1 q hq m'.origin hm'Q
        rw [hm'Name, plan.certificate.2.1 p hp m.origin hmoP] at hfind1
        have hmoEq : m.origin = m'.origin := Option.some.inj hfind1
        have hqp : q = p := by
          by_contra hne
          exact hdisj.2 p hp q hq (Ne.symm hne) m.origin hmoP (hmoEq ▸ hm'Q)
        rw [hqp]
  let step : List String × List (CircuitInput F) → Chip F →
      List String × List (CircuitInput F) := fun acc chip =>
    let (emittedGroups, out) := acc
    match plan.groups.find? fun q => q.checked.layout.members.any (·.name == chip.name) with
    | some q =>
        let gname := q.checked.layout.name
        if emittedGroups.contains gname then (emittedGroups, out)
        else (gname :: emittedGroups, out ++ [lowerGroupLayout q.checked.layout])
    | none =>
        (emittedGroups, out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars])
  have hmono : ∀ (chips : List (Chip F)) (acc : List String × List (CircuitInput F)) (x : CircuitInput F),
      x ∈ acc.2 → x ∈ (chips.foldl step acc).2 := by
    intro chips
    induction chips with
    | nil => intro acc x hx; exact hx
    | cons ch rest ih =>
        intro acc x hx
        simp only [List.foldl_cons, step]
        apply ih
        cases plan.groups.find? fun q => q.checked.layout.members.any (·.name == ch.name) with
        | some q => dsimp only; split_ifs <;> [exact hx; exact List.mem_append_left _ hx]
        | none => exact List.mem_append_left _ hx
  suffices ∀ (chips : List (Chip F)) (emitted : List String) (out : List (CircuitInput F)),
      (∀ nm ∈ emitted, ∃ q ∈ plan.groups, q.checked.layout.name = nm ∧ lowerGroupLayout q.checked.layout ∈ out) →
      m.origin ∈ chips →
      lowerGroupLayout p.checked.layout ∈ (chips.foldl step (emitted, out)).2 from
    this source.chips [] [] (fun _ h => by cases h) hmoSrc
  intro chips
  induction chips with
  | nil => intro _ _ _ h; cases h
  | cons ch rest ih =>
      intro emitted out hinv hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · apply hmono
        simp only [step, hfindP]
        by_cases hcont : emitted.contains p.checked.layout.name = true
        · simp only [hcont, ↓reduceIte]
          obtain ⟨q, hq, hqName, hqIn⟩ := hinv _ (List.contains_iff_mem.mp hcont)
          have hqp : q = p := List.inj_on_of_nodup_map hndGrp hq hp hqName
          exact hqp ▸ hqIn
        · simp only [hcont]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · simp only [step]
        cases hf : plan.groups.find? fun q => q.checked.layout.members.any (·.name == ch.name) with
        | some q =>
            have hq : q ∈ plan.groups := List.mem_of_find?_eq_some hf
            by_cases hcont : emitted.contains q.checked.layout.name = true
            · simp only [hcont, ↓reduceIte]
              exact ih emitted out hinv hrest
            · simp only [hcont]
              apply ih (q.checked.layout.name :: emitted) (out ++ [lowerGroupLayout q.checked.layout]) _ hrest
              intro nm hnm
              rcases List.mem_cons.mp hnm with rfl | hnm'
              · exact ⟨q, hq, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
              · obtain ⟨q', hq', hq'Nm, hq'In⟩ := hinv nm hnm'
                exact ⟨q', hq', hq'Nm, List.mem_append_left _ hq'In⟩
        | none =>
            apply ih emitted (out ++ [lowerSingleChip callableId (Activation.compile ch) ch.numVars]) _ hrest
            intro nm hnm
            obtain ⟨q', hq', hq'Nm, hq'In⟩ := hinv nm hnm
            exact ⟨q', hq', hq'Nm, List.mem_append_left _ hq'In⟩

/-- Decompose `instLedger` on a boolean-enabled activated chip into receive, active sends
(`requirements`), and memory lookups supported strictly on `rom.entries`. -/
private theorem instLedger_eq_call_add_mem (callableId : String → Nat)
    (c : Chip F) (w : Nat → F) (mult : F) (rom : WireROM F)
    (hbool : Boolean c w)
    (hmemValid : ∀ m ∈ (Activation.compile c).memory, MemoryLookup.Valid rom w m) :
    ∃ memLed : Ledger F,
      (∀ t, memLed t ≠ 0 → ∃ e ∈ rom.entries, t = encodeRom e) ∧
      instLedger callableId (c, w, mult) =
        Finsupp.single (encode callableId ((Activation.compile c).conclusion w)) (-mult) +
        (((Activation.compile c).requirements w).map fun q =>
          Finsupp.single (encode callableId q) 1).sum + memLed := by
  let memLed : Ledger F :=
    ((Activation.compile c).memory.map fun m =>
      Finsupp.single (encodeRom (m.address.denote w, m.value.map (Circuit.ArithExpr.denote w)))
        (m.enable.denote w)).sum
  refine ⟨memLed, ?_, ?_⟩
  · intro t ht
    rw [Tiling.System.ledger_list_sum] at ht
    obtain ⟨L, hL, hLt⟩ : ∃ L ∈ ((Activation.compile c).memory.map fun m =>
        Finsupp.single (encodeRom (m.address.denote w, m.value.map (Circuit.ArithExpr.denote w)))
          (m.enable.denote w)), L t ≠ 0 := by
      by_contra hall
      apply ht
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hy
      exact Classical.byContradiction fun hne => hall ⟨L, hL, hne⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hL
    by_cases hteq : encodeRom (m.address.denote w, m.value.map (Circuit.ArithExpr.denote w)) = t
    · have henNe0 : m.enable.denote w ≠ 0 := by
        intro h0; rw [h0, Finsupp.single_zero] at hLt; exact hLt rfl
      have hen1 : m.enable.denote w = 1 := (hbool.2 m hm).resolve_left henNe0
      exact ⟨_, hmemValid m hm hen1, hteq.symm⟩
    · simp [hteq] at hLt
  · unfold instLedger
    have hconcl : c.conclusion w = (Activation.compile c).conclusion w := rfl
    rw [hconcl]
    congr 1
    congr 1
    have hsendEq : ∀ (ss : List (Send F)),
        (∀ s ∈ ss, s.enable.denote w = 0 ∨ s.enable.denote w = 1) →
        (ss.map fun s => Finsupp.single (encode callableId (s.message w)) (s.enable.denote w)).sum =
        ((ss.filterMap fun s => if s.enable.denote w = 1 then some (s.message w) else none).map
          fun q => Finsupp.single (encode callableId q) 1).sum := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
          intro hss
          have hs := hss s List.mem_cons_self
          have hrest := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
          rcases hs with h0 | h1
          · simp only [h0, zero_ne_one, ↓reduceIte, Finsupp.single_zero, zero_add, hrest]
          · simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons, hrest]
    exact hsendEq (Activation.compile c).sends hbool.1

/-- Exact trimmed row ledger of an active grouped layout row: when `g.activation.denote a = 1`
and `a m.selector = 1` for `m ∈ g.members`, the trimmed row ledger of `lowerGroup g` equals
the trimmed `instLedger` of `memberInst g m a` unconditionally (without the `0 ∨ ...` ambiguity
of `group_row`). -/
private theorem group_row_active {sources : List (Chip F)} {id : String → Except String Nat}
    (idOf : String → Nat) (idOk : ∀ x n, id x = .ok n → n = idOf x)
    (checked : Grouping.Checked sources id) {m : Grouping.Member F}
    (hm : m ∈ checked.layout.members) {a : Nat → F}
    (valid : Scalar.Circuit.Satisfies checked.layout.constraints a)
    (act : checked.layout.activation.denote a = 1) (active : a m.selector = 1) :
    Finsupp.mapDomain trimZeros ((lowerGroup checked.layout).rowLedger a) =
      Finsupp.mapDomain trimZeros (instLedger idOf (memberInst checked.layout m a)) := by
  set g := checked.layout
  have hmdPairs : ∀ xs : List (List F × F),
      Finsupp.mapDomain trimZeros (Aiur.Tiling.Grouped.pairsLedger xs) =
        (xs.map fun x => Finsupp.single (trimZeros x.1) x.2).sum := by
    intro xs
    induction xs with
    | nil => simp [Aiur.Tiling.Grouped.pairsLedger]
    | cons x rest ih =>
        simp only [Aiur.Tiling.Grouped.pairsLedger, List.map_cons, List.sum_cons,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact congrArg (Finsupp.single (trimZeros x.1) x.2 + ·) ih
  have hrangeSum : ∀ {α M : Type} [AddCommMonoid M] (xs : List α) (d : α) (f : α → M),
      ((List.range xs.length).map fun i => f (xs[i]?.getD d)).sum = (xs.map f).sum := by
    intro α M _ xs d f
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.sum_cons, ih]
  have hsumAdd : ∀ {α M : Type} [AddCommMonoid M] (xs : List α) (f g : α → M),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α M _ xs f g
    induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  have hiteRange : ∀ {M : Type} [AddCommMonoid M] {k j : Nat}, j < k → (v : M) →
      ((List.range k).map fun s => if j == s then v else 0).sum = v := by
    intro M _ k
    induction k with
    | zero => intro _ hj _; omega
    | succ k ih =>
        intro j hj v
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hjk : j = k
        · subst hjk
          have h0 : ((List.range j).map fun s => if j == s then v else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
            have hlt := List.mem_range.mp hs
            simp [beq_false_of_ne (by omega : j ≠ s)]
          rw [h0, zero_add]; simp
        · rw [ih (by omega) v]
          simp [beq_false_of_ne hjk]
  have hbuckets : ∀ {M : Type} [AddCommMonoid M] (slotMap : Array Nat) (n k : Nat),
      (∀ i < n, Grouping.slotOf slotMap i < k) → (f : Nat → M) →
      ((List.range k).map fun s => ((Grouping.bucketOf slotMap n s).map f).sum).sum =
        ((List.range n).map f).sum := by
    intro M _ slotMap n
    induction n with
    | zero =>
        intro k _ f
        simp only [Grouping.bucketOf, List.range_zero, List.filter_nil, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        rfl
    | succ n ih =>
        intro k hbound f
        have hstep : ∀ s, ((Grouping.bucketOf slotMap (n + 1) s).map f).sum =
            ((Grouping.bucketOf slotMap n s).map f).sum +
              if Grouping.slotOf slotMap n == s then f n else 0 := fun s => by
          unfold Grouping.bucketOf
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          congr 1
          by_cases h : (Grouping.slotOf slotMap n == s) = true <;> simp [h]
        simp_rw [hstep]
        rw [hsumAdd, ih k (fun i hi => hbound i (by omega)) f,
          hiteRange (hbound n (Nat.lt_succ_self n)) (f n),
          List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  obtain ⟨_, provided, required, msgs, same⟩ :=
    Aiur.Tiling.Grouped.packet_active checked m hm a valid act active
  obtain ⟨recv, reqs⟩ := Aiur.Tiling.Grouped.messages_ok idOf idOk msgs
  have sel : project m a m.origin.numVars = 1 := by
    rw [Aiur.Tiling.Grouped.project_selector checked hm]; exact active
  rw [Aiur.Tiling.Grouped.lowerGroup_rowLedger, Aiur.Tiling.Grouped.instLedger_pairs,
    hmdPairs, hmdPairs]
  simp only [Aiur.Tiling.Grouped.groupPairs, Aiur.Tiling.Grouped.instPairs, memberInst,
    List.map_cons, List.sum_cons]
  congr 1
  · rw [Aiur.Tiling.Grouped.trim_of_words same.1, recv, ← Aiur.Tiling.Bridge.receive_tuple idOf m.origin 0]
    rfl
  · have target : (Activation.compile m.origin).sends.map
          (fun s => (encode idOf (s.message (project m a)), s.enable.denote (project m a))) ++
        (Activation.compile m.origin).memory.map (fun l =>
          (encodeRom (l.address.denote (project m a),
            l.value.map (Circuit.ArithExpr.denote (project m a))), l.enable.denote (project m a))) =
        required.map fun l => (l.args.map (·.denote (project m a)), l.enable.denote (project m a)) := by
      have hmap := congrArg (List.map fun x : Scalar.Circuit.ArithExpr F × List (Scalar.Circuit.ArithExpr F) =>
        (x.2.map (·.denote (project m a)), x.1.denote (project m a))) reqs
      simp only [List.map_map, Function.comp_def, List.map_append] at hmap
      rw [hmap]
      simp only [Activation.compile, List.map_map, Function.comp_def]
      congr 1
      · apply List.map_congr_left; intro s _
        refine Prod.ext ?_ (Activation.polynomial_active _ _ _ sel)
        show encode idOf ((Activation.send m.origin.numVars s).message (project m a)) =
          (Aiur.Tiling.Bridge.sendLookup idOf s).tuple (project m a)
        rw [Aiur.Tiling.Bridge.send_tuple]; rfl
      · apply List.map_congr_left; intro l _
        refine Prod.ext ?_ (Activation.polynomial_active _ _ _ sel)
        show encodeRom (l.address.denote (project m a),
            l.value.map (Circuit.ArithExpr.denote (project m a))) =
          (Aiur.Tiling.Bridge.memoryLookup l).tuple (project m a)
        rw [Aiur.Tiling.Bridge.memory_tuple]
    rw [target, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [← hrangeSum g.sends ⟨.const 0, []⟩
          (fun s => Finsupp.single (trimZeros (s.args.map (·.denote a))) (s.enable.denote a))]
    rw [← hrangeSum required ⟨.const 0, []⟩
          (fun l => Finsupp.single (trimZeros (l.args.map (·.denote (project m a))))
            (l.enable.denote (project m a)))]
    rw [← hbuckets m.slotMap required.length g.sends.length same.2.1]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    have hs := same.2.2 s
    have hnd : (Grouping.bucketOf m.slotMap required.length s).Nodup :=
      List.Nodup.filter _ List.nodup_range
    dsimp only at hs
    generalize hB : Grouping.bucketOf m.slotMap required.length s = B at hs hnd ⊢
    change Finsupp.single (trimZeros ((g.slot s).args.map (·.denote a))) ((g.slot s).enable.denote a) =
      (B.map fun k => Finsupp.single
        (trimZeros ((Grouping.lookupAt required k).args.map (·.denote (project m a))))
        ((Grouping.lookupAt required k).enable.denote (project m a))).sum
    cases B with
    | nil =>
        dsimp only at hs
        simp [g, hs.1]
    | cons k1 rest =>
        cases rest with
        | nil =>
            dsimp only at hs
            simp only [List.map_singleton, List.sum_singleton]
            rw [show (g.slot s).enable.denote a = (Grouping.lookupAt required k1).enable.denote (project m a) from hs.1,
              Aiur.Tiling.Grouped.trim_of_words hs.2]
            rfl
        | cons k2 tail =>
            dsimp only at hs
            rcases hs with ⟨hen0, _, hall0⟩ | ⟨k, hk, hk1, hrest0, hen1, hargs⟩
            · rw [show (g.slot s).enable.denote a = 0 from hen0, Finsupp.single_zero]
              symm
              apply List.sum_eq_zero
              intro y hy
              obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hy
              rw [show (Grouping.lookupAt required k').enable.denote (project m a) = 0 from hall0 k' hk']
              exact Finsupp.single_zero _
            · rw [list_sum_eq_single_nodup hnd hk _ (fun k' hk' hne => by
                rw [show (Grouping.lookupAt required k').enable.denote (project m a) = 0 from
                  hrest0 k' hk' hne]
                exact Finsupp.single_zero _)]
              rw [show (g.slot s).enable.denote a = 1 from hen1,
                show (Grouping.lookupAt required k).enable.denote (project m a) = 1 from hk1,
                Aiur.Tiling.Grouped.trim_of_words hargs]
              rfl

/-- Constructive per-width ROM trace builder for `segmented = false` (handling both `.scalar`
and `.vectorized` `RomLayout`), satisfying all AIR constraints of `lowerKLaneRomCircuit` and
cancelling `memRes` on all entries of width `w` with addresses `< romBound`. -/
private theorem build_rom_trace_unsegmented
    (w : Nat) (romLayout : RomLayout) (logBlowup extDegree : Nat)
    (rom : WidthROM F) (romBound : Nat) (memRes : Ledger F) :
    ∃ tr : CircuitTrace F,
      CircuitAirSatisfied
        (compileRetune logBlowup extDegree (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) false)) tr ∧
      Finsupp.mapDomain trimZeros
        (circuitLedger
          (compileRetune logBlowup extDegree (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) false))
          tr) =
        ((List.range romBound).map fun (idx : Nat) =>
          match rom.entries.find? (fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)) with
          | some (_, ws) =>
              let t := encodeRom ((idx : F), Erasure.pack ws)
              Finsupp.single (trimZeros t) (-memRes (trimZeros t))
          | none => 0).sum := by
  set K := romLayoutLanes romLayout w
  have hKpos : 0 < K := romLayoutLanes_pos romLayout w
  let slotEntry : Nat → Option (List F) := fun idx =>
    (rom.entries.find? fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)).map Prod.snd
  let slotActive : Nat → F := fun idx => if idx < romBound then 1 else 0
  let slotPayload : Nat → Nat → F := fun idx k =>
    match slotEntry idx with
    | some ws => ws.getD k 0
    | none => 0
  let slotCount : Nat → F := fun idx =>
    if idx < romBound then
      match slotEntry idx with
      | some ws => memRes (trimZeros (encodeRom ((idx : F), Erasure.pack ws)))
      | none => 0
    else 0
  have hslotTuple : ∀ (idx : Nat),
      match rom.entries.find? (fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)) with
      | some (_, ws) =>
          ([((romTag : F)), (w : F), (idx : F)] ++ (List.range w).map (slotPayload idx)) =
            encodeRom ((idx : F), Erasure.pack ws)
      | none => True := by
    intro idx
    cases hf : rom.entries.find? (fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)) with
    | none => trivial
    | some e =>
        rcases e with ⟨a, ws⟩
        have hpred := List.find?_some hf
        simp only [decide_eq_true_eq] at hpred
        have hlen : ws.length = w := hpred.2
        have hpay : (List.range w).map (slotPayload idx) = ws := by
          apply List.ext_getElem
          · simp [hlen]
          · intro k hk1 hk2
            simp only [List.getElem_map, List.getElem_range, slotPayload, slotEntry, hf,
              Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2,
              Option.getD_some]
        rw [hpay]
        simp [encodeRom, Erasure.pack, hlen, romTag, Aiur.Tiling.Bridge.ROM]
  by_cases hB0 : romBound = 0
  · refine ⟨⟨0, fun _ _ => 0, fun _ _ => 0⟩, (fun _ hr => by cases hr), ?_⟩
    simp [circuitLedger, hB0]
  · have hBpos : 0 < romBound := Nat.pos_of_ne_zero hB0
    by_cases hK1 : K ≤ 1
    · -- Scalar (`K = 1`) ROM trace of height `romBound`
      let tr : CircuitTrace F :=
        { height := romBound
          mainRow := fun r col =>
            if col = 0 then slotCount r
            else if col = 1 then 1
            else if col = 2 then (r : F)
            else slotPayload r (col - 3)
          prepRow := fun _ _ => 0 }
      refine ⟨tr, ?_, ?_⟩
      · intro r hr
        rw [circuitRowSatisfied_retune_compile_iff]
        intro e he
        simp only [lowerKLaneRomCircuit, hK1, ↓reduceIte, lowerScalarRomCircuit, Bool.false_eq_true,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl | rfl) | rfl
        · simp [CircuitTrace.evalExpr, AirExpr.eval, tr]
        · simp [CircuitTrace.evalExpr, AirExpr.eval, tr]
        · simp [CircuitTrace.evalExpr, AirExpr.eval, tr]
        · simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow]
          by_cases htr : r + 1 < romBound
          · simp [tr, htr]
          · simp [tr, htr]
        · simp only [CircuitTrace.evalExpr, AirExpr.eval, tr]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp [hr0]
      · rw [circuitLedger_retune_compile_eq, Aiur.Tiling.Grouped.mapDomain_list_sum]
        change ((List.range romBound).map fun r =>
          Finsupp.mapDomain trimZeros
            (((lowerKLaneRomCircuit (F := F) w K false).lookups.map (airLookupLedger tr r)).sum)).sum = _
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have hrLt : r < romBound := List.mem_range.mp hr
        simp only [lowerKLaneRomCircuit, hK1, ↓reduceIte,
          lowerScalarRomCircuit, Bool.false_eq_true, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, airLookupLedger, Finsupp.mapDomain_single,
          AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, List.map_append, List.map_map]
        have hpay : ((List.range w).map (fun x =>
            (AirExpr.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
              (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
              (if r + 1 < tr.height then 1 else 0)) (AirExpr.main (3 + x)))) =
            (List.range w).map (slotPayload r) := by
          apply List.map_congr_left
          intro k _
          simp only [AirExpr.eval, tr]
          have h3 : 3 + k ≠ 0 ∧ 3 + k ≠ 1 ∧ 3 + k ≠ 2 := by omega
          simp [h3.2.1, h3.2.2]
        have hst := hslotTuple r
        cases hf : rom.entries.find? (fun e => decide (e.1 = (r : F) ∧ e.2.length = w)) with
        | none =>
            have hcnt0 : tr.mainRow r 0 = 0 := by
              simp only [tr, ↓reduceIte, slotCount, hrLt, slotEntry, hf, Option.map_none]
            rw [hcnt0, neg_zero, Finsupp.single_zero]
        | some e =>
            rcases e with ⟨a, ws⟩
            simp only [hf] at hst
            have hcnt : tr.mainRow r 0 = memRes (trimZeros (encodeRom ((r : F), Erasure.pack ws))) := by
              simp only [tr, ↓reduceIte, slotCount, hrLt, slotEntry, hf, Option.map_some]
            have haddr : tr.mainRow r 2 = (r : F) := by simp [tr]
            rw [hcnt, haddr]
            change Finsupp.single
              (trimZeros ([(romTag : F), (w : F), (r : F)] ++
                ((List.range w).map (fun x =>
                  (AirExpr.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                    (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                    (if r + 1 < tr.height then 1 else 0)) (AirExpr.main (3 + x))))))
              (-memRes (trimZeros (encodeRom ((r : F), Erasure.pack ws)))) = _
            rw [hpay, hst]
    · -- Vectorized (`K > 1`) ROM trace of height `H = (romBound + K - 1) / K`
      have hKgt1 : 1 < K := by omega
      let H := (romBound + K - 1) / K
      have hHpos : 0 < H := by
        dsimp only [H]
        exact Nat.div_pos (by omega) hKpos
      have hBoundLeHK : romBound ≤ H * K := by
        dsimp only [H]
        have hdiv := Nat.div_add_mod (romBound + K - 1) K
        have hmod : (romBound + K - 1) % K < K := Nat.mod_lt _ hKpos
        have hmul : K * ((romBound + K - 1) / K) = ((romBound + K - 1) / K) * K := Nat.mul_comm _ _
        omega
      let stride := w + 2
      let mainRowFn : Nat → Nat → F := fun r col =>
        if col = 0 then ((r * K : Nat) : F)
        else
          let lane := (col - 1) / stride
          let off := (col - 1) % stride
          if off = 0 then slotCount (r * K + lane)
          else if off = 1 then slotActive (r * K + lane)
          else slotPayload (r * K + lane) (off - 2)
      have hmainBase : ∀ r, mainRowFn r 0 = ((r * K : Nat) : F) := fun r => by simp [mainRowFn]
      have hstridePos : 0 < stride := by omega
      have hmainCount : ∀ r lane, mainRowFn r (vecCountCol w lane) = slotCount (r * K + lane) := by
        intro r lane
        simp only [mainRowFn, vecCountCol, stride]
        have hne0 : 1 + lane * (w + 2) ≠ 0 := by omega
        have hsub : 1 + lane * (w + 2) - 1 = lane * (w + 2) := by omega
        have hdiv : (lane * (w + 2)) / (w + 2) = lane := Nat.mul_div_cancel _ hstridePos
        have hmod : (lane * (w + 2)) % (w + 2) = 0 := Nat.mul_mod_left _ _
        simp only [hne0, ↓reduceIte, hsub, hdiv, hmod]
      have hmainActive : ∀ r lane, mainRowFn r (vecActiveCol w lane) = slotActive (r * K + lane) := by
        intro r lane
        simp only [mainRowFn, vecActiveCol, stride]
        have hne0 : 1 + lane * (w + 2) + 1 ≠ 0 := by omega
        have hsub : 1 + lane * (w + 2) + 1 - 1 = lane * (w + 2) + 1 := by omega
        have hdiv : (lane * (w + 2) + 1) / (w + 2) = lane := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hstridePos,
            Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : (lane * (w + 2) + 1) % (w + 2) = 1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hne0, ↓reduceIte, hsub, hdiv, hmod, one_ne_zero]
      have hmainPayload : ∀ r lane k, k < w →
          mainRowFn r (vecPayloadCol w lane k) = slotPayload (r * K + lane) k := by
        intro r lane k hk
        simp only [mainRowFn, vecPayloadCol, stride]
        have hne0 : 1 + lane * (w + 2) + 2 + k ≠ 0 := by omega
        have hsub : 1 + lane * (w + 2) + 2 + k - 1 = lane * (w + 2) + (2 + k) := by omega
        have hltS : 2 + k < w + 2 := by omega
        have hdiv : (lane * (w + 2) + (2 + k)) / (w + 2) = lane := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hstridePos,
            Nat.div_eq_of_lt hltS, Nat.zero_add]
        have hmod : (lane * (w + 2) + (2 + k)) % (w + 2) = 2 + k := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltS]
        have hneO0 : 2 + k ≠ 0 := by omega
        have hneO1 : 2 + k ≠ 1 := by omega
        have hkSub : 2 + k - 2 = k := by omega
        simp only [hne0, ↓reduceIte, hsub, hdiv, hmod, hneO0, hneO1, hkSub]
      let tr : CircuitTrace F := { height := H, mainRow := mainRowFn, prepRow := fun _ _ => 0 }
      refine ⟨tr, ?_, ?_⟩
      · intro r hr
        rw [circuitRowSatisfied_retune_compile_iff]
        intro e he
        simp only [lowerKLaneRomCircuit, hK1, ↓reduceIte, Bool.false_eq_true,
          List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with (((⟨lane, _, rfl | rfl⟩ | ⟨lane, hlane, rfl⟩) | (rfl | rfl)) | rfl)
        · -- `active * (active - 1) = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, hmainActive, slotActive]
          split_ifs <;> ring
        · -- `count * (1 - active) = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, hmainCount, hmainActive,
            slotCount, slotActive]
          split_ifs <;> ring
        · -- `active(lane+1) * (1 - active(lane)) = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, hmainActive, slotActive]
          by_cases h1 : r * K + (lane + 1) < romBound
          · have h0 : r * K + lane < romBound := by omega
            simp [h1, h0]
          · simp [h1]
        · -- `transition * (lastActive - 1) = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, tr, hmainActive]
          by_cases htr : r + 1 < H
          · have hlastLt : r * K + (K - 1) < romBound := by
              by_contra hge
              have hge' : romBound ≤ (r + 1) * K := by
                have : (r + 1) * K = r * K + K := by ring
                omega
              have hHle : H ≤ r + 1 := by
                dsimp only [H]
                have hle : romBound + K - 1 < (r + 2) * K := by
                  have : (r + 2) * K = (r + 1) * K + K := by ring
                  omega
                have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hle)
                omega
              omega
            simp [htr, slotActive, hlastLt]
          · simp [htr]
        · -- `transition * ((baseAddrNext - baseAddr) - K) = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, CircuitTrace.nextRow, tr, hmainBase]
          by_cases htr : r + 1 < H
          · simp only [htr, ↓reduceIte, hmainBase]
            have hmul : (((r + 1) * K : Nat) : F) = ((r * K : Nat) : F) + (K : F) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.cast_add]
            rw [hmul]
            ring
          · simp [htr]
        · -- `isFirstRow * baseAddr = 0`
          simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, hmainBase]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp [hr0]
      · rw [circuitLedger_retune_compile_eq, Aiur.Tiling.Grouped.mapDomain_list_sum]
        have hrowEq : ∀ r ∈ List.range H,
            Finsupp.mapDomain trimZeros
              (((lowerKLaneRomCircuit (F := F) w K false).lookups.map
                (airLookupLedger tr r)).sum) =
            ((List.range K).map fun lane =>
              if r * K + lane < romBound then
                match rom.entries.find? (fun e => decide (e.1 = ((r * K + lane : Nat) : F) ∧ e.2.length = w)) with
                | some (_, ws) =>
                    let t := encodeRom (((r * K + lane : Nat) : F), Erasure.pack ws)
                    Finsupp.single (trimZeros t) (-memRes (trimZeros t))
                | none => 0
              else 0).sum := by
          intro r _
          simp only [lowerKLaneRomCircuit, hK1, ↓reduceIte, Bool.false_eq_true,
            Aiur.Tiling.Grouped.mapDomain_list_sum, List.map_map]
          refine congrArg List.sum (List.map_congr_left fun lane hlane => ?_)
          have hlaneLt : lane < K := List.mem_range.mp hlane
          simp only [Function.comp_apply, airLookupLedger, Finsupp.mapDomain_single, AirLookup.pull,
            CircuitTrace.evalExpr, AirExpr.eval, tr, hmainCount, List.map_append, List.map_cons,
            List.map_map]
          have haddr :
              AirExpr.eval (mainRowFn r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = H then 1 else 0)
                (if r + 1 < H then 1 else 0)
                (if lane == 0 then AirExpr.main 0 else AirExpr.add (AirExpr.main 0) (AirExpr.const (lane : F))) =
              ((r * K + lane : Nat) : F) := by
            by_cases hl0 : lane = 0
            · subst hl0; simp [AirExpr.eval, hmainBase]
            · have hbeq : (lane == 0) = false := beq_false_of_ne hl0
              simp [hbeq, AirExpr.eval, hmainBase, Nat.cast_add]
          have hpay :
              ((List.range w).map (fun x =>
                (AirExpr.eval (mainRowFn r) (tr.nextRow r) (tr.prepRow r)
                  (if r = 0 then 1 else 0) (if r + 1 = H then 1 else 0)
                  (if r + 1 < H then 1 else 0)) (AirExpr.main (vecPayloadCol w lane x)))) =
              (List.range w).map (slotPayload (r * K + lane)) := by
            apply List.map_congr_left
            intro k hk
            simp only [AirExpr.eval, hmainPayload r lane k (List.mem_range.mp hk)]
          by_cases hlt : r * K + lane < romBound
          · simp only [hlt, ↓reduceIte]
            have hst := hslotTuple (r * K + lane)
            cases hf : rom.entries.find? (fun e => decide (e.1 = ((r * K + lane : Nat) : F) ∧ e.2.length = w)) with
            | none =>
                simp only [slotCount, hlt, ↓reduceIte, slotEntry, hf, Option.map_none,
                  neg_zero, Finsupp.single_zero]
            | some e =>
                rcases e with ⟨a, ws⟩
                simp only [hf] at hst
                have hcnt : slotCount (r * K + lane) =
                    memRes (trimZeros (encodeRom (((r * K + lane : Nat) : F), Erasure.pack ws))) := by
                  simp only [slotCount, hlt, ↓reduceIte, slotEntry, hf, Option.map_some]
                rw [hcnt, haddr]
                change Finsupp.single
                  (trimZeros ([(romTag : F), (w : F), ((r * K + lane : Nat) : F)] ++
                    ((List.range w).map (fun x =>
                      (AirExpr.eval (mainRowFn r) (tr.nextRow r) (tr.prepRow r)
                        (if r = 0 then 1 else 0) (if r + 1 = H then 1 else 0)
                        (if r + 1 < H then 1 else 0)) (AirExpr.main (vecPayloadCol w lane x))))))
                  (-memRes (trimZeros (encodeRom (((r * K + lane : Nat) : F), Erasure.pack ws)))) = _
                rw [hpay, hst]
          · simp [slotCount, hlt]
        have hstep1 :
            ((List.range H).map fun r =>
              Finsupp.mapDomain trimZeros
                (((lowerKLaneRomCircuit (F := F) w K false).lookups.map
                  (airLookupLedger tr r)).sum)).sum =
            ((List.range H).map fun r =>
              ((List.range K).map fun lane =>
                if r * K + lane < romBound then
                  match rom.entries.find? (fun e => decide (e.1 = ((r * K + lane : Nat) : F) ∧ e.2.length = w)) with
                  | some (_, ws) =>
                      let t := encodeRom (((r * K + lane : Nat) : F), Erasure.pack ws)
                      Finsupp.single (trimZeros t) (-memRes (trimZeros t))
                  | none => 0
                else 0).sum).sum :=
          congrArg List.sum (List.map_congr_left hrowEq)
        have hgrid : ∀ (M : Nat) (g : Nat → Ledger F),
            ((List.range M).map fun r => ((List.range K).map fun l => g (r * K + l)).sum).sum =
              ((List.range (M * K)).map g).sum := by
          intro M g
          induction M with
          | zero => simp
          | succ m ih =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih, Nat.succ_mul]
              have hrangeAdd : List.range (m * K + K) =
                  List.range (m * K) ++ (List.range K).map (fun l => m * K + l) := by
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.getElem_range]
                  by_cases hilt : i < m * K
                  · rw [List.getElem_append_left (by simp [hilt])]; simp
                  · rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_range, List.getElem_map, List.getElem_range]
                    omega
              rw [hrangeAdd, List.map_append, List.sum_append, List.map_map]
              rfl
        have htrunc : ∀ (N : Nat) (g : Nat → Ledger F),
            romBound ≤ N →
            ((List.range N).map fun idx => if idx < romBound then g idx else 0).sum =
              ((List.range romBound).map g).sum := by
          intro N g hle
          induction N with
          | zero =>
              have h0 : romBound = 0 := by omega
              subst h0; simp
          | succ n ih =>
              by_cases hEq : romBound = n + 1
              · subst hEq
                refine congrArg List.sum (List.map_congr_left fun idx hidx => ?_)
                simp [List.mem_range.mp hidx]
              · have hle' : romBound ≤ n := by omega
                have hnotLt : ¬ n < romBound := by omega
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                simp only [hnotLt, ↓reduceIte, add_zero]
                exact ih hle'
        let gTerm : Nat → Ledger F := fun idx =>
          match rom.entries.find? (fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)) with
          | some (_, ws) =>
              let t := encodeRom ((idx : F), Erasure.pack ws)
              Finsupp.single (trimZeros t) (-memRes (trimZeros t))
          | none => 0
        change ((List.range H).map fun r =>
          Finsupp.mapDomain trimZeros
            (((lowerKLaneRomCircuit (F := F) w K false).lookups.map
              (airLookupLedger tr r)).sum)).sum = ((List.range romBound).map gTerm).sum
        exact hstep1.trans
          ((hgrid H fun idx => if idx < romBound then gTerm idx else 0).trans
            (htrunc (H * K) gTerm hBoundLeHK))

/-- **Stage-1 Forward Completeness (`checkMemo_implies_lowerFullSystem_satisfied`):**
Constructively builds a full Multi-STARK trace family (`fnTraces ++ tblTraces ++ romTraces`)
satisfying `LoweredSystemSatisfied` over `lowerFullSystem ... false ... root 0` from any
accepted `Grouping.Plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()`, supporting BOTH
`.scalar` and `.vectorized` ROM layouts, with `totalRows fnTraces ≤ wrows.length` (and
exact equality `totalRows fnTraces = wrows.length` whenever every `w ∈ wrows` has nonzero
multiplicity, e.g., from `Plan.checkMemo_complete_unit`, or every group has nonempty `sources`). -/
theorem checkMemo_implies_lowerFullSystem_satisfied
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (tblPreps : List (Nat → Nat → F))
    (htblCover : FixedTablesCover (source := source) callableId fixedMaps logBlowup tblPreps)
    {rom : WidthROM F} {root : Circuit.Message F} {wrows : List (WeightedRow F)}
    (hromValid : rom.Valid)
    (hndRom : romWidths.Nodup)
    {bound : Nat} (small : SmallCast F bound)
    (hromWidthsLt : ∀ w ∈ romWidths, w < bound)
    (hromWidthsCover : ∀ e ∈ rom.entries, e.2.length ∈ romWidths)
    (romBound : Nat) (hromBoundLe : romBound ≤ bound)
    (hromAddrs : ∀ e ∈ rom.entries, ∃ idx < romBound, e.1 = (idx : F))
    (hcheck : plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()) :
    ∃ traces : List (CircuitTrace F),
      LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout root 0 traces ∧
      totalRows (fnTracesOf callableId plan traces) ≤ wrows.length ∧
      ((∀ w ∈ wrows, w.multiplicity ≠ 0) →
        totalRows (fnTracesOf callableId plan traces) = wrows.length) := by
  classical
  -- Unpack `Plan.checkMemo`
  have hcheckUnf := hcheck
  unfold Grouping.Plan.checkMemo at hcheckUnf
  cases hctx : source.checkContext (Erasure.rawROM rom) root with
  | error e => simp [hctx] at hcheckUnf
  | ok u =>
      cases u
      simp only [hctx] at hcheckUnf
      cases hweighM : wrows.mapM (plan.weigh (Erasure.rawROM rom)) with
      | error e => simp [hweighM] at hcheckUnf
      | ok weighed =>
          simp only [hweighM] at hcheckUnf
          by_cases hzero :
              (Balance.accumulator (fun c => decide (source.MapClaim c)) root
                (Grouping.activeRules weighed)).isZero = true
          · simp only [hzero, ↓reduceIte] at hcheckUnf
            have hsrcWF : source.WellFormed := (System.checkContext_iff.mp hctx).2.2.2
            have hsrcNodup : (source.chips.map Chip.name).Nodup := hsrcWF.1
            have hrelW : List.Forall₂ (fun w r => plan.weigh (Erasure.rawROM rom) w = .ok r)
                wrows weighed := by
              clear hcheck hcheckUnf hzero
              induction wrows generalizing weighed with
              | nil =>
                  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hweighM
                  subst hweighM; exact .nil
              | cons w rest ih =>
                  rw [List.mapM_cons] at hweighM
                  cases hw : plan.weigh (Erasure.rawROM rom) w with
                  | error err => simp [hw, bind, Except.bind] at hweighM
                  | ok r =>
                      simp only [hw, bind, Except.bind] at hweighM
                      cases hr : rest.mapM (plan.weigh (Erasure.rawROM rom)) with
                      | error err => simp [hr] at hweighM
                      | ok rs =>
                          simp only [hr, pure, Except.pure, Except.ok.injEq] at hweighM
                          subst hweighM
                          exact .cons hw (ih rs hr)
            -- Zip `wrows` with `weighed` so each row carries its exact inspected rule
            let paired : List (WeightedRow F × Option (RuleClaims (Message F) × Int)) :=
              wrows.zip weighed
            have hpairedLen : paired.length = wrows.length := by
              simp [paired, hrelW.length_eq]
            have hpairedFst : paired.map Prod.fst = wrows :=
              List.map_fst_zip (le_of_eq hrelW.length_eq)
            have hpairedSnd : paired.map Prod.snd = weighed :=
              List.map_snd_zip (le_of_eq hrelW.length_eq.symm)
            have hpairedWeigh : ∀ wr ∈ paired,
                plan.weigh (Erasure.rawROM rom) wr.1 = .ok wr.2 := by
              have hgo : ∀ {ws : List (WeightedRow F)}
                  {rs : List (Option (RuleClaims (Message F) × Int))},
                  List.Forall₂ (fun w r => plan.weigh (Erasure.rawROM rom) w = .ok r) ws rs →
                  ∀ wr ∈ ws.zip rs, plan.weigh (Erasure.rawROM rom) wr.1 = .ok wr.2 := by
                intro ws rs h
                induction h with
                | nil => intro _ hmem; cases hmem
                | cons head _ ih =>
                    intro wr hmem
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · exact head
                    · exact ih wr hmem'
              exact hgo hrelW
            set fnInps := lowerPlanFunctionsOrdered callableId plan
            have hfnNodup : (fnInps.map CircuitInput.name).Nodup :=
              lowerPlanFunctionsOrdered_nodup_names callableId plan hsrcNodup names
            -- Show every active `wr ∈ paired` has its `wr.1.row.chip` in `fnInps.map name`
            have hactiveInFn : ∀ wr ∈ paired, wr.2.isSome = true →
                wr.1.row.chip ∈ fnInps.map CircuitInput.name := by
              intro wr hwr hsome
              cases hr : wr.2 with
              | none => simp [hr] at hsome
              | some cl =>
                  have hweigh := hpairedWeigh wr hwr
                  rw [hr] at hweigh
                  obtain ⟨hinsp, _⟩ := Grouping.Plan.weigh_some hweigh
                  unfold Grouping.Plan.inspectRow at hinsp
                  cases hfs : plan.singles.find? (·.name == wr.1.row.chip) with
                  | some c =>
                      have hc : c ∈ plan.singles := List.mem_of_find?_eq_some hfs
                      have hnm : c.name = wr.1.row.chip := by simpa using List.find?_some hfs
                      exact List.mem_map.mpr ⟨lowerSingleChip callableId (Activation.compile c) c.numVars,
                        mem_lowerPlanFunctionsOrdered_of_single callableId plan hdisj hc, hnm⟩
                  | none =>
                      simp only [hfs] at hinsp
                      cases hfg : plan.groups.find? (·.checked.layout.name == wr.1.row.chip) with
                      | none => simp [hfg] at hinsp
                      | some p =>
                          simp only [hfg] at hinsp
                          have hp : p ∈ plan.groups := List.mem_of_find?_eq_some hfg
                          have hnm : p.checked.layout.name = wr.1.row.chip := by
                            simpa using List.find?_some hfg
                          obtain ⟨m, hm, _, _, _, _⟩ := Grouping.Layout.inspectRow_some hinsp
                          exact List.mem_map.mpr ⟨lowerGroupLayout p.checked.layout,
                            mem_lowerPlanFunctionsOrdered_of_group callableId plan hdisj names hp hm,
                            hnm⟩
            -- Build per-circuit trace for each `inp ∈ fnInps`
            let buildFnTrace : CircuitInput F → CircuitTrace F := fun inp =>
              let myRows := paired.filter fun wr => wr.1.row.chip == inp.name
              { height := myRows.length
                mainRow := fun r col =>
                  match myRows[r]? with
                  | none => 0
                  | some wr =>
                      if col = inp.mainWidth - 1 then (wr.1.multiplicity : F)
                      else wr.1.row.assignment col
                prepRow := fun _ _ => 0 }
            let fnTraces : List (CircuitTrace F) := fnInps.map buildFnTrace
            -- For each `inp ∈ fnInps`, verify AIR satisfaction and per-row ledger decomposition
            let ruleLedger : RuleClaims (Message F) × Int → Ledger F := fun x =>
              Finsupp.single (encode callableId x.1.1) (-(x.2 : F)) +
              (x.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum
            have hfnRowSpec : ∀ inp ∈ fnInps,
                let tr := buildFnTrace inp
                CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr ∧
                ∃ memLed : Ledger F,
                  (∀ t, memLed t ≠ 0 → ∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∧
                  Finsupp.mapDomain trimZeros (circuitLedger (compileRetune logBlowup extDegree inp) tr) =
                    Finsupp.mapDomain trimZeros
                      ((Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).map
                        ruleLedger).sum +
                    Finsupp.mapDomain trimZeros memLed := by
              intro inp hinp
              dsimp only
              set tr := buildFnTrace inp
              set myRows := paired.filter fun wr => wr.1.row.chip == inp.name
              -- Per-row lemma
              have hperRow : ∀ (r : Nat) (hr : r < myRows.length),
                  CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr r ∧
                  ∃ memR : Ledger F,
                    (∀ t, memR t ≠ 0 → ∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∧
                    Finsupp.mapDomain trimZeros (circuitRowLedger (compileRetune logBlowup extDegree inp) tr r) =
                      (match myRows[r].2 with
                       | none => 0
                       | some x => Finsupp.mapDomain trimZeros (ruleLedger x)) +
                      Finsupp.mapDomain trimZeros memR := by
                intro r hr
                set wr := myRows[r]
                have hwrMem : wr ∈ paired := (List.mem_filter.mp (List.getElem_mem hr)).1
                have hwrChip : wr.1.row.chip = inp.name :=
                  beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hr)).2
                have hweigh := hpairedWeigh wr hwrMem
                have hmainR : tr.mainRow r = fun col =>
                    if col = inp.mainWidth - 1 then (wr.1.multiplicity : F)
                    else wr.1.row.assignment col := by
                  funext col
                  simp only [tr, buildFnTrace, myRows, List.getElem?_eq_getElem hr, wr]
                rcases mem_lowerPlanFunctionsOrdered callableId plan hinp with
                  ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
                · -- Single chip `c`
                  have hnm : (lowerSingleChip callableId (Activation.compile c) c.numVars).name = c.name := rfl
                  have hwidth : (lowerSingleChip callableId (Activation.compile c) c.numVars).mainWidth - 1 =
                      c.numVars + 1 := by simp [lowerSingleChip, Activation.compile]
                  have hchipEq : wr.1.row.chip = c.name := hwrChip.trans hnm
                  have hndS : (plan.singles.map Chip.name).Nodup := (List.nodup_append.mp names).1
                  have hfindS : plan.singles.find? (·.name == wr.1.row.chip) = some c := by
                    rw [hchipEq]
                    cases hf : plan.singles.find? (·.name == c.name) with
                    | none => exact absurd (List.find?_eq_none.mp hf c hc) (by simp)
                    | some c' =>
                        have hc' := List.mem_of_find?_eq_some hf
                        have hEqNm : c'.name = c.name := by simpa using List.find?_some hf
                        rw [List.inj_on_of_nodup_map hndS hc' hc hEqNm]
                  unfold Grouping.Plan.weigh Grouping.Plan.inspectRow at hweigh
                  simp only [hfindS] at hweigh
                  cases hchk : (Activation.compile c).checkRow (Erasure.rawROM rom) wr.1.row with
                  | error err => simp [hchk] at hweigh
                  | ok claims =>
                      simp only [hchk] at hweigh
                      obtain ⟨hvalidRow, hclaimsEq⟩ := Chip.checkRow_iff.mp hchk
                      obtain ⟨formedA, hrowLen, hvalidA⟩ := hvalidRow
                      have hagree : ∀ v < c.numVars + 1, tr.mainRow r v = wr.1.row.assignment v := by
                        intro v hv
                        rw [hmainR, hwidth]
                        simp only [Nat.ne_of_lt hv, ↓reduceIte]
                      have hfinA := Chip.finiteAssignment formedA (tr.mainRow r) (Erasure.rawROM rom)
                      have hrowEq : Row.ofAssignment (Activation.compile c).name (Activation.compile c).numVars
                          (tr.mainRow r) = wr.1.row := by
                        cases hwrRow : wr.1.row with
                        | mk nm vals =>
                            simp only [hwrRow] at hchipEq hrowLen hagree
                            have hnmA : (Activation.compile c).name = c.name := rfl
                            have hnvA : (Activation.compile c).numVars = c.numVars + 1 := rfl
                            unfold Row.ofAssignment
                            rw [hnmA, ← hchipEq]
                            congr 1
                            apply List.ext_getElem
                            · simp [hnvA, hrowLen]
                            · intro k hk1 hk2
                              have hkLt : k < c.numVars + 1 := by simpa [hnvA] using hk1
                              simp only [List.getElem_ofFn, hagree k hkLt]
                              simp [Row.assignment, Scalar.Circuit.Row.assignment, hk2]
                      have hvalidMain : (Activation.compile c).ValidAssignment (Erasure.rawROM rom) (tr.mainRow r) := by
                        rw [hfinA.1, hrowEq]; exact hvalidA
                      have hconclMain : (Activation.compile c).conclusion (tr.mainRow r) =
                          (Activation.compile c).receive wr.1.row := by
                        rw [hfinA.2.1, hrowEq]
                      have hreqMain : (Activation.compile c).requirements (tr.mainRow r) =
                          (Activation.compile c).premises wr.1.row := by
                        rw [hfinA.2.2, hrowEq]
                      have hmultVal : tr.mainRow r (c.numVars + 1) = (wr.1.multiplicity : F) := by
                        rw [hmainR, hwidth]; simp
                      have hpad : (1 - tr.mainRow r c.numVars) * tr.mainRow r (c.numVars + 1) = 0 := by
                        by_cases hsel : wr.1.row.assignment c.numVars = 1
                        · rw [hagree c.numVars (Nat.lt_succ_self _), hsel, sub_self, zero_mul]
                        · simp only [hsel, ↓reduceIte] at hweigh
                          by_cases hm0 : wr.1.multiplicity = 0
                          · rw [hmultVal, hm0, Int.cast_zero, mul_zero]
                          · simp [hm0] at hweigh
                      have hholds : (Aiur.Tiling.Bridge.lower callableId c).Holds (tr.mainRow r) := by
                        intro q hq
                        rcases List.mem_append.mp hq with hq1 | hq2
                        · exact hvalidMain.1 q hq1
                        · simp only [List.mem_singleton] at hq2
                          subst hq2
                          simpa [Scalar.Circuit.ArithExpr.denote] using hpad
                      have hsatR : CircuitRowSatisfied
                          (compileRetune logBlowup extDegree
                            (lowerSingleChip callableId (Activation.compile c) c.numVars)) tr r :=
                        (lowerSingleChip_rowSatisfied_iff callableId c logBlowup extDegree tr r).mpr hholds
                      have hbool : Boolean c (tr.mainRow r) :=
                        boolean_of_checkChipEnables (enablesOk c (List.mem_append_left _ hc)) hvalidMain.1
                      refine ⟨hsatR, ?_⟩
                      by_cases hsel : wr.1.row.assignment c.numVars = 1
                      · simp only [hsel, ↓reduceIte, Except.ok.injEq] at hweigh
                        have hres : wr.2 = some (claims, wr.1.multiplicity) := hweigh.symm
                        obtain ⟨memR, hmemSupp, hinstEq⟩ :=
                          instLedger_eq_call_add_mem callableId c (tr.mainRow r)
                            (tr.mainRow r (c.numVars + 1)) (Erasure.rawROM rom) hbool hvalidMain.2
                        refine ⟨memR, hmemSupp, ?_⟩
                        rw [hres, lowerSingleChip_rowLedger_eq, Aiur.Tiling.Grouped.lower_instLedger,
                          hinstEq, Finsupp.mapDomain_add, hmultVal, hconclMain, hreqMain]
                        have hcl1 : claims.1 = (Activation.compile c).receive wr.1.row := by
                          simpa using congrArg Prod.fst hclaimsEq
                        have hcl2 : claims.2 = (Activation.compile c).premises wr.1.row := by
                          simpa using congrArg Prod.snd hclaimsEq
                        dsimp only [ruleLedger]
                        rw [hcl1, hcl2]
                      · simp only [hsel, ↓reduceIte] at hweigh
                        by_cases hm0 : wr.1.multiplicity = 0
                        · simp only [hm0, ↓reduceIte, Except.ok.injEq] at hweigh
                          have hres : wr.2 = none := hweigh.symm
                          have hsel0 : tr.mainRow r c.numVars = 0 := by
                            have hb := hvalidMain.1 (Activation.boolean c.numVars)
                              (by simp [Activation.compile])
                            have h01 : tr.mainRow r c.numVars = 0 ∨ tr.mainRow r c.numVars = 1 := by
                              simpa [Activation.boolean, Scalar.Circuit.ArithExpr.denote,
                                mul_eq_zero, sub_eq_zero] using hb
                            exact h01.resolve_right (by
                              rw [hagree c.numVars (Nat.lt_succ_self _)]; exact hsel)
                          have hled0 : circuitRowLedger
                              (compileRetune logBlowup extDegree
                                (lowerSingleChip callableId (Activation.compile c) c.numVars)) tr r = 0 :=
                            ((checkChipEnables_single_unit_weight callableId c
                              (enablesOk c (List.mem_append_left _ hc)) logBlowup extDegree tr r hsatR).2.1 hsel0).2
                          refine ⟨0, fun _ h => absurd rfl h, ?_⟩
                          rw [hres, hled0, Finsupp.mapDomain_zero, zero_add]
                        · simp [hm0] at hweigh
                · -- Group layout `g := p.checked.layout`
                  set g := p.checked.layout
                  have hnm : (lowerGroupLayout g).name = g.name := rfl
                  have hwidth : (lowerGroupLayout g).mainWidth - 1 = g.width := by
                    simp [lowerGroupLayout]
                  have hchipEq : wr.1.row.chip = g.name := hwrChip.trans hnm
                  obtain ⟨_, hndG, hdisjSG⟩ := List.nodup_append.mp names
                  have hnoS : plan.singles.find? (·.name == wr.1.row.chip) = none := by
                    apply List.find?_eq_none.mpr
                    intro c hc hsame
                    exact hdisjSG c.name (List.mem_map.mpr ⟨c, hc, rfl⟩) g.name
                      (List.mem_map.mpr ⟨p, hp, rfl⟩) ((beq_iff_eq.mp hsame).trans hchipEq)
                  have hfindG : plan.groups.find? (·.checked.layout.name == wr.1.row.chip) = some p := by
                    rw [hchipEq]
                    cases hf : plan.groups.find? (·.checked.layout.name == g.name) with
                    | none => exact absurd (List.find?_eq_none.mp hf p hp) (by simp [g])
                    | some q =>
                        have hq := List.mem_of_find?_eq_some hf
                        have hEqNm : q.checked.layout.name = g.name := by simpa using List.find?_some hf
                        rw [List.inj_on_of_nodup_map hndG hq hp hEqNm]
                  unfold Grouping.Plan.weigh Grouping.Plan.inspectRow at hweigh
                  simp only [hnoS, hfindG] at hweigh
                  have hfin := p.checked.finite
                  have hrowAssignEq : ∀ (hlenG : wr.1.row.values.length = g.width),
                      (Row.ofAssignment g.name g.width (tr.mainRow r)).assignment = wr.1.row.assignment := by
                    intro hlenG
                    funext v
                    by_cases hv : v < g.width
                    · rw [Row.ofAssignment_agree _ _ _ _ hv, hmainR, hwidth]
                      simp only [Nat.ne_of_lt hv, ↓reduceIte]
                    · simp only [Row.ofAssignment, Row.assignment, Scalar.Circuit.Row.assignment,
                        List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_none]
                      rw [List.getElem?_eq_none (hlenG ▸ Nat.le_of_not_lt hv)]
                      rfl
                  have hfnRestrict : ∀ (hlenG : wr.1.row.values.length = g.width),
                      (fun i => Scalar.Circuit.ArithExpr.denote (tr.mainRow r) (Grouping.restrict g.width i)) =
                        wr.1.row.assignment := by
                    intro hlenG
                    funext i
                    change (Grouping.restrict g.width i).denote (tr.mainRow r) = _
                    rw [Grouping.restrict_denote g.width i (tr.mainRow r) g.name, hrowAssignEq hlenG]
                  have hconMain : ∀ (hlenG : wr.1.row.values.length = g.width),
                      Scalar.Circuit.Satisfies g.constraints wr.1.row.assignment →
                      Scalar.Circuit.Satisfies g.constraints (tr.mainRow r) := by
                    intro hlenG hcon q hq
                    have hsame := (hfin.1 q hq).denote (tr.mainRow r)
                    simp only [Optimized.Polynomial.denote_subst] at hsame
                    change q.denote (fun i => Scalar.Circuit.ArithExpr.denote (tr.mainRow r)
                      (Grouping.restrict g.width i)) = q.denote (tr.mainRow r) at hsame
                    rw [hfnRestrict hlenG] at hsame
                    exact hsame.symm.trans (hcon q hq)
                  have hactMain : ∀ (hlenG : wr.1.row.values.length = g.width),
                      g.activation.denote (tr.mainRow r) = g.activation.denote wr.1.row.assignment := by
                    intro hlenG
                    have hsame := hfin.2.1.denote (tr.mainRow r)
                    simp only [Optimized.Polynomial.denote_subst] at hsame
                    change g.activation.denote (fun i => Scalar.Circuit.ArithExpr.denote (tr.mainRow r)
                      (Grouping.restrict g.width i)) = g.activation.denote (tr.mainRow r) at hsame
                    rw [hfnRestrict hlenG] at hsame
                    exact hsame.symm
                  have hmultVal : tr.mainRow r g.width = (wr.1.multiplicity : F) := by
                    rw [hmainR, hwidth]; simp
                  cases hinspG : p.checked.layout.inspectRow (Erasure.rawROM rom) wr.1.row with
                  | error err => simp [hinspG] at hweigh
                  | ok opt =>
                      simp only [hinspG] at hweigh
                      cases opt with
                      | none =>
                          by_cases hm0 : wr.1.multiplicity = 0
                          · simp only [hm0, ↓reduceIte, Except.ok.injEq] at hweigh
                            have hres : wr.2 = none := hweigh.symm
                            unfold Grouping.Layout.inspectRow at hinspG
                            by_cases hshape : wr.1.row.values.length = g.width ∧
                                Scalar.Circuit.Satisfies g.constraints wr.1.row.assignment
                            · simp only [g] at hshape
                              simp only [hshape, and_self, ↓reduceIte] at hinspG
                              by_cases hoff : g.activation.denote wr.1.row.assignment = 0
                              · have hconM := hconMain hshape.1 hshape.2
                                have hactM : g.activation.denote (tr.mainRow r) = 0 :=
                                  (hactMain hshape.1).trans hoff
                                have hmult0 : tr.mainRow r g.width = 0 := by
                                  rw [hmultVal, hm0, Int.cast_zero]
                                have hholds : (lowerGroup g).Holds (tr.mainRow r) := by
                                  intro q hq
                                  rcases List.mem_append.mp hq with hq1 | hq2
                                  · exact hconM q hq1
                                  · simp only [List.mem_singleton] at hq2
                                    subst hq2
                                    simp [Scalar.Circuit.ArithExpr.denote, hmult0]
                                have hsatR : CircuitRowSatisfied
                                    (compileRetune logBlowup extDegree (lowerGroupLayout g)) tr r :=
                                  (lowerGroupLayout_rowSatisfied_iff g logBlowup extDegree tr r).mpr hholds
                                refine ⟨hsatR, 0, fun _ h => absurd rfl h, ?_⟩
                                rw [hres, lowerGroupLayout_rowLedger_eq, Finsupp.mapDomain_zero, zero_add]
                                rcases group_row callableId idOk p.checked hholds with h0 | ⟨_, _, _, h1, _, _⟩
                                · exact h0
                                · exact absurd (hactM.symm.trans h1) zero_ne_one
                              · simp only [g] at hoff
                                simp only [hoff, ↓reduceIte] at hinspG
                                cases hfM : p.checked.layout.members.find? (fun m => decide (wr.1.row.assignment m.selector = 1)) with
                                | none => simp [hfM] at hinspG
                                | some m =>
                                    simp only [hfM] at hinspG
                                    split_ifs at hinspG
                                    simp at hinspG
                            · simp only [g] at hshape
                              simp [hshape] at hinspG
                          · simp [hm0] at hweigh
                      | some claims =>
                          simp only [Except.ok.injEq] at hweigh
                          have hres : wr.2 = some (claims, wr.1.multiplicity) := hweigh.symm
                          obtain ⟨m, hm, hlenG, hvalidRowG, hselM, hclaimsEq⟩ :=
                            Grouping.Layout.inspectRow_some hinspG
                          have hconM := hconMain hlenG hvalidRowG.1
                          have hactM : g.activation.denote (tr.mainRow r) = 1 :=
                            (hactMain hlenG).trans hvalidRowG.2.1
                          have hholds : (lowerGroup g).Holds (tr.mainRow r) := by
                            intro q hq
                            rcases List.mem_append.mp hq with hq1 | hq2
                            · exact hconM q hq1
                            · simp only [List.mem_singleton] at hq2
                              subst hq2
                              simp [Scalar.Circuit.ArithExpr.denote, hactM]
                          have hsatR : CircuitRowSatisfied
                              (compileRetune logBlowup extDegree (lowerGroupLayout g)) tr r :=
                            (lowerGroupLayout_rowSatisfied_iff g logBlowup extDegree tr r).mpr hholds
                          have hselMain : tr.mainRow r m.selector = 1 := by
                            have hlt : m.selector < g.width := (hfin.2.2 m hm).1
                            rw [hmainR, hwidth]
                            simp only [Nat.ne_of_lt hlt, ↓reduceIte]
                            exact hselM
                          -- Relate `(g.view m).denote` between `tr.mainRow r` and `wr.1.row.assignment`
                          have hviewEq : (g.view m).denote (tr.mainRow r) =
                              (g.view m).denote wr.1.row.assignment := by
                            have hsame := (hfin.2.2 m hm).2.denote (tr.mainRow r)
                            change ((g.view m).subst (Grouping.restrict g.width)).denote (tr.mainRow r) =
                              (g.view m).denote (tr.mainRow r) at hsame
                            rw [Grouping.Payload.denote_subst] at hsame
                            change (g.view m).denote (fun i => Scalar.Circuit.ArithExpr.denote (tr.mainRow r)
                              (Grouping.restrict g.width i)) = (g.view m).denote (tr.mainRow r) at hsame
                            rw [hfnRestrict hlenG] at hsame
                            exact hsame.symm
                          -- Connect `group_row_active` and `payload_project`
                          have hrowLedEq :
                              Finsupp.mapDomain trimZeros ((lowerGroup g).rowLedger (tr.mainRow r)) =
                                Finsupp.mapDomain trimZeros (instLedger callableId (memberInst g m (tr.mainRow r))) :=
                            group_row_active callableId idOk p.checked hm hconM hactM hselMain
                          have hsatOrig : Scalar.Circuit.Satisfies (Activation.compile m.origin).constraints
                              (project m (tr.mainRow r)) :=
                            Aiur.Tiling.Grouped.member_sat p.checked hm hconM hselMain
                          have hbool : Boolean m.origin (project m (tr.mainRow r)) :=
                            boolean_of_checkChipEnables
                              (enablesOk m.origin (Aiur.Tiling.Grouped.origin_allChips plan hp hm))
                              hsatOrig
                          have honProj : project m (tr.mainRow r) m.origin.numVars = 1 := by
                            rw [Aiur.Tiling.Grouped.project_selector p.checked hm]; exact hselMain
                          obtain ⟨selectors, _⟩ :=
                            Aiur.Tiling.Grouped.packet_active p.checked m hm (tr.mainRow r) hconM hactM hselMain
                          have horigCons : Scalar.Circuit.Satisfies m.origin.constraints
                              (fun v => tr.mainRow r (m.columns[v]?.getD 0)) :=
                            g.selected_origin_constraints m hm (tr.mainRow r) hconM
                              (by simpa [← (p.checked.certificate.shapes m hm).1] using hselMain)
                          have hpayload := p.checked.certificate.payload_project m hm (tr.mainRow r)
                            hconM selectors horigCons
                          have hmemAct : ∀ l ∈ (Activation.compile m.origin).memory,
                              MemoryLookup.Valid (Erasure.rawROM rom) (project m (tr.mainRow r)) l := by
                            intro l hl henab
                            obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
                            have hen0 : l0.enable.denote (project m (tr.mainRow r)) = 1 := by
                              have hactP : (Activation.memory m.origin.numVars l0).enable.denote
                                  (project m (tr.mainRow r)) =
                                  l0.enable.denote (project m (tr.mainRow r)) :=
                                Activation.polynomial_active m.origin.numVars l0.enable
                                  (project m (tr.mainRow r)) honProj
                              exact hactP.symm.trans henab
                            have hmv : ((g.view m).denote (tr.mainRow r)).MemoryValid (Erasure.rawROM rom) := by
                              rw [hviewEq]; exact hvalidRowG.2.2 m hm hselM
                            have hmvOrig := (hpayload.memoryValid_iff (Erasure.rawROM rom)).mp hmv
                            rw [Grouping.ofChip_memory] at hmvOrig
                            exact hmvOrig l0 hl0 hen0
                          obtain ⟨memR, hmemSupp, hinstEq⟩ :=
                            instLedger_eq_call_add_mem callableId m.origin (project m (tr.mainRow r))
                              (tr.mainRow r g.width) (Erasure.rawROM rom) hbool hmemAct
                          have hcl1 : claims.1 = (Activation.compile m.origin).conclusion (project m (tr.mainRow r)) := by
                            rw [hclaimsEq, ← hviewEq, hpayload.root_eq, Grouping.ofChip_root]
                            rfl
                          have hcl2 : claims.2 = (Activation.compile m.origin).requirements (project m (tr.mainRow r)) := by
                            rw [hclaimsEq, ← hviewEq, hpayload.requirements_eq, Grouping.ofChip_requirements,
                              Activation.requirements_active m.origin (project m (tr.mainRow r)) honProj]
                            rfl
                          refine ⟨hsatR, memR, hmemSupp, ?_⟩
                          rw [hres, lowerGroupLayout_rowLedger_eq, hrowLedEq]
                          dsimp only [memberInst, ruleLedger]
                          rw [hinstEq, Finsupp.mapDomain_add, hmultVal, hcl1, hcl2]
              refine ⟨fun r hr => (hperRow r hr).1, ?_⟩
              -- Aggregate per-row `memR` and trimmed ledgers across `r ∈ List.range myRows.length`
              let memFn : Nat → Ledger F := fun r =>
                if hr : r < myRows.length then Classical.choose (hperRow r hr).2 else 0
              refine ⟨((List.range myRows.length).map memFn).sum, ?_, ?_⟩
              · intro t ht
                rw [Tiling.System.ledger_list_sum] at ht
                obtain ⟨L, hL, hLt⟩ : ∃ L ∈ ((List.range myRows.length).map memFn), L t ≠ 0 := by
                  by_contra hall
                  apply ht
                  apply List.sum_eq_zero
                  intro y hy
                  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hy
                  exact Classical.byContradiction fun hne => hall ⟨L, hL, hne⟩
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                have hrLt : r < myRows.length := List.mem_range.mp hr
                simp only [memFn, hrLt, ↓reduceDIte] at hLt
                exact (Classical.choose_spec (hperRow r hrLt).2).1 t hLt
              · unfold circuitLedger
                rw [Aiur.Tiling.Grouped.mapDomain_list_sum, Aiur.Tiling.Grouped.mapDomain_list_sum]
                have hsumAdd :
                    ((List.range myRows.length).map fun r =>
                      Finsupp.mapDomain trimZeros (circuitRowLedger (compileRetune logBlowup extDegree inp) tr r)).sum =
                    ((List.range myRows.length).map fun r =>
                      if hr : r < myRows.length then
                        match myRows[r].2 with
                        | none => 0
                        | some x => Finsupp.mapDomain trimZeros (ruleLedger x)
                      else 0).sum +
                    ((List.range myRows.length).map fun r => Finsupp.mapDomain trimZeros (memFn r)).sum := by
                  have haddL : ∀ (xs : List Nat) (f g : Nat → Ledger F),
                      (xs.map fun r => f r + g r).sum = (xs.map f).sum + (xs.map g).sum := by
                    intro xs f g
                    induction xs with
                    | nil => simp
                    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; abel
                  rw [← haddL]
                  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
                  have hrLt : r < myRows.length := List.mem_range.mp hr
                  simp only [hrLt, ↓reduceDIte, memFn]
                  exact (Classical.choose_spec (hperRow r hrLt).2).2
                have htrH : tr.height = myRows.length := rfl
                rw [htrH]
                refine hsumAdd.trans ?_
                rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
                refine congrArg (· + ((List.range myRows.length).map fun r => Finsupp.mapDomain trimZeros (memFn r)).sum) ?_
                have hactiveSum : ∀ (xs : List (WeightedRow F × Option (RuleClaims (Message F) × Int))),
                    ((List.range xs.length).map fun r =>
                      if hr : r < xs.length then
                        match xs[r].2 with
                        | none => (0 : Ledger F)
                        | some x => Finsupp.mapDomain trimZeros (ruleLedger x)
                      else 0).sum =
                    ((Grouping.activeRules (xs.map Prod.snd)).map fun x =>
                      Finsupp.mapDomain trimZeros (ruleLedger x)).sum := by
                  intro xs
                  induction xs with
                  | nil => simp [Grouping.activeRules]
                  | cons x rest ih =>
                      change ((List.range (rest.length + 1)).map fun r =>
                        if hr : r < (x :: rest).length then
                          match (x :: rest)[r].2 with
                          | none => (0 : Ledger F)
                          | some cm => Finsupp.mapDomain trimZeros (ruleLedger cm)
                        else 0).sum = _
                      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
                      have htail :
                          ((List.range rest.length).map ((fun r =>
                            if hr : r < (x :: rest).length then
                              match (x :: rest)[r].2 with
                              | none => (0 : Ledger F)
                              | some cm => Finsupp.mapDomain trimZeros (ruleLedger cm)
                            else 0) ∘ Nat.succ)).sum =
                          ((Grouping.activeRules (rest.map Prod.snd)).map fun cm =>
                            Finsupp.mapDomain trimZeros (ruleLedger cm)).sum := by
                        rw [← ih]
                        refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
                        have hkLt : k < rest.length := List.mem_range.mp hk
                        simp [hkLt]
                      rw [htail]
                      simp only [List.getElem_cons_zero, List.map_cons]
                      cases hx2 : x.2 with
                      | none => simp [Grouping.activeRules_none]
                      | some cm => simp [Grouping.activeRules_some]
                exact hactiveSum myRows
            -- Partition `paired` across `fnInps` using `hfnNodup`
            have hpartPerm :
                (paired.filter (fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip) ++
                  fnInps.flatMap fun inp => paired.filter (fun wr => wr.1.row.chip == inp.name)).Perm
                  paired := by
              have haux : ∀ (ns : List String) (xs : List (WeightedRow F × Option (RuleClaims (Message F) × Int))),
                  ns.Nodup →
                  (xs.filter (fun wr => !ns.contains wr.1.row.chip) ++
                    ns.flatMap fun nm => xs.filter (fun wr => wr.1.row.chip == nm)).Perm xs := by
                intro ns
                induction ns with
                | nil =>
                    intro xs _
                    simp
                | cons n rest ih =>
                    intro xs hnd
                    obtain ⟨hnNot, hndR⟩ := List.nodup_cons.mp hnd
                    have hsplit : (xs.filter (fun wr => !(n :: rest).contains wr.1.row.chip) ++
                        xs.filter (fun wr => wr.1.row.chip == n)).Perm
                        (xs.filter (fun wr => !rest.contains wr.1.row.chip)) := by
                      clear ih hndR
                      induction xs with
                      | nil => simp
                      | cons x xs ihX =>
                          by_cases hxn : x.1.row.chip = n
                          · have hnotR : rest.contains x.1.row.chip = false :=
                              Bool.eq_false_iff.mpr fun h => hnNot (hxn ▸ List.contains_iff_mem.mp h)
                            have hmemNR : (n :: rest).contains x.1.row.chip = true :=
                              List.contains_iff_mem.mpr (by simp [hxn])
                            have hbeqT : (x.1.row.chip == n) = true := beq_iff_eq.mpr hxn
                            simp only [List.filter_cons, hmemNR, Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte, hbeqT, hnotR, Bool.not_false]
                            exact List.perm_middle.trans (List.Perm.cons x ihX)
                          · have hbeqF : (x.1.row.chip == n) = false := beq_false_of_ne hxn
                            by_cases hxr : rest.contains x.1.row.chip = true
                            · have hmemNR : (n :: rest).contains x.1.row.chip = true :=
                                List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp hxr))
                              simp only [List.filter_cons, hmemNR, Bool.not_true, Bool.false_eq_true,
                                ↓reduceIte, hbeqF, hxr]
                              exact ihX
                            · have hxrF : rest.contains x.1.row.chip = false := Bool.eq_false_iff.mpr hxr
                              have hmemNR : (n :: rest).contains x.1.row.chip = false :=
                                Bool.eq_false_iff.mpr fun h => by
                                  rcases List.mem_cons.mp (List.contains_iff_mem.mp h) with heq | hmemR
                                  · exact hxn heq
                                  · exact hxr (List.contains_iff_mem.mpr hmemR)
                              simp only [List.filter_cons, hmemNR, Bool.not_false, ↓reduceIte,
                                hbeqF, Bool.false_eq_true, hxrF, List.cons_append]
                              exact List.Perm.cons x ihX
                    simp only [List.flatMap_cons, ← List.append_assoc]
                    exact (hsplit.append_right _).trans (ih xs hndR)
              simpa only [List.flatMap_map, Function.comp_def] using haux _ paired hfnNodup
            -- Length bounds for `totalRows fnTraces`
            have hfnRowsLe : totalRows fnTraces ≤ wrows.length := by
              have hlenP := hpartPerm.length_eq
              simp only [List.length_append, List.length_flatMap] at hlenP
              have htot : totalRows fnTraces =
                  (fnInps.map fun inp => (paired.filter fun wr => wr.1.row.chip == inp.name).length).sum := by
                simp [totalRows, fnTraces, buildFnTrace, List.map_map, Function.comp_def]
              omega
            have hfnRowsEqOfNZ : (∀ w ∈ wrows, w.multiplicity ≠ 0) →
                totalRows fnTraces = wrows.length := by
              intro hnz
              have hremNil : paired.filter (fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro wr hwr
                have hwMem : wr.1 ∈ wrows := by
                  rw [← hpairedFst]; exact List.mem_map.mpr ⟨wr, hwr, rfl⟩
                have hsome : wr.2.isSome = true := by
                  cases h2 : wr.2 with
                  | some _ => rfl
                  | none =>
                      have hweigh := hpairedWeigh wr hwr
                      rw [h2] at hweigh
                      unfold Grouping.Plan.weigh at hweigh
                      cases hi : plan.inspectRow (Erasure.rawROM rom) wr.1.row with
                      | error _ => simp [hi] at hweigh
                      | ok opt =>
                          cases opt with
                          | some _ => simp [hi] at hweigh
                          | none =>
                              simp only [hi] at hweigh
                              by_cases hm0 : wr.1.multiplicity = 0
                              · exact absurd hm0 (hnz wr.1 hwMem)
                              · simp [hm0] at hweigh
                have hcont : (fnInps.map CircuitInput.name).contains wr.1.row.chip = true :=
                  List.contains_iff_mem.mpr (hactiveInFn wr hwr hsome)
                simp only [hcont, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
              have hlenP := hpartPerm.length_eq
              rw [hremNil, List.nil_append, List.length_flatMap] at hlenP
              have htot : totalRows fnTraces =
                  (fnInps.map fun inp => (paired.filter fun wr => wr.1.row.chip == inp.name).length).sum := by
                simp [totalRows, fnTraces, buildFnTrace, List.map_map, Function.comp_def]
              omega
            -- Active rules of the filtered buckets are a permutation of `Grouping.activeRules weighed`!
            have hremNone : ∀ wr ∈ paired.filter
                (fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip),
                wr.2 = none := by
              intro wr hwr
              obtain ⟨hwrP, hnotIn⟩ := List.mem_filter.mp hwr
              cases h2 : wr.2 with
              | none => rfl
              | some _ =>
                  have hin : (fnInps.map CircuitInput.name).contains wr.1.row.chip = true :=
                    List.contains_iff_mem.mpr (hactiveInFn wr hwrP (by simp [h2]))
                  simp only [hin, Bool.not_true, Bool.false_eq_true] at hnotIn
            have hactivePerm :
                (fnInps.flatMap fun inp =>
                  Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).Perm
                  (Grouping.activeRules weighed) := by
              have hflatActive : ∀ (xs : List (CircuitInput F)),
                  (xs.flatMap fun inp =>
                    Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)) =
                  Grouping.activeRules
                    ((xs.flatMap fun inp => paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd) := by
                intro xs
                induction xs with
                | nil => rfl
                | cons a as ih =>
                    simp only [List.flatMap_cons, List.map_append, ih]
                    unfold Grouping.activeRules
                    rw [List.filterMap_append]
              rw [hflatActive]
              have hremActive :
                  Grouping.activeRules
                    ((paired.filter fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip).map Prod.snd) = [] := by
                unfold Grouping.activeRules
                apply List.filterMap_eq_nil_iff.mpr
                intro o ho
                obtain ⟨wr, hwr, rfl⟩ := List.mem_map.mp ho
                exact hremNone wr hwr
              have hpermSnd :
                  ((paired.filter fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip).map Prod.snd ++
                    (fnInps.flatMap fun inp => paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd).Perm
                  weighed := by
                rw [← List.map_append, ← hpairedSnd]
                exact hpartPerm.map Prod.snd
              have hpermAct :
                  (Grouping.activeRules
                    ((paired.filter fun wr => !(fnInps.map CircuitInput.name).contains wr.1.row.chip).map Prod.snd) ++
                  Grouping.activeRules
                    ((fnInps.flatMap fun inp => paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).Perm
                  (Grouping.activeRules weighed) := by
                unfold Grouping.activeRules
                rw [← List.filterMap_append]
                exact hpermSnd.filterMap _
              rwa [hremActive, List.nil_append] at hpermAct
            -- Combine all function circuit ledgers into `callRes + memRes`
            have hfnAir : List.Forall₂ CircuitAirSatisfied
                (fnInps.map (compileRetune logBlowup extDegree)) fnTraces := by
              have hgo : ∀ (inps : List (CircuitInput F)), (∀ inp ∈ inps, inp ∈ fnInps) →
                  List.Forall₂ CircuitAirSatisfied
                    (inps.map (compileRetune logBlowup extDegree)) (inps.map buildFnTrace) := by
                intro inps
                induction inps with
                | nil => intro _; exact .nil
                | cons inp rest ih =>
                    intro hin
                    exact .cons (hfnRowSpec inp (hin inp List.mem_cons_self)).1
                      (ih fun x hx => hin x (List.mem_cons_of_mem _ hx))
              exact hgo fnInps (fun _ h => h)
            let memForInp : CircuitInput F → Ledger F := fun inp =>
              if h : inp ∈ fnInps then Classical.choose (hfnRowSpec inp h).2 else 0
            let memTotal : Ledger F := (fnInps.map memForInp).sum
            have hmemTotalSupp : ∀ t, memTotal t ≠ 0 →
                ∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e := by
              intro t ht
              rw [Tiling.System.ledger_list_sum] at ht
              obtain ⟨L, hL, hLt⟩ : ∃ L ∈ fnInps.map memForInp, L t ≠ 0 := by
                by_contra hall
                apply ht
                apply List.sum_eq_zero
                intro y hy
                obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hy
                exact Classical.byContradiction fun hne => hall ⟨L, hL, hne⟩
              obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hL
              simp only [memForInp, hinp, ↓reduceDIte] at hLt
              exact (Classical.choose_spec (hfnRowSpec inp hinp).2).1 t hLt
            let callRaw : Finsupp (Message F) F :=
              Finsupp.single root 1 +
              ((Grouping.activeRules weighed).map fun x =>
                Finsupp.single x.1.1 (-(x.2 : F)) +
                (x.1.2.map fun q => Finsupp.single q 1).sum).sum
            let callRes : Ledger F :=
              Finsupp.mapDomain (fun q => trimZeros (encode callableId q)) callRaw
            let memRes : Ledger F := Finsupp.mapDomain trimZeros memTotal
            have hfnLedTrim :
                Finsupp.mapDomain trimZeros
                  ((List.zipWith circuitLedger
                    (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                    Finsupp.single (encode callableId root) 1) =
                callRes + memRes := by
              have hzipMap : ∀ (inps : List (CircuitInput F)),
                  (∀ inp ∈ inps, inp ∈ fnInps) →
                  Finsupp.mapDomain trimZeros
                    (List.zipWith circuitLedger
                      (inps.map (compileRetune logBlowup extDegree)) (inps.map buildFnTrace)).sum =
                  (inps.map fun inp =>
                    Finsupp.mapDomain trimZeros
                      ((Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).map
                        ruleLedger).sum).sum +
                  Finsupp.mapDomain trimZeros (inps.map memForInp).sum := by
                intro inps
                induction inps with
                | nil => intro _; simp
                | cons inp rest ih =>
                    intro hin
                    have hinp := hin inp List.mem_cons_self
                    have hrest := ih (fun x hx => hin x (List.mem_cons_of_mem _ hx))
                    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                      Finsupp.mapDomain_add]
                    rw [hrest]
                    have hspec := (Classical.choose_spec (hfnRowSpec inp hinp).2).2
                    have hmemEq : memForInp inp = Classical.choose (hfnRowSpec inp hinp).2 := by
                      simp only [memForInp, hinp, ↓reduceDIte]
                    rw [hspec, hmemEq]
                    abel
              rw [Finsupp.mapDomain_add, hzipMap fnInps (fun _ h => h)]
              have hcallSum :
                  (fnInps.map fun inp =>
                    Finsupp.mapDomain trimZeros
                      ((Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).map
                        ruleLedger).sum).sum +
                  Finsupp.mapDomain trimZeros (Finsupp.single (encode callableId root) 1) =
                  callRes := by
                have hflatSum :
                    (fnInps.map fun inp =>
                      Finsupp.mapDomain trimZeros
                        ((Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).map
                          ruleLedger).sum).sum =
                    Finsupp.mapDomain trimZeros
                      (((fnInps.flatMap fun inp =>
                        Grouping.activeRules ((paired.filter fun wr => wr.1.row.chip == inp.name).map Prod.snd)).map
                          ruleLedger).sum) := by
                  clear hactivePerm
                  induction fnInps with
                  | nil => simp
                  | cons a as ih =>
                      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                        List.sum_append, Finsupp.mapDomain_add, ih]
                rw [hflatSum, (hactivePerm.map ruleLedger).sum_eq]
                dsimp only [callRes, callRaw]
                rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
                  add_comm]
                congr 1
                have hmd : ∀ (rs : List (RuleClaims (Message F) × Int)),
                    Finsupp.mapDomain trimZeros (rs.map ruleLedger).sum =
                    Finsupp.mapDomain (fun q => trimZeros (encode callableId q))
                      (rs.map fun x =>
                        Finsupp.single x.1.1 (-(x.2 : F)) +
                        (x.1.2.map fun q => Finsupp.single q 1).sum).sum := by
                  intro rs
                  induction rs with
                  | nil => simp
                  | cons r rest ih =>
                      simp only [List.map_cons, List.sum_cons, Finsupp.mapDomain_add,
                        Finsupp.mapDomain_single, ih, ruleLedger]
                      congr 1
                      congr 1
                      have hcl2 : ∀ (qs : List (Message F)),
                          Finsupp.mapDomain trimZeros
                            (qs.map fun q => Finsupp.single (encode callableId q) (1 : F)).sum =
                          Finsupp.mapDomain (fun q => trimZeros (encode callableId q))
                            (qs.map fun q => Finsupp.single q (1 : F)).sum := by
                        intro qs
                        induction qs with
                        | nil => simp
                        | cons q qs ihQ =>
                            simp only [List.map_cons, List.sum_cons, Finsupp.mapDomain_add,
                              Finsupp.mapDomain_single, ihQ]
                      exact hcl2 r.1.2
                exact hmd (Grouping.activeRules weighed)
              rw [← hcallSum]
              dsimp only [memRes, memTotal]
              abel
            -- Show `callRes` is supported only on `trimZeros (encode callableId mc)` for `mc ∈ source.mapClaims`
            have hcallResSupp : ∀ k, callRes k ≠ 0 →
                ∃ mc ∈ source.mapClaims, trimZeros (encode callableId mc) = k := by
              intro k hk
              have hmemS : k ∈ callRes.support := Finsupp.mem_support_iff.mpr hk
              obtain ⟨q, hqS, hqk⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmemS)
              have hqNe0 : callRaw q ≠ 0 := Finsupp.mem_support_iff.mp hqS
              have hstatic : source.MapClaim q := by
                by_contra hnot
                have hdyn : decide (source.MapClaim q) = false := decide_eq_false hnot
                have hqVal : callRaw q =
                    (if root = q then (1 : F) else 0) +
                    ((Grouping.activeRules weighed).map fun r =>
                      (if r.1.1 = q then -(r.2 : F) else 0) +
                      (r.1.2.map fun p => if p = q then (1 : F) else 0).sum).sum := by
                  simp only [callRaw, Finsupp.add_apply, Finsupp.single_apply, eq_comm (a := q),
                    finsupp_list_sum_apply, List.map_map]
                  congr 1
                  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
                  simp only [Function.comp_apply, Finsupp.add_apply, Finsupp.single_apply, eq_comm (a := q),
                    finsupp_list_sum_apply, List.map_map]
                  congr 1
                  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
                  simp [Finsupp.single_apply, eq_comm]
                exact hqNe0 (hqVal.trans (callLedger_zero_of_dynamic
                  (fun c => decide (source.MapClaim c)) root (Grouping.activeRules weighed) hzero q hdyn))
              exact ⟨q, hstatic, hqk⟩
            -- Build fixed-table traces `tblTraces` cancelling `callRes`
            set tblInps := lowerFixedTables (F := F) fixedMaps logBlowup
            obtain ⟨htblLen, htblVal, htblCov⟩ := htblCover
            -- Flat `Nodup` list of all `(t, r, j)` slots across non-empty tables
            let slots : List (Nat × Nat × Nat) :=
              (List.range tblInps.length).flatMap fun t =>
                if ht : t < tblInps.length then
                  (List.range tblInps[t].preprocessed.height).flatMap fun r =>
                    (List.range tblInps[t].lookups.length).map fun j => (t, r, j)
                else []
            have hslotsNodup : slots.Nodup := by
              rw [List.nodup_flatMap]
              refine ⟨fun t _ => ?_, ?_⟩
              · by_cases ht : t < tblInps.length
                · simp only [ht, ↓reduceDIte]
                  rw [List.nodup_flatMap]
                  refine ⟨fun r _ => (List.nodup_range).map (fun _ _ h => by simpa using h), ?_⟩
                  exact List.nodup_range.pairwise_of_forall_ne (fun r1 _ r2 _ hne x hx1 hx2 => by
                    obtain ⟨j1, _, rfl⟩ := List.mem_map.mp hx1
                    obtain ⟨j2, _, hEq⟩ := List.mem_map.mp hx2
                    exact hne (congrArg Prod.fst (Prod.mk.inj hEq).2).symm)
                · simp [ht]
              · exact List.nodup_range.pairwise_of_forall_ne (fun t1 _ t2 _ hne x hx1 hx2 => by
                  by_cases ht1 : t1 < tblInps.length <;> by_cases ht2 : t2 < tblInps.length
                  · simp only [ht1, ↓reduceDIte] at hx1
                    simp only [ht2, ↓reduceDIte] at hx2
                    obtain ⟨r1, _, hr1⟩ := List.mem_flatMap.mp hx1
                    obtain ⟨j1, _, rfl⟩ := List.mem_map.mp hr1
                    obtain ⟨r2, _, hr2⟩ := List.mem_flatMap.mp hx2
                    obtain ⟨j2, _, hEq⟩ := List.mem_map.mp hr2
                    exact hne (Prod.mk.inj hEq).1.symm
                  · simp [ht2] at hx2
                  · simp [ht1] at hx1
                  · simp [ht1] at hx1)
            let slotKey : Nat × Nat × Nat → List F := fun s =>
              let (t, r, j) := s
              if ht : t < tblInps.length then
                if hj : j < tblInps[t].lookups.length then
                  trimZeros (tblInps[t].lookups[j].args.map fun e =>
                    e.eval 0 0 ((tblPreps[t]'(htblLen.symm ▸ ht)) r) 0 0 0)
                else []
              else []
            have hslotsCover : ∀ k, callRes k ≠ 0 → ∃ s ∈ slots, slotKey s = k := by
              intro k hk
              obtain ⟨mc, hmc, hmcKey⟩ := hcallResSupp k hk
              obtain ⟨t, ht, hpos, r, hr, j, hj, hargs⟩ := htblCov mc hmc
              have ht' : t < tblInps.length := ht
              have hj' : j < tblInps[t].lookups.length := hj
              refine ⟨(t, r, j), ?_, ?_⟩
              · apply List.mem_flatMap.mpr
                refine ⟨t, List.mem_range.mpr ht', ?_⟩
                simp only [ht', ↓reduceDIte]
                apply List.mem_flatMap.mpr
                refine ⟨r, List.mem_range.mpr hr, ?_⟩
                exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩
              · dsimp only [slotKey]
                simp only [ht', hj', ↓reduceDIte]
                rw [hargs, hmcKey]
            let tblTraces : List (CircuitTrace F) :=
              (List.range tblInps.length).map fun t =>
                if ht : t < tblInps.length then
                  { height := tblInps[t].preprocessed.height
                    mainRow := fun r j =>
                      if slots.find? (fun s' => decide (slotKey s' = slotKey (t, r, j))) = some (t, r, j) then
                        callRes (slotKey (t, r, j))
                      else 0
                    prepRow := tblPreps[t]'(htblLen.symm ▸ ht) }
                else ⟨0, fun _ _ => 0, fun _ _ => 0⟩
            have htblTracesLen : tblTraces.length = tblInps.length := by simp [tblTraces]
            have htblAir : List.Forall₂ CircuitAirSatisfied
                (tblInps.map (compileRetune logBlowup extDegree)) tblTraces := by
              apply forall₂_of_getElem (by simp [htblTracesLen])
              intro t ht1 ht2
              have ht : t < tblInps.length := by simpa using ht1
              simp only [List.getElem_map, tblTraces, List.getElem_range, ht, ↓reduceDIte]
              intro r hr
              rw [circuitRowSatisfied_retune_compile_iff]
              have hpos : 0 < tblInps[t].preprocessed.height := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
              have hstruct := lowerFixedTables_nonempty_structure (F := F) fixedMaps logBlowup
                (List.getElem_mem ht) hpos
              intro e he
              rw [hstruct.1] at he
              cases he
            have htblFixedValid : FixedTablesValid source callableId tblInps tblTraces := by
              apply forall₂_of_getElem htblTracesLen.symm
              intro t ht1 ht2
              simp only [tblTraces, List.getElem_map, List.getElem_range, ht1, ↓reduceDIte]
              intro hpos r hr l hl
              have hstruct := lowerFixedTables_nonempty_structure (F := F) fixedMaps logBlowup
                (List.getElem_mem ht1) hpos
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
              have hevalEq : tblInps[t].lookups[j].args.map (CircuitTrace.evalExpr
                  { height := tblInps[t].preprocessed.height,
                    mainRow := fun r j =>
                      if slots.find? (fun s' => decide (slotKey s' = slotKey (t, r, j))) = some (t, r, j) then
                        callRes (slotKey (t, r, j))
                      else 0,
                    prepRow := tblPreps[t]'(htblLen.symm ▸ ht1) } r) =
                  tblInps[t].lookups[j].args.map (fun e => e.eval 0 0 ((tblPreps[t]'(htblLen.symm ▸ ht1)) r) 0 0 0) := by
                apply List.map_congr_left
                intro e he
                exact (hstruct.2 j hj).2 e he _ _ _ _ _ _ _ _ _ _ _
              rw [hevalEq]
              exact htblVal t ht1 hpos r hr _ (List.getElem_mem hj)
            have htblLedTrim :
                Finsupp.mapDomain trimZeros
                  (List.zipWith circuitLedger
                    (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum =
                -callRes := by
              have hperTbl : ∀ (t : Nat) (ht : t < tblInps.length),
                  Finsupp.mapDomain trimZeros
                    (circuitLedger (compileRetune logBlowup extDegree tblInps[t])
                      (tblTraces[t]'(htblTracesLen.symm ▸ ht))) =
                  ((List.range tblInps[t].preprocessed.height).flatMap fun r =>
                    (List.range tblInps[t].lookups.length).map fun j =>
                      Finsupp.single (slotKey (t, r, j))
                        (-(if slots.find? (fun s' => decide (slotKey s' = slotKey (t, r, j))) = some (t, r, j) then
                            callRes (slotKey (t, r, j))
                          else 0))).sum := by
                intro t ht
                simp only [tblTraces, List.getElem_map, List.getElem_range, ht, ↓reduceDIte]
                by_cases h0 : tblInps[t].preprocessed.height = 0
                · simp [circuitLedger, h0]
                · have hpos : 0 < tblInps[t].preprocessed.height := Nat.pos_of_ne_zero h0
                  have hstruct := lowerFixedTables_nonempty_structure (F := F) fixedMaps logBlowup
                    (List.getElem_mem ht) hpos
                  rw [circuitLedger_retune_compile_eq, Aiur.Tiling.Grouped.mapDomain_list_sum]
                  have hflatSum : ∀ (rs : List Nat) (f : Nat → List (Ledger F)),
                      (rs.map fun r => (f r).sum).sum = (rs.flatMap f).sum := by
                    intro rs f
                    induction rs with
                    | nil => simp
                    | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
                  rw [← hflatSum]
                  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
                  simp only [Aiur.Tiling.Grouped.mapDomain_list_sum]
                  have hidxSum : ∀ (ls : List (AirLookup F)) (g : AirLookup F → Ledger F),
                      (ls.map g).sum = ((List.range ls.length).map fun j =>
                        if hj : j < ls.length then g ls[j] else 0).sum := by
                    intro ls g
                    induction ls with
                    | nil => simp
                    | cons a as ih =>
                        change g a + (as.map g).sum =
                          ((List.range (as.length + 1)).map fun j =>
                            if hj : j < (a :: as).length then g (a :: as)[j] else 0).sum
                        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ih]
                        simp only [List.getElem_cons_zero]
                        congr 1
                        refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
                        simp [List.mem_range.mp hk]
                  rw [hidxSum]
                  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
                  have hjLt : j < tblInps[t].lookups.length := List.mem_range.mp hj
                  simp only [hjLt, ↓reduceDIte, airLookupLedger, Finsupp.mapDomain_single]
                  have hmult := (hstruct.2 j hjLt).1
                  have hargsEq : tblInps[t].lookups[j].args.map (CircuitTrace.evalExpr
                      { height := tblInps[t].preprocessed.height,
                        mainRow := fun r j =>
                          if slots.find? (fun s' => decide (slotKey s' = slotKey (t, r, j))) = some (t, r, j) then
                            callRes (slotKey (t, r, j))
                          else 0,
                        prepRow := tblPreps[t]'(htblLen.symm ▸ ht) } r) =
                      tblInps[t].lookups[j].args.map fun e =>
                        e.eval 0 0 ((tblPreps[t]'(htblLen.symm ▸ ht)) r) 0 0 0 :=
                    List.map_congr_left fun e he => (hstruct.2 j hjLt).2 e he _ _ _ _ _ _ _ _ _ _ _
                  rw [hmult, hargsEq]
                  simp only [CircuitTrace.evalExpr, AirExpr.eval, slotKey, ht, hjLt, ↓reduceDIte]
              have hzipEq :
                  Finsupp.mapDomain trimZeros
                    (List.zipWith circuitLedger
                      (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum =
                  ((List.range tblInps.length).map fun t =>
                    if ht : t < tblInps.length then
                      Finsupp.mapDomain trimZeros
                        (circuitLedger (compileRetune logBlowup extDegree tblInps[t])
                          (tblTraces[t]'(htblTracesLen.symm ▸ ht)))
                    else 0).sum := by
                rw [mapDomain_sum_list]
                refine congrArg List.sum ?_
                apply List.ext_getElem
                · simp [htblTracesLen]
                · intro t ht1 ht2
                  have ht : t < tblInps.length := by simpa using ht2
                  simp [ht]
              rw [hzipEq]
              have hflatAll :
                  ((List.range tblInps.length).map fun t =>
                    if ht : t < tblInps.length then
                      Finsupp.mapDomain trimZeros
                        (circuitLedger (compileRetune logBlowup extDegree tblInps[t])
                          (tblTraces[t]'(htblTracesLen.symm ▸ ht)))
                    else 0).sum =
                  (slots.map fun s =>
                    Finsupp.single (slotKey s)
                      (-(if slots.find? (fun s' => decide (slotKey s' = slotKey s)) = some s then
                          callRes (slotKey s)
                        else 0))).sum := by
                have hflatSum : ∀ {α : Type} (xs : List α) (f : α → List (Nat × Nat × Nat))
                    (g : Nat × Nat × Nat → Ledger F),
                    (xs.map fun x => ((f x).map g).sum).sum = ((xs.flatMap f).map g).sum := by
                  intro α xs f g
                  induction xs with
                  | nil => simp
                  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
                rw [← hflatSum]
                refine congrArg List.sum (List.map_congr_left fun t htR => ?_)
                have ht : t < tblInps.length := List.mem_range.mp htR
                simp only [ht, ↓reduceDIte]
                rw [hperTbl t ht, ← hflatSum]
                have hflatSumR : ∀ (rs : List Nat) (f : Nat → List (Ledger F)),
                    (rs.flatMap f).sum = (rs.map fun r => (f r).sum).sum := by
                  intro rs f
                  induction rs with
                  | nil => simp
                  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
                rw [hflatSumR]
                refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
                simp [List.map_map, Function.comp_def]
              rw [hflatAll]
              exact firstSlot_cancel_sum slots hslotsNodup slotKey callRes hslotsCover
            -- Build ROM traces `romTraces` cancelling `memRes`
            let romTraces : List (CircuitTrace F) :=
              romWidths.map fun w =>
                Classical.choose
                  (build_rom_trace_unsegmented w romLayout logBlowup extDegree rom romBound memRes)
            have hromTracesLen : romTraces.length = romWidths.length := by simp [romTraces]
            have hromInpsEq :
                lowerRomCircuitsWithLayout (F := F) romWidths false romLayout =
                  romWidths.map fun w => lowerKLaneRomCircuit w (romLayoutLanes romLayout w) false := by
              cases romLayout with
              | scalar =>
                  simp [lowerRomCircuitsWithLayout, lowerRomCircuits, romLayoutLanes,
                    lowerKLaneRomCircuit]
              | vectorized =>
                  simp [lowerRomCircuitsWithLayout, lowerVectorizedRomCircuits,
                    lowerVectorizedRomCircuit, romLayoutLanes]
            have hromAir : List.Forall₂ CircuitAirSatisfied
                ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                  (compileRetune logBlowup extDegree)) romTraces := by
              rw [hromInpsEq, List.map_map]
              apply forall₂_of_getElem (by simp [romTraces])
              intro i hi1 hi2
              have hi : i < romWidths.length := by simpa using hi1
              simp only [List.getElem_map, Function.comp_apply, romTraces]
              exact (Classical.choose_spec
                (build_rom_trace_unsegmented romWidths[i] romLayout logBlowup extDegree
                  rom romBound memRes)).1
            have hromLedTrim :
                Finsupp.mapDomain trimZeros
                  (List.zipWith circuitLedger
                    ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                      (compileRetune logBlowup extDegree)) romTraces).sum =
                -memRes := by
              have hperW :
                  Finsupp.mapDomain trimZeros
                    (List.zipWith circuitLedger
                      ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                        (compileRetune logBlowup extDegree)) romTraces).sum =
                  (romWidths.map fun w =>
                    ((List.range romBound).map fun (idx : Nat) =>
                      match rom.entries.find? (fun e => decide (e.1 = (idx : F) ∧ e.2.length = w)) with
                      | some (_, ws) =>
                          let t := encodeRom ((idx : F), Erasure.pack ws)
                          Finsupp.single (trimZeros t) (-memRes (trimZeros t))
                      | none => 0).sum).sum := by
                rw [hromInpsEq, List.map_map, mapDomain_sum_list]
                refine congrArg List.sum ?_
                apply List.ext_getElem
                · simp [romTraces]
                · intro i hi1 hi2
                  have hi : i < romWidths.length := by simpa using hi2
                  simp only [List.getElem_map, List.getElem_zipWith, Function.comp_apply, romTraces]
                  exact (Classical.choose_spec
                    (build_rom_trace_unsegmented romWidths[i] romLayout logBlowup extDegree
                      rom romBound memRes)).2
              rw [hperW]
              -- Flat sum over `(w, idx) ∈ romSlots`
              let romSlots : List (Nat × Nat) :=
                romWidths.flatMap fun w => (List.range romBound).map fun idx => (w, idx)
              have hromSlotsNd : romSlots.Nodup := by
                rw [List.nodup_flatMap]
                refine ⟨fun w _ => List.nodup_range.map (fun _ _ h => by simpa using h), ?_⟩
                exact hndRom.pairwise_of_forall_ne (fun w1 _ w2 _ hne x hx1 hx2 => by
                  obtain ⟨i1, _, rfl⟩ := List.mem_map.mp hx1
                  obtain ⟨i2, _, hEq⟩ := List.mem_map.mp hx2
                  exact hne (Prod.mk.inj hEq).1.symm)
              let romSlotTerm : Nat × Nat → Ledger F := fun p =>
                match rom.entries.find? (fun e => decide (e.1 = (p.2 : F) ∧ e.2.length = p.1)) with
                | some (_, ws) =>
                    let t := encodeRom ((p.2 : F), Erasure.pack ws)
                    Finsupp.single (trimZeros t) (-memRes (trimZeros t))
                | none => 0
              have hflatRom :
                  (romWidths.map fun w =>
                    ((List.range romBound).map fun idx => romSlotTerm (w, idx)).sum).sum =
                  (romSlots.map romSlotTerm).sum := by
                have hgo : ∀ (ws : List Nat),
                    (ws.map fun w => ((List.range romBound).map fun idx => romSlotTerm (w, idx)).sum).sum =
                    ((ws.flatMap fun w => (List.range romBound).map fun idx => (w, idx)).map romSlotTerm).sum := by
                  intro ws
                  induction ws with
                  | nil => simp
                  | cons w rest ih =>
                      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                        List.sum_append, List.map_map, Function.comp_def, ih]
                exact hgo romWidths
              change (romWidths.map fun w =>
                ((List.range romBound).map fun idx => romSlotTerm (w, idx)).sum).sum = _
              rw [hflatRom]
              -- Pointwise equality at every `k : List F`
              ext k
              rw [Tiling.System.ledger_list_sum, List.map_map, Finsupp.neg_apply]
              by_cases hex : ∃ e ∈ (Erasure.rawROM rom).entries, trimZeros (encodeRom e) = k
              · obtain ⟨⟨a, wv⟩, heRaw, heKey⟩ := hex
                obtain ⟨⟨a0, ws0⟩, heRom, hmk⟩ := List.mem_map.mp heRaw
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
                have hw0In : ws0.length ∈ romWidths := hromWidthsCover (a0, ws0) heRom
                obtain ⟨idx0, hidx0Lt, haddr0⟩ := hromAddrs (a0, ws0) heRom
                subst haddr0
                have hslot0In : (ws0.length, idx0) ∈ romSlots :=
                  List.mem_flatMap.mpr ⟨ws0.length, hw0In,
                    List.mem_map.mpr ⟨idx0, List.mem_range.mpr hidx0Lt, rfl⟩⟩
                have hfind0 : ∃ ws1,
                    rom.entries.find? (fun e => decide (e.1 = (idx0 : F) ∧ e.2.length = ws0.length)) =
                      some ((idx0 : F), ws1) ∧ ws1 = ws0 := by
                  cases hf : rom.entries.find? (fun e => decide (e.1 = (idx0 : F) ∧ e.2.length = ws0.length)) with
                  | none =>
                      have := List.find?_eq_none.mp hf (idx0, ws0) heRom
                      simp at this
                  | some e1 =>
                      have he1In := List.mem_of_find?_eq_some hf
                      have he1P := List.find?_some hf
                      simp only [decide_eq_true_eq] at he1P
                      rcases e1 with ⟨a1, ws1⟩
                      dsimp only at he1P
                      have ha1 : a1 = (idx0 : F) := he1P.1
                      subst ha1
                      exact ⟨ws1, rfl, hromValid ((idx0 : F), ws1) he1In ((idx0 : F), ws0) heRom rfl he1P.2⟩
                obtain ⟨ws1, hf0, hwsEq⟩ := hfind0
                subst hwsEq
                have hsumEq := list_sum_eq_single_nodup hromSlotsNd hslot0In
                  (fun p => romSlotTerm p k)
                  (fun p hp hne => by
                    obtain ⟨w', hw', hidx'M⟩ := List.mem_flatMap.mp hp
                    obtain ⟨idx', hidx'R, hpEq⟩ := List.mem_map.mp hidx'M
                    have hidx'Lt : idx' < romBound := List.mem_range.mp hidx'R
                    subst hpEq
                    dsimp only [romSlotTerm]
                    cases hf' : rom.entries.find? (fun e => decide (e.1 = (idx' : F) ∧ e.2.length = w')) with
                    | none => rfl
                    | some e' =>
                        rcases e' with ⟨a', ws'⟩
                        have he'P := List.find?_some hf'
                        simp only [decide_eq_true_eq] at he'P
                        have hlen' : ws'.length = w' := he'P.2
                        have hkeyNe : trimZeros (encodeRom ((idx' : F), Erasure.pack ws')) ≠ k := by
                          intro hEq
                          have htrimEq := hEq.trans heKey.symm
                          have hg1 := trimZeros_eq_iff.mp htrimEq 1
                          have hg2 := trimZeros_eq_iff.mp htrimEq 2
                          simp only [encodeRom, Erasure.pack, List.getD_cons_succ, List.getD_cons_zero] at hg1 hg2
                          rw [hlen'] at hg1
                          have hwEq : w' = ws1.length :=
                            small.inj (hromWidthsLt w' hw') (hromWidthsLt ws1.length hw0In) hg1
                          have hiEq : idx' = idx0 :=
                            small.inj (Nat.lt_of_lt_of_le hidx'Lt hromBoundLe)
                              (Nat.lt_of_lt_of_le hidx0Lt hromBoundLe) hg2
                          exact hne (Prod.ext hwEq hiEq)
                        simp [hkeyNe])
                simpa only [Function.comp_def, romSlotTerm, hf0, heKey, Finsupp.single_apply,
                  ↓reduceIte] using hsumEq
              · -- `k` is not the trimmed `encodeRom` of any ROM entry, so `memRes k = 0` and all terms vanish
                have hmem0 : memRes k = 0 := by
                  by_contra hne
                  have hkS : k ∈ memRes.support := Finsupp.mem_support_iff.mpr hne
                  obtain ⟨u, huS, huk⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hkS)
                  obtain ⟨e, he, rfl⟩ := hmemTotalSupp u (Finsupp.mem_support_iff.mp huS)
                  exact hex ⟨e, he, huk⟩
                rw [hmem0, neg_zero]
                apply List.sum_eq_zero
                intro y hy
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
                simp only [Function.comp_apply, romSlotTerm]
                cases hf' : rom.entries.find? (fun e => decide (e.1 = (p.2 : F) ∧ e.2.length = p.1)) with
                | none => rfl
                | some e' =>
                    rcases e' with ⟨a', ws'⟩
                    have he'In := List.mem_of_find?_eq_some hf'
                    have he'P := List.find?_some hf'
                    simp only [decide_eq_true_eq] at he'P
                    have heRaw : ((p.2 : F), Erasure.pack ws') ∈ (Erasure.rawROM rom).entries := by
                      rw [← he'P.1]
                      exact List.mem_map.mpr ⟨(a', ws'), he'In, rfl⟩
                    have hkeyNe : trimZeros (encodeRom ((p.2 : F), Erasure.pack ws')) ≠ k :=
                      fun hEq => hex ⟨_, heRaw, hEq⟩
                    simp [hkeyNe]
            -- Assemble `traces := fnTraces ++ tblTraces ++ romTraces`
            let traces := fnTraces ++ tblTraces ++ romTraces
            have hfnTracesLen : fnTraces.length = fnInps.length := by simp [fnTraces]
            have hfnSlice : fnTracesOf callableId plan traces = fnTraces := by
              unfold fnTracesOf
              dsimp only [traces]
              rw [List.append_assoc, List.take_left' hfnTracesLen]
            have htblSlice : tblTracesOf callableId plan fixedMaps logBlowup traces = tblTraces := by
              unfold tblTracesOf
              dsimp only [traces]
              rw [List.append_assoc, List.drop_left' hfnTracesLen,
                List.take_left' htblTracesLen]
            have hromSlice : romTracesOf callableId plan fixedMaps logBlowup traces = romTraces := by
              unfold romTracesOf
              dsimp only [traces]
              rw [List.drop_left' (by simp [hfnTracesLen, htblTracesLen, fnInps, tblInps])]
            have hsysEq : lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
                  extDegree romLayout =
                (fnInps.map (compileRetune logBlowup extDegree)) ++
                (tblInps.map (compileRetune logBlowup extDegree)) ++
                ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                  (compileRetune logBlowup extDegree)) :=
              (lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup false
                extDegree romLayout).trans (by rw [List.map_append, List.map_append])
            have hallAir : List.Forall₂ CircuitAirSatisfied
                (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
                  extDegree romLayout) traces := by
              rw [hsysEq]
              exact forall₂_append_pair (forall₂_append_pair hfnAir htblAir) hromAir
            have hbalAll : Finsupp.mapDomain trimZeros
                ((List.zipWith circuitLedger
                  (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
                    extDegree romLayout) traces).sum +
                  Finsupp.single (encode callableId root) 1 + 0) = 0 := by
              rw [add_zero, hsysEq]
              have hlen1 : (fnTraces ++ tblTraces).length =
                  ((fnInps.map (compileRetune logBlowup extDegree)) ++
                   (tblInps.map (compileRetune logBlowup extDegree))).length := by
                simp [hfnTracesLen, htblTracesLen]
              have hlen2 : (fnTraces ++ tblTraces ++ romTraces).length =
                  (((fnInps.map (compileRetune logBlowup extDegree)) ++
                    (tblInps.map (compileRetune logBlowup extDegree))) ++
                   ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                     (compileRetune logBlowup extDegree))).length := by
                simp [hfnTracesLen, htblTracesLen, hromTracesLen, hromInpsEq]
              have hzip1 :
                  List.zipWith circuitLedger
                    (((fnInps.map (compileRetune logBlowup extDegree)) ++
                      (tblInps.map (compileRetune logBlowup extDegree))) ++
                     ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                       (compileRetune logBlowup extDegree)))
                    traces =
                  List.zipWith circuitLedger
                    (fnInps.map (compileRetune logBlowup extDegree)) fnTraces ++
                  List.zipWith circuitLedger
                    (tblInps.map (compileRetune logBlowup extDegree)) tblTraces ++
                  List.zipWith circuitLedger
                    ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                      (compileRetune logBlowup extDegree)) romTraces := by
                rw [zipWith_append_left_split circuitLedger hlen2,
                  List.take_left' hlen1, List.drop_left' hlen1,
                  zipWith_append_left_split circuitLedger hlen1,
                  List.take_left' (by simp [hfnTracesLen]),
                  List.drop_left' (by simp [hfnTracesLen])]
              rw [hzip1, List.sum_append, List.sum_append]
              have hrearr :
                  ((List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                    (List.zipWith circuitLedger (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum +
                    (List.zipWith circuitLedger
                      ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                        (compileRetune logBlowup extDegree)) romTraces).sum) +
                  Finsupp.single (encode callableId root) 1 =
                  ((List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                    Finsupp.single (encode callableId root) 1) +
                  (List.zipWith circuitLedger (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum +
                  (List.zipWith circuitLedger
                    ((lowerRomCircuitsWithLayout (F := F) romWidths false romLayout).map
                      (compileRetune logBlowup extDegree)) romTraces).sum := by abel
              rw [hrearr, Finsupp.mapDomain_add, Finsupp.mapDomain_add, hfnLedTrim, htblLedTrim, hromLedTrim]
              abel
            refine ⟨traces, ⟨hallAir, ?_, enablesOk, fun _ h => absurd rfl h, hbalAll⟩, ?_, ?_⟩
            · rw [htblSlice]; exact htblFixedValid
            · rw [hfnSlice]; exact hfnRowsLe
            · rw [hfnSlice]; exact hfnRowsEqOfNZ
          · simp [hzero] at hcheckUnf

end Stage1Completeness

/-! ### Part 5C: End-to-End Square 7 Forward Completeness Headlines (`S7-03` Full Closure) -/

section EndToEndForwardCompleteness

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Every entry of `WidthROM.ofHeapEncode heap encode enums` has address `encode idx` for some
`idx < heap.length`. -/
private theorem widthROM_ofHeapEncode_addr (heap : Heap F) (encode : Nat → F)
    (enums : Declarations) {e : F × List F}
    (he : e ∈ (WidthROM.ofHeapEncode heap encode enums).entries) :
    ∃ idx < heap.length, e.1 = encode idx := by
  obtain ⟨⟨a, w⟩, hw, rfl⟩ := List.mem_map.mp he
  obtain ⟨cell, hcell, hfm⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcell
  dsimp only at hfm
  cases hEnc : (heap[i].mapAddress encode).encode enums with
  | none =>
      rw [hEnc] at hfm
      cases hfm
  | some w' =>
      rw [hEnc] at hfm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfm
      exact ⟨i.val, i.isLt, hfm.1.symm⟩

/-- Every entry chip name of `compiled` is outside `cfg.names` under `Depth.LiftFacts`. -/
private theorem entry_outside_cfg_names {src : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized src entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg physical.system)
    {name : String} (hentry : name ∈ compiled.artifact.entries)
    {origChip : Chip F} (hfound : compiled.artifact.system.findChip? name = some origChip) :
    name ∉ cfg.names := by
  have herased : (Erasure.system compiled.artifact.system).findChip? name =
      some (Erasure.chip compiled.artifact.system origChip) := by
    simp [hfound]
  have hfixed : Dedup.rename physical.merged.representatives name = name := by
    have h := congrArg Message.channel
      (physical.merged.certificate.entry_fixed (root := ⟨name, [], ⟨.tuple [], []⟩⟩) hentry)
    simpa [Message.rename] using h
  have hphys : physical.system.findChip? name =
      some ((Erasure.chip compiled.artifact.system origChip).rename
        (Dedup.rename physical.merged.representatives)) := by
    have h := physical.merged.certificate.lookup name
    rw [hfixed, herased] at h
    simpa [Physical.Prepared.system] using h
  have hmem := List.mem_of_find?_eq_some hphys
  have hname : ((Erasure.chip compiled.artifact.system origChip).rename
      (Dedup.rename physical.merged.representatives)).name = name :=
    System.findChip_name hphys
  rw [← hname]
  exact facts.chipName _ hmem

/-- **End-to-End Square 7 Forward Completeness (`modulesArtifact_depth_grouped_multistark_complete_exact`):**
ZERO `ptrEqFree` restriction! Composes:
1. Square 6's `ModulesArtifact.physical_heap_complete_exact` (`Modules.Prepared.ExactEvalFn` →
   physical `Circuit.Derives` over `WidthROM.ofHeapEncode`),
2. Wave 1's `Depth.derives_complete_of_depthCertified` + `Physical.Prepared.depth_checkContext`
   (physical `Circuit.Derives` → `Depth.system cfg physical.system` derivation),
3. Wave 1's `Grouping.Plan.checkMemo_complete_unit` (depth derivation → accepted unit-weight
   `Grouping.Plan.checkMemo`),
4. Section 5's `checkMemo_implies_lowerFullSystem_satisfied` (`checkMemo` → Stage-1
   `LoweredSystemSatisfied` traces over `lowerFullSystem`, both `.scalar` and `.vectorized` ROM),
5. Section 5's `loweredSystemSatisfied_implies_stage2` (for EVERY extension field `K`,
   embedding `embed : F →+* K`, and verifier challenges `(β, γ)` with nonzero denominators,
   Stage-2 grouped LogUp accumulators satisfying `CircuitStage2Satisfied` and global closure). -/
theorem modulesArtifact_depth_grouped_multistark_complete_exact
    {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (tblPreps : List (Nat → Nat → F))
    (htblCover : FixedTablesCover (source := Depth.system cfg physical.system)
      callableId fixedMaps logBlowup tblPreps)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    {bound : Nat} (small : SmallCast F bound) (hheapCap : heap.length ≤ bound)
    (hndRom : romWidths.Nodup)
    (hromWidthsLt : ∀ w ∈ romWidths, w < bound)
    (hromWidthsCover : ∀ e ∈ (WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
      compiled.specialized.program.enums).entries, e.2.length ∈ romWidths)
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums)))
    (hdepthCap : ∀ {entry} (_ : prepared.find? name = some entry)
      {wires : List (WireValue F)} {output : WireValue F},
      DecodesValues compiled.circuit.system.enums wires (entryValues args) →
      output.decode compiled.circuit.system.enums =
        some (value.mapAddress (fun i : Nat => (i : F))) →
      Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums
      Circuit.Derives physical.system (Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
      ∃ t : Circuit.Derivation physical.system (Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
        Depth.maxSccHeight cfg t ≤ 2 ^ cfg.bits) :
    ∃ entry, prepared.find? name = some entry ∧
      let wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F)) compiled.specialized.program.enums
      ∃ wires output liftedRoot traces,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress (fun i : Nat => (i : F))) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase cfg liftedRoot =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        liftedRoot.channel ∉ cfg.names ∧
        LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout liftedRoot 0 traces ∧
        HeapCells
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          (fun i : Nat => (i : F)) heap ∧
        Represents
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress (fun i : Nat => (i : F))) ∧
        (∀ {K : Type} [Field K] (embed : F →+* K) (β γ : K),
          let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout
          (hlen : traces.length = circuits.length) →
          (∀ (i : Nat) (hi : i < circuits.length),
            let tr := traces[i]'(hlen ▸ hi)
            ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
              (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
          ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
            (∀ (i : Nat) (hi : i < circuits.length),
              CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
                (acc i) (accInitial i) (accFinal i)) ∧
            ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
              (fingerprint β γ ((encode callableId liftedRoot).map embed))⁻¹ = 0) := by
  have hdistinct : ∀ i j, i < heap.length → j < heap.length → (i : F) = (j : F) → i = j :=
    fun i j hi hj heq =>
      small.inj (Nat.lt_of_lt_of_le hi hheapCap) (Nat.lt_of_lt_of_le hj hheapCap) heq
  obtain ⟨entry, selected, wires, output, hdec, hout, hwromValid, hsigned, hderPhys, hcells, hrep⟩ :=
    compiled.physical_heap_complete_exact physical evaluated (fun i : Nat => (i : F)) hdistinct
  obtain ⟨certified, _, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hentryMem : entry.resolved.name ∈ prepared.entries :=
    Modules.Prepared.entry_mem selected
  obtain ⟨origChip, hfound⟩ :=
    Option.isSome_iff_exists.mp (compiled.circuit.valid.entry_chip hentryMem)
  have hentryArt : entry.resolved.name ∈ compiled.circuit.artifact.entries := by
    simpa only [compiled.circuit.valid.entries_eq] using hentryMem
  have hnotCfg : entry.resolved.name ∉ cfg.names :=
    entry_outside_cfg_names compiled.circuit physical hfacts hentryArt hfound
  set wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F)) compiled.specialized.program.enums
  obtain ⟨tree, hbudget⟩ := hdepthCap selected hdec hout hsigned hderPhys
  have hexact := Depth.exactSlotsBalanced_of_exactExclusive hfacts hexcl tree
  have hderDepth := Depth.derives_complete_of_depthCertified certified tree hbudget hexact
  set d := Depth.sccHeight cfg tree
  set liftedRoot :=
    Depth.liftMessage cfg d
      (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
  have hctx := physical.depth_checkContext hfacts (root := ⟨entry.resolved.name, wires, output⟩)
    hwromValid hfound d
  obtain ⟨liftedTree⟩ := hderDepth
  obtain ⟨wrows, _, _, hcheck⟩ := plan.checkMemo_complete_unit activated names hctx liftedTree
  obtain ⟨traces, hsat, _, _⟩ :=
    checkMemo_implies_lowerFullSystem_satisfied callableId idOk plan names hdisj
      enablesOk fixedMaps romWidths logBlowup extDegree romLayout tblPreps htblCover
      hwromValid hndRom small hromWidthsLt hromWidthsCover heap.length hheapCap
      (fun e he => widthROM_ofHeapEncode_addr heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums he) hcheck
  refine ⟨entry, selected, wires, output, liftedRoot, traces,
    hdec, hout, hwromValid, hsigned, Depth.erase_liftMessage cfg d _, ?_, hsat, hcells, hrep, ?_⟩
  · simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg
  · intro K _ embed β γ circuits hlen hden
    obtain ⟨acc, accInitial, accFinal, hstage2, hclose⟩ :=
      trimmed_balance_implies_stage2 embed β γ circuits traces (encode callableId liftedRoot) 0
        hlen hsat.logupBalanced hden
    exact ⟨acc, accInitial, accFinal, hstage2, by simpa [ledgerLogUpSum_zero] using hclose⟩

/-- **Unbounded No-Gap Square 7 Forward Completeness (`modulesArtifact_depth_grouped_multistark_complete_exact_noGap`):**
Same end-to-end exact completeness from `Modules.Prepared.ExactEvalFn` all the way through
Stage-1 `LoweredSystemSatisfied` and Stage-2 `CircuitStage2Satisfied`, with ZERO depth-budget
hypothesis (`hdepthCap`) whenever `Depth.NoGapSlots cfg physical.system` holds. -/
theorem modulesArtifact_depth_grouped_multistark_complete_exact_noGap
    {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    (hnoGap : Depth.NoGapSlots cfg physical.system)
    (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (tblPreps : List (Nat → Nat → F))
    (htblCover : FixedTablesCover (source := Depth.system cfg physical.system)
      callableId fixedMaps logBlowup tblPreps)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    {bound : Nat} (small : SmallCast F bound) (hheapCap : heap.length ≤ bound)
    (hndRom : romWidths.Nodup)
    (hromWidthsLt : ∀ w ∈ romWidths, w < bound)
    (hromWidthsCover : ∀ e ∈ (WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
      compiled.specialized.program.enums).entries, e.2.length ∈ romWidths)
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums))) :
    ∃ entry, prepared.find? name = some entry ∧
      let wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F)) compiled.specialized.program.enums
      ∃ wires output liftedRoot traces,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress (fun i : Nat => (i : F))) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase cfg liftedRoot =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        liftedRoot.channel ∉ cfg.names ∧
        LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout liftedRoot 0 traces ∧
        HeapCells
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          (fun i : Nat => (i : F)) heap ∧
        Represents
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress (fun i : Nat => (i : F))) ∧
        (∀ {K : Type} [Field K] (embed : F →+* K) (β γ : K),
          let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout
          (hlen : traces.length = circuits.length) →
          (∀ (i : Nat) (hi : i < circuits.length),
            let tr := traces[i]'(hlen ▸ hi)
            ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
              (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
          ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
            (∀ (i : Nat) (hi : i < circuits.length),
              CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
                (acc i) (accInitial i) (accFinal i)) ∧
            ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
              (fingerprint β γ ((encode callableId liftedRoot).map embed))⁻¹ = 0) := by
  have hdistinct : ∀ i j, i < heap.length → j < heap.length → (i : F) = (j : F) → i = j :=
    fun i j hi hj heq =>
      small.inj (Nat.lt_of_lt_of_le hi hheapCap) (Nat.lt_of_lt_of_le hj hheapCap) heq
  obtain ⟨entry, selected, wires, output, hdec, hout, hwromValid, hsigned, hderPhys, hcells, hrep⟩ :=
    compiled.physical_heap_complete_exact physical evaluated (fun i : Nat => (i : F)) hdistinct
  obtain ⟨certified, _, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hentryMem : entry.resolved.name ∈ prepared.entries :=
    Modules.Prepared.entry_mem selected
  obtain ⟨origChip, hfound⟩ :=
    Option.isSome_iff_exists.mp (compiled.circuit.valid.entry_chip hentryMem)
  have hentryArt : entry.resolved.name ∈ compiled.circuit.artifact.entries := by
    simpa only [compiled.circuit.valid.entries_eq] using hentryMem
  have hnotCfg : entry.resolved.name ∉ cfg.names :=
    entry_outside_cfg_names compiled.circuit physical hfacts hentryArt hfound
  set wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F)) compiled.specialized.program.enums
  obtain ⟨d, hderDepth⟩ := Depth.derives_complete_of_noGap hfacts hnoGap hexcl hderPhys
  set liftedRoot :=
    Depth.liftMessage cfg d
      (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
  have hctx := physical.depth_checkContext hfacts (root := ⟨entry.resolved.name, wires, output⟩)
    hwromValid hfound d
  obtain ⟨liftedTree⟩ := hderDepth
  obtain ⟨wrows, _, _, hcheck⟩ := plan.checkMemo_complete_unit activated names hctx liftedTree
  obtain ⟨traces, hsat, _, _⟩ :=
    checkMemo_implies_lowerFullSystem_satisfied callableId idOk plan names hdisj
      enablesOk fixedMaps romWidths logBlowup extDegree romLayout tblPreps htblCover
      hwromValid hndRom small hromWidthsLt hromWidthsCover heap.length hheapCap
      (fun e he => widthROM_ofHeapEncode_addr heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums he) hcheck
  refine ⟨entry, selected, wires, output, liftedRoot, traces,
    hdec, hout, hwromValid, hsigned, Depth.erase_liftMessage cfg d _, ?_, hsat, hcells, hrep, ?_⟩
  · simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg
  · intro K _ embed β γ circuits hlen hden
    obtain ⟨acc, accInitial, accFinal, hstage2, hclose⟩ :=
      trimmed_balance_implies_stage2 embed β γ circuits traces (encode callableId liftedRoot) 0
        hlen hsat.logupBalanced hden
    exact ⟨acc, accInitial, accFinal, hstage2, by simpa [ledgerLogUpSum_zero] using hclose⟩

end EndToEndForwardCompleteness

end S703

end Aiur.MultiStarkBridge

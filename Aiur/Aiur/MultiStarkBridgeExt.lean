import Aiur.MultiStarkBridge
import Aiur.Optimized.Vectorize.Plan
import Aiur.Optimized.Depth.Completeness
import Aiur.Optimized.Grouping.Completeness
import Aiur.Optimized.ExactCompleteness

/-!
# Extended Multi-STARK Bridge: Full Modulus, Policy/ZK, Segmented & Multi-Shard, Vectorized, and Forward Completeness

This satellite module extends `Aiur.MultiStarkBridge` without modifying any frozen
signature, closing the remaining Square 7 findings across five modular sections:

1. **Section 1 (`S7-09`):**
   - `goldilocks_smallCast_modulus`: full Goldilocks prime modulus bound (`< modulus`,
     matching Rust `< Val::ORDER_U64`).
   - `fixedTablesValid_of_lowerFixedTables`: constructive discharge of `FixedTablesValid`
     from per-table preprocessed row data matching `lowerFixedTables`.
   - `lowerFullSystem_checkDepthPlan_eval_discharged_goldilocks`: automatic discharge of
     `hshaped` and `hctxEmpty` via `Tiling.Grouped.static_of_checkDepthPlan`, lifted to
     `< modulus`.
   - `stage2_schwartz_zippel_bad_beta_bound` & `card_rlcEval_bad_gamma_le`: unified
     finite-field Schwartz-Zippel bounds combining `card_stage2_logup_bad_beta_le` and
     `trimmed_ledger_zero_of_logup_sum`.

2. **Section 2 (`S7-08`):**
   - `compileRetuneWithPolicy`, `circuitRowSatisfied_retuneWithPolicy_compile_iff`,
     `circuitRowLedger_retuneWithPolicy_compile_eq`, `lowerFullSystemWithPolicy_air_iff`,
     `lowerFullSystemWithPolicy_ledger_eq`, and end-to-end Goldilocks Stage-2 soundness
     (`lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks` and
     `_segmented_bounded_goldilocks`) covering both `v6-zk` (`isZk = true`) and
     `LookupGroupPolicy.friAware`.

3. **Section 3 (`S7-05`):**
   - Segmented `checkMemo` and Stage-2 rational LogUp soundness over Goldilocks
     (`lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks`,
     `lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks`).
   - Call-depth-bounded `Generic.OpenSource.EvalFnBounded` headlines for both standalone
     and segmented modes (`lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`,
     `lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`).
   - Multi-shard `MEMSEG` closure (`ShardWitness`, `ShardBatch`,
     `multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`).

4. **Section 4 (`S7-06` part 2):**
   - `LoweredVectorizedSystemSatisfied` over `Vectorize.lowerVectorizedFullSystem` with
     K-lane weighted row sum `totalWeightedRows`.
   - `lowerVectorizedFullSystem_satisfied_implies_checkMemo` and
     `lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`.

5. **Section 5 (`S7-03` link 4):**
   - `checkMemo_implies_lowerFullSystem_satisfied`: constructive forward completeness from
     `Grouping.Plan.checkMemo` to `LoweredSystemSatisfied`.
   - `loweredSystemSatisfied_implies_stage2`: constructive Stage-2 rational LogUp
     accumulators for any non-degenerate extension-field challenges `(β, γ)`.
   - `modulesArtifact_depth_grouped_multistark_complete_exact`: full Square 7 end-to-end
     forward completeness headline (zero `ptrEqFree`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

set_option autoImplicit false

namespace Aiur.MultiStarkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping Aiur.Optimized.Vectorize
open Aiur.MultiStarkSpec
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff static_of_checkDepthPlan)

/-! ## Section 1 (`S7-09`): Goldilocks Modulus, `FixedTablesValid`, Static Discharge & Schwartz-Zippel -/

section S709

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- Full Goldilocks prime modulus `SmallCast` bound (`< modulus`, matching Rust `< Val::ORDER_U64`). -/
theorem goldilocks_smallCast_modulus : SmallCast GF modulus :=
  smallCast_zmod modulus le_rfl

theorem goldilocks_sixteen_lt_modulus : 16 < modulus := by
  norm_num [modulus]

/-! ### Constructive `FixedTablesValid` for `lowerFixedTables` -/

section FixedTableBuilder

variable {F : Type} [Field F] [DecidableEq F]

/-- Step function for the column-allocation layout of a fixed-table group in `lowerFixedTables`. -/
def fixedColsStep (acc : Nat × List (Nat × Nat × Nat)) (m : FixedMapMeta) :
    Nat × List (Nat × Nat × Nat) :=
  let (width, cols) := acc
  let (width1, cols1) :=
    match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
    | some _ => (width, cols)
    | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)])
  match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
  | some _ => (width1, cols1)
  | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)])

/-- Allocated `(tableId, startCol, width)` column blocks for a fixed-table group. -/
def fixedGroupCols (groupMaps : List FixedMapMeta) : List (Nat × Nat × Nat) :=
  (groupMaps.foldl fixedColsStep (1, [])).2

/-- Construct a preprocessed row function `Nat → F` from column-block allocations
`cols : List (Nat × Nat × Nat)` and per-table row words `tableRow : Nat → List F`. -/
def fixedPrepRowOfCols (cols : List (Nat × Nat × Nat)) (tableRow : Nat → List F) (col : Nat) : F :=
  match cols.find? (fun (_, start, w) => decide (start ≤ col ∧ col < start + w)) with
  | some (tid, start, _) => (tableRow tid).getD (col - start) 0
  | none => 0

/-- Well-formedness invariant on the column allocation state `(width, cols)`. -/
private def ColsWellFormed (width : Nat) (cols : List (Nat × Nat × Nat)) : Prop :=
  1 ≤ width ∧
  (cols.map Prod.fst).Nodup ∧
  (∀ e ∈ cols, 1 ≤ e.2.1 ∧ e.2.1 + e.2.2 ≤ width) ∧
  (∀ i j (hi : i < cols.length) (hj : j < cols.length), i < j →
    cols[i].2.1 + cols[i].2.2 ≤ cols[j].2.1)

private theorem colsWellFormed_append {width tid w : Nat} {cols : List (Nat × Nat × Nat)}
    (hwf : ColsWellFormed width cols)
    (hnone : cols.find? (fun (t, _, _) => t == tid) = none) :
    ColsWellFormed (width + w) (cols ++ [(tid, width, w)]) := by
  obtain ⟨h1, hnd, hbounds, hord⟩ := hwf
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton tid, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb; subst heq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have := List.find?_eq_none.mp hnone e he
    simp at this
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hb1, hb2⟩ := hbounds e he
      exact ⟨hb1, by omega⟩
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨h1, le_rfl⟩
  · intro i j hi hj hlt
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hjlt : j < cols.length
    · have hilt : i < cols.length := Nat.lt_trans hlt hjlt
      simpa [List.getElem_append_left hilt, List.getElem_append_left hjlt] using hord i j hilt hjlt hlt
    · have hjEq : j = cols.length := by omega
      subst hjEq
      have hilt : i < cols.length := by omega
      rw [List.getElem_append_left hilt, List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact (hbounds cols[i] (List.getElem_mem hilt)).2

private theorem colsWellFormed_disjoint {width : Nat} {cols : List (Nat × Nat × Nat)}
    (hwf : ColsWellFormed width cols) {e₁ e₂ : Nat × Nat × Nat}
    (he₁ : e₁ ∈ cols) (he₂ : e₂ ∈ cols) {col : Nat}
    (h1 : e₁.2.1 ≤ col ∧ col < e₁.2.1 + e₁.2.2)
    (h2 : e₂.2.1 ≤ col ∧ col < e₂.2.1 + e₂.2.2) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := hwf.2.2.2 i j hi hj hlt; omega
  · rfl
  · have := hwf.2.2.2 j i hj hi hgt; omega

private theorem fixedPrepRowOfCols_read {width : Nat} {cols : List (Nat × Nat × Nat)}
    (hwf : ColsWellFormed width cols) (tableRow : Nat → List F)
    {tid start w k : Nat} (hmem : (tid, start, w) ∈ cols) (hk : k < w) :
    fixedPrepRowOfCols cols tableRow (start + k) = (tableRow tid).getD k 0 := by
  unfold fixedPrepRowOfCols
  cases hf : cols.find? (fun (_, s, len) => decide (s ≤ start + k ∧ start + k < s + len)) with
  | none =>
      have := List.find?_eq_none.mp hf (tid, start, w) hmem
      simp only [decide_eq_true_eq] at this
      omega
  | some e =>
      have heMem := List.mem_of_find?_eq_some hf
      have hePred : e.2.1 ≤ start + k ∧ start + k < e.2.1 + e.2.2 := by
        simpa using List.find?_some hf
      have heEq : e = (tid, start, w) :=
        colsWellFormed_disjoint hwf heMem hmem hePred ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
      subst heEq
      simp

/-- Exact table-id width consistency for a list of `FixedMapMeta` entries: whenever two
maps reference the same preprocessed table ID (as input or output), they declare the same width. -/
def FixedMapsWidthConsistent (maps : List FixedMapMeta) : Prop :=
  ∀ m₁ ∈ maps, ∀ m₂ ∈ maps,
    (m₁.inputTableId = m₂.inputTableId → m₁.inputWidth = m₂.inputWidth) ∧
    (m₁.outputTableId = m₂.outputTableId → m₁.outputWidth = m₂.outputWidth) ∧
    (m₁.inputTableId = m₂.outputTableId → m₁.inputWidth = m₂.outputWidth)

private theorem groupFixedMaps_mem_spec (maps : List FixedMapMeta) :
    ∀ g ∈ groupFixedMaps maps, ∀ m ∈ g.2.2, m ∈ maps ∧ m.rowCount = g.2.1 := by
  unfold groupFixedMaps
  suffices ∀ (ms : List FixedMapMeta) (acc : List (String × Nat × List FixedMapMeta)),
      (∀ m ∈ ms, m ∈ maps) →
      (∀ g ∈ acc, ∀ x ∈ g.2.2, x ∈ maps ∧ x.rowCount = g.2.1) →
      ∀ g ∈ ms.foldl (fun groups m =>
        match groups.findIdx? (fun (_, rows, _) => rows == m.rowCount) with
        | some idx => groups.modify idx fun (nm, rows, xs) => (nm, rows, xs ++ [m])
        | none => groups ++ [(m.inputTableName, m.rowCount, [m])]) acc,
        ∀ x ∈ g.2.2, x ∈ maps ∧ x.rowCount = g.2.1 from
    this maps [] (fun _ h => h) (fun _ h => by cases h)
  intro ms
  induction ms with
  | nil => intro acc _ hacc; exact hacc
  | cons m rest ih =>
      intro acc hms hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hms x (List.mem_cons_of_mem _ hx))
      have hmIn : m ∈ maps := hms m List.mem_cons_self
      cases hidx : acc.findIdx? (fun (_, rows, _) => rows == m.rowCount) with
      | none =>
          intro g hg x hx
          rcases List.mem_append.mp hg with hg | hg
          · exact hacc g hg x hx
          · simp only [List.mem_singleton] at hg
            subst hg
            simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨hmIn, rfl⟩
      | some idx =>
          have hidxLt : idx < acc.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
          have hrowEq : acc[idx].2.1 = m.rowCount := by
            have hpred := (List.findIdx?_eq_some_iff_getElem.mp hidx).2.1
            simpa using hpred
          have hmod : ∀ {α : Type} (xs : List α) (f : α → α) (k : Nat) (y : α),
              y ∈ xs.modify k f → y ∈ xs ∨ (∃ hk : k < xs.length, y = f (xs[k]'hk)) := by
            intro α xs f k y hy
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
            have hj' : j < xs.length := by simpa [List.length_modify] using hj
            rw [List.getElem_modify]
            split_ifs with heq
            · subst heq; exact Or.inr ⟨hj', rfl⟩
            · exact Or.inl (List.getElem_mem hj')
          intro g hg x hx
          rcases hmod acc _ idx g hg with hg' | ⟨_, rfl⟩
          · exact hacc g hg' x hx
          · dsimp only at hx ⊢
            rcases List.mem_append.mp hx with hx | hx
            · exact hacc acc[idx] (List.getElem_mem hidxLt) x hx
            · simp only [List.mem_singleton] at hx
              subst hx
              exact ⟨hmIn, hrowEq.symm⟩

private def fixedTableFoldStep (height : Nat)
    (acc : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F))
    (entry : FixedMapMeta × Nat) :
    Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F) :=
  let (width, cols, lookups, constraints) := acc
  let (m, colIdx) := entry
  let (width1, cols1, inOff) :=
    match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
    | some (_, start, _) => (width, cols, start)
    | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
  let (width2, cols2, outOff) :=
    match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
    | some (_, start, _) => (width1, cols1, start)
    | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)], width1)
  let prefixArgs : List (AirExpr F) :=
    [.const (callTag : F), .const (m.callableId : F)]
  let (args, constraints') :=
    if height == 0 then
      (prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
        constraints ++ [.main colIdx])
    else
      let inArgs := (List.range m.inputWidth).map fun k => AirExpr.preprocessed (inOff + k)
      let outArgs := (List.range m.outputWidth).map fun k => AirExpr.preprocessed (outOff + k)
      (prefixArgs ++ inArgs ++ outArgs, constraints)
  (width2, cols2, lookups ++ [AirLookup.pull (.main colIdx) args], constraints')

omit [DecidableEq F] in
private theorem fixedTableFold_cols_eq (height : Nat) :
    ∀ (xs : List FixedMapMeta) (startIdx : Nat)
      (width : Nat) (cols : List (Nat × Nat × Nat))
      (ls : List (AirLookup F)) (cs : List (AirExpr F)),
      let res := (xs.zipIdx startIdx).foldl (fixedTableFoldStep (F := F) height) (width, cols, ls, cs)
      (res.1, res.2.1) = xs.foldl fixedColsStep (width, cols)
  | [], _, _, _, _, _ => rfl
  | m :: rest, idx, width, cols, ls, cs => by
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hstep :
          let r1 := fixedTableFoldStep (F := F) height (width, cols, ls, cs) (m, idx)
          (r1.1, r1.2.1) = fixedColsStep (width, cols) m := by
        unfold fixedTableFoldStep fixedColsStep
        dsimp only
        cases cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
        | none =>
            dsimp only
            cases (cols ++ [(m.inputTableId, width, m.inputWidth)]).find?
                (fun (tid, _, _) => tid == m.outputTableId) <;> rfl
        | some e =>
            dsimp only
            cases cols.find? (fun (tid, _, _) => tid == m.outputTableId) <;> rfl
      set r1 := fixedTableFoldStep (F := F) height (width, cols, ls, cs) (m, idx)
      have := fixedTableFold_cols_eq height rest (idx + 1) r1.1 r1.2.1 r1.2.2.1 r1.2.2.2
      simpa only [hstep] using this

omit [DecidableEq F] in
/-- Structural specification of the non-empty fixed-table fold in `lowerFixedTables`:
zero constraints, well-formed disjoint preprocessed column blocks, and exact lookup structure. -/
private theorem fixedTableFold_nonempty_spec {height : Nat} (hpos : 0 < height)
    (allMaps : List FixedMapMeta) (hcompat : FixedMapsWidthConsistent allMaps) :
    ∀ (xs : List FixedMapMeta) (startIdx : Nat)
      (width : Nat) (cols : List (Nat × Nat × Nat))
      (ls : List (AirLookup F)),
      (∀ m ∈ xs, m ∈ allMaps) →
      ColsWellFormed width cols →
      (∀ e ∈ cols, ∃ m ∈ allMaps,
        (e.1 = m.inputTableId ∧ e.2.2 = m.inputWidth) ∨
        (e.1 = m.outputTableId ∧ e.2.2 = m.outputWidth)) →
      (∀ (j : Nat) (hj : j < ls.length),
        ls[j].multiplicity = .neg (.main j) ∧
        ∃ m ∈ allMaps, ∃ inOff outOff,
          (m.inputTableId, inOff, m.inputWidth) ∈ cols ∧
          (m.outputTableId, outOff, m.outputWidth) ∈ cols ∧
          ls[j].args =
            [.const (callTag : F), .const (m.callableId : F)] ++
            (List.range m.inputWidth).map (fun k => AirExpr.preprocessed (inOff + k)) ++
            (List.range m.outputWidth).map (fun k => AirExpr.preprocessed (outOff + k))) →
      startIdx = ls.length →
      let res := (xs.zipIdx startIdx).foldl (fixedTableFoldStep (F := F) height) (width, cols, ls, [])
      res.2.2.2 = [] ∧
      ColsWellFormed res.1 res.2.1 ∧
      res.2.2.1.length = ls.length + xs.length ∧
      ∀ (j : Nat) (hj : j < res.2.2.1.length),
        res.2.2.1[j].multiplicity = .neg (.main j) ∧
        ∃ m ∈ allMaps, ∃ inOff outOff,
          (m.inputTableId, inOff, m.inputWidth) ∈ res.2.1 ∧
          (m.outputTableId, outOff, m.outputWidth) ∈ res.2.1 ∧
          res.2.2.1[j].args =
            [.const (callTag : F), .const (m.callableId : F)] ++
            (List.range m.inputWidth).map (fun k => AirExpr.preprocessed (inOff + k)) ++
            (List.range m.outputWidth).map (fun k => AirExpr.preprocessed (outOff + k))
  | [], _, width, cols, ls, _, hwf, _, hls, _ =>
      ⟨rfl, hwf, by simp, hls⟩
  | m :: rest, startIdx, width, cols, ls, hxs, hwf, hcolsSrc, hls, hidx => by
      have hmAll : m ∈ allMaps := hxs m List.mem_cons_self
      have hne0 : (height == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hstep :
          ∃ (width2 : Nat) (cols2 : List (Nat × Nat × Nat)) (inOff outOff : Nat),
            fixedTableFoldStep (F := F) height (width, cols, ls, []) (m, startIdx) =
              (width2, cols2, ls ++ [AirLookup.pull (.main startIdx)
                ([.const (callTag : F), .const (m.callableId : F)] ++
                 (List.range m.inputWidth).map (fun k => AirExpr.preprocessed (inOff + k)) ++
                 (List.range m.outputWidth).map (fun k => AirExpr.preprocessed (outOff + k)))], []) ∧
            ColsWellFormed width2 cols2 ∧
            (∀ e ∈ cols, e ∈ cols2) ∧
            (∀ e ∈ cols2, ∃ m' ∈ allMaps,
              (e.1 = m'.inputTableId ∧ e.2.2 = m'.inputWidth) ∨
              (e.1 = m'.outputTableId ∧ e.2.2 = m'.outputWidth)) ∧
            (m.inputTableId, inOff, m.inputWidth) ∈ cols2 ∧
            (m.outputTableId, outOff, m.outputWidth) ∈ cols2 := by
        unfold fixedTableFoldStep
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        -- Input table block
        have hstep1 :
            ∃ (width1 : Nat) (cols1 : List (Nat × Nat × Nat)) (inOff : Nat),
              (match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
               | some (_, start, _) => (width, cols, start)
               | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)) =
                (width1, cols1, inOff) ∧
              ColsWellFormed width1 cols1 ∧
              (∀ e ∈ cols, e ∈ cols1) ∧
              (∀ e ∈ cols1, ∃ m' ∈ allMaps,
                (e.1 = m'.inputTableId ∧ e.2.2 = m'.inputWidth) ∨
                (e.1 = m'.outputTableId ∧ e.2.2 = m'.outputWidth)) ∧
              (m.inputTableId, inOff, m.inputWidth) ∈ cols1 := by
          cases hf1 : cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
          | none =>
              refine ⟨width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width,
                rfl, colsWellFormed_append hwf hf1, fun e he => List.mem_append_left _ he, ?_,
                List.mem_append_right _ (List.mem_singleton_self _)⟩
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hcolsSrc e he
              · simp only [List.mem_singleton] at he; subst he
                exact ⟨m, hmAll, Or.inl ⟨rfl, rfl⟩⟩
          | some e =>
              rcases e with ⟨tid, start, w⟩
              have heMem := List.mem_of_find?_eq_some hf1
              have htidEq : tid = m.inputTableId := by simpa using List.find?_some hf1
              subst htidEq
              have hwEq : w = m.inputWidth := by
                obtain ⟨m', hm', hcase⟩ := hcolsSrc (m.inputTableId, start, w) heMem
                rcases hcase with ⟨ht, hw⟩ | ⟨ht, hw⟩
                · exact hw.trans ((hcompat m' hm' m hmAll).1 ht.symm)
                · exact hw.trans ((hcompat m hmAll m' hm').2.2 ht).symm
              subst hwEq
              exact ⟨width, cols, start, rfl, hwf, fun _ h => h, hcolsSrc, heMem⟩
        obtain ⟨width1, cols1, inOff, heq1, hwf1, hsub1, hsrc1, hin1⟩ := hstep1
        rw [heq1]
        dsimp only
        cases hf2 : cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
        | none =>
            refine ⟨width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)],
              inOff, width1, rfl, colsWellFormed_append hwf1 hf2,
              fun e he => List.mem_append_left _ (hsub1 e he), ?_,
              List.mem_append_left _ hin1, List.mem_append_right _ (List.mem_singleton_self _)⟩
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact hsrc1 e he
            · simp only [List.mem_singleton] at he; subst he
              exact ⟨m, hmAll, Or.inr ⟨rfl, rfl⟩⟩
        | some e =>
            rcases e with ⟨tid, start, w⟩
            have heMem := List.mem_of_find?_eq_some hf2
            have htidEq : tid = m.outputTableId := by simpa using List.find?_some hf2
            subst htidEq
            have hwEq : w = m.outputWidth := by
              obtain ⟨m', hm', hcase⟩ := hsrc1 (m.outputTableId, start, w) heMem
              rcases hcase with ⟨ht, hw⟩ | ⟨ht, hw⟩
              · exact hw.trans ((hcompat m' hm' m hmAll).2.2 ht.symm)
              · exact hw.trans ((hcompat m' hm' m hmAll).2.1 ht.symm)
            subst hwEq
            exact ⟨width1, cols1, inOff, start, rfl, hwf1, hsub1, hsrc1, hin1, heMem⟩
      obtain ⟨width2, cols2, inOff, outOff, hfoldEq, hwf2, hsub2, hsrc2, hin2, hout2⟩ := hstep
      simp only [hfoldEq]
      let newLk : AirLookup F := AirLookup.pull (.main startIdx)
        ([.const (callTag : F), .const (m.callableId : F)] ++
         (List.range m.inputWidth).map (fun k => AirExpr.preprocessed (inOff + k)) ++
         (List.range m.outputWidth).map (fun k => AirExpr.preprocessed (outOff + k)))
      have hls2 : ∀ (j : Nat) (hj : j < (ls ++ [newLk]).length),
          (ls ++ [newLk])[j].multiplicity = .neg (.main j) ∧
          ∃ m' ∈ allMaps, ∃ iO oO,
            (m'.inputTableId, iO, m'.inputWidth) ∈ cols2 ∧
            (m'.outputTableId, oO, m'.outputWidth) ∈ cols2 ∧
            (ls ++ [newLk])[j].args =
              [.const (callTag : F), .const (m'.callableId : F)] ++
              (List.range m'.inputWidth).map (fun k => AirExpr.preprocessed (iO + k)) ++
              (List.range m'.outputWidth).map (fun k => AirExpr.preprocessed (oO + k)) := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < ls.length
        · rw [List.getElem_append_left hjlt]
          obtain ⟨hmul, m', hm', iO, oO, hmi, hmo, hargs⟩ := hls j hjlt
          exact ⟨hmul, m', hm', iO, oO, hsub2 _ hmi, hsub2 _ hmo, hargs⟩
        · have hjEq : j = ls.length := by omega
          subst hjEq
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact ⟨by simp [newLk, AirLookup.pull, hidx], m, hmAll, inOff, outOff, hin2, hout2, rfl⟩
      have hres := fixedTableFold_nonempty_spec hpos allMaps hcompat rest (startIdx + 1) width2 cols2
        (ls ++ [newLk]) (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hwf2 hsrc2 hls2 (by simp [hidx])
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      change ((rest.zipIdx (startIdx + 1)).foldl (fixedTableFoldStep (F := F) height)
        (width2, cols2, ls ++ [newLk], [])).2.2.1.length = ls.length + (m :: rest).length
      rw [hres.2.2.1]
      simp [Nat.add_assoc, Nat.add_comm 1 rest.length]

omit [DecidableEq F] in
/-- Every non-empty fixed-table circuit emitted by `lowerFixedTables` has empty constraint list
and lookup structure `AirLookup.pull (.main j) args` whose `args` depend only on `prepRow`. -/
theorem lowerFixedTables_nonempty_structure (maps : List FixedMapMeta) (logBlowup : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerFixedTables (F := F) maps logBlowup)
    (hpos : 0 < inp.preprocessed.height) :
    inp.constraints = [] ∧
    ∀ (j : Nat) (hj : j < inp.lookups.length),
      inp.lookups[j].multiplicity = .neg (.main j) ∧
      ∀ e ∈ inp.lookups[j].args,
        ∀ (m₁ m₂ n₁ n₂ p : Nat → F) (f₁ f₂ l₁ l₂ t₁ t₂ : F),
          e.eval m₁ n₁ p f₁ l₁ t₁ = e.eval m₂ n₂ p f₂ l₂ t₂ := by
  unfold lowerFixedTables at hinp
  obtain ⟨⟨inputName, realHeight, groupMaps⟩, _, rfl⟩ := List.mem_map.mp hinp
  dsimp only at hpos ⊢
  have hne0 : (nextPow2 realHeight == 0) = false := by
    by_cases hz : nextPow2 realHeight = 0
    · have : (nextPow2 realHeight == 0) = true := beq_iff_eq.mpr hz
      simp [this] at hpos
    · exact beq_false_of_ne hz
  have hinv : ∀ (xs : List (FixedMapMeta × Nat)) (start : Nat)
      (acc : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)),
      acc.2.2.2 = [] →
      start = acc.2.2.1.length →
      (∀ (j : Nat) (hj : j < acc.2.2.1.length),
        acc.2.2.1[j].multiplicity = .neg (.main j) ∧
        ∀ e ∈ acc.2.2.1[j].args,
          ∀ (m₁ m₂ n₁ n₂ p : Nat → F) (f₁ f₂ l₁ l₂ t₁ t₂ : F),
            e.eval m₁ n₁ p f₁ l₁ t₁ = e.eval m₂ n₂ p f₂ l₂ t₂) →
      (∀ (k : Nat) (hk : k < xs.length), xs[k].2 = start + k) →
      let res := xs.foldl (fixedTableFoldStep (F := F) (nextPow2 realHeight)) acc
      res.2.2.2 = [] ∧
      ∀ (j : Nat) (hj : j < res.2.2.1.length),
        res.2.2.1[j].multiplicity = .neg (.main j) ∧
        ∀ e ∈ res.2.2.1[j].args,
          ∀ (m₁ m₂ n₁ n₂ p : Nat → F) (f₁ f₂ l₁ l₂ t₁ t₂ : F),
            e.eval m₁ n₁ p f₁ l₁ t₁ = e.eval m₂ n₂ p f₂ l₂ t₂ := by
    intro xs
    induction xs with
    | nil => intro _ acc hcs _ hls _; exact ⟨hcs, hls⟩
    | cons x rest ih =>
        intro start acc hcs hst hls hidx
        rcases acc with ⟨w, cols, ls, cs⟩
        rcases x with ⟨m, colIdx⟩
        dsimp only at hcs hst hls
        subst hcs
        have hcolEq : colIdx = ls.length := by
          have := hidx 0 (Nat.zero_lt_succ _)
          simpa [hst] using this
        simp only [List.foldl_cons]
        set acc1 := fixedTableFoldStep (F := F) (nextPow2 realHeight) (w, cols, ls, []) (m, colIdx)
        have hcs1 : acc1.2.2.2 = [] := by
          simp [acc1, fixedTableFoldStep, hne0]
        have hls1 : ∃ inOff outOff, acc1.2.2.1 = ls ++
            [AirLookup.pull (.main ls.length)
              ([.const (callTag : F), .const (m.callableId : F)] ++
               (List.range m.inputWidth).map (fun k => AirExpr.preprocessed (inOff + k)) ++
               (List.range m.outputWidth).map (fun k => AirExpr.preprocessed (outOff + k)))] := by
          unfold acc1 fixedTableFoldStep
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hcolEq]
          cases cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
          | none =>
              dsimp only
              cases (cols ++ [(m.inputTableId, w, m.inputWidth)]).find?
                  (fun (tid, _, _) => tid == m.outputTableId) with
              | none => exact ⟨w, w + m.inputWidth, rfl⟩
              | some e2 => exact ⟨w, e2.2.1, rfl⟩
          | some e1 =>
              dsimp only
              cases cols.find? (fun (tid, _, _) => tid == m.outputTableId) with
              | none => exact ⟨e1.2.1, w, rfl⟩
              | some e2 => exact ⟨e1.2.1, e2.2.1, rfl⟩
        obtain ⟨inOff, outOff, hls1Eq⟩ := hls1
        apply ih (start + 1) acc1 hcs1 (by simp [hls1Eq, hst])
        · intro j hj
          simp only [hls1Eq] at hj ⊢
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < ls.length
          · rw [List.getElem_append_left hjlt]
            exact hls j hjlt
          · have hjEq : j = ls.length := by omega
            subst hjEq
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            refine ⟨by simp [AirLookup.pull], fun e he m₁ m₂ n₁ n₂ p f₁ f₂ l₁ l₂ t₁ t₂ => ?_⟩
            simp only [AirLookup.pull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at he
            rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
        · intro k hk
          have := hidx (k + 1) (Nat.succ_lt_succ hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
  exact hinv groupMaps.zipIdx 0 (1, [], [], []) rfl rfl (fun _ h => by cases h)
    (fun k hk => by simp [List.getElem_zipIdx])

/-- Constructive `CircuitTrace` for one fixed-table group `(inputName, realHeight, groupMaps)`
given per-table row data `tableRow : Nat → Nat → List F` (row `r`, tableId `tid`) and
multiplicity assignments `mainRow : Nat → Nat → F`. -/
def buildFixedTableTrace (group : String × Nat × List FixedMapMeta)
    (tableRow : Nat → Nat → List F) (mainRow : Nat → Nat → F) : CircuitTrace F :=
  let height := nextPow2 group.2.1
  let cols := fixedGroupCols group.2.2
  { height := height
    mainRow := mainRow
    prepRow := fun r => fixedPrepRowOfCols cols (tableRow r) }

/-- **Constructive `FixedTablesValid` Discharge (`fixedTablesValid_of_lowerFixedTables`):**
Whenever `fixedMaps` has consistent table-ID widths and each fixed-table group's trace
`tr` uses preprocessed rows matching `tableRow` on `fixedGroupCols` (in particular, any
trace built via `buildFixedTableTrace`), and for every map `m ∈ fixedMaps` with
`0 < nextPow2 m.rowCount` and every row `r < tr.height` the assembled tuple
`[callTag, m.callableId] ++ inputWords ++ outputWords` lies in
`source.mapClaims.map (encode callableId)`, `FixedTablesValid` holds automatically! -/
theorem fixedTablesValid_of_lowerFixedTables {source : Circuit.System F}
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (hcompat : FixedMapsWidthConsistent fixedMaps)
    (tableRow : Nat → Nat → List F)
    (hclaims : ∀ m ∈ fixedMaps, 0 < nextPow2 m.rowCount → ∀ r < nextPow2 m.rowCount,
      ([(callTag : F), (m.callableId : F)] ++
        (List.range m.inputWidth).map (fun k => (tableRow r m.inputTableId).getD k 0) ++
        (List.range m.outputWidth).map (fun k => (tableRow r m.outputTableId).getD k 0)) ∈
        source.mapClaims.map (encode callableId))
    (tblTraces : List (CircuitTrace F))
    (hmatch : List.Forall₂ (fun g tr =>
      0 < nextPow2 g.2.1 →
        tr.height ≤ nextPow2 g.2.1 ∧
        ∀ r < tr.height, ∀ col,
          tr.prepRow r col = fixedPrepRowOfCols (fixedGroupCols g.2.2) (tableRow r) col)
      (groupFixedMaps fixedMaps) tblTraces) :
    FixedTablesValid source callableId (lowerFixedTables (F := F) fixedMaps logBlowup) tblTraces := by
  unfold FixedTablesValid lowerFixedTables
  rw [List.forall₂_map_left_iff]
  have hgroups : ∀ g ∈ groupFixedMaps fixedMaps, ∀ m ∈ g.2.2, m ∈ fixedMaps ∧ m.rowCount = g.2.1 :=
    groupFixedMaps_mem_spec fixedMaps
  have go : ∀ (gs : List (String × Nat × List FixedMapMeta)) (trs : List (CircuitTrace F)),
      (∀ g ∈ gs, ∀ m ∈ g.2.2, m ∈ fixedMaps ∧ m.rowCount = g.2.1) →
      List.Forall₂ (fun g tr =>
        0 < nextPow2 g.2.1 →
          tr.height ≤ nextPow2 g.2.1 ∧
          ∀ r < tr.height, ∀ col,
            tr.prepRow r col = fixedPrepRowOfCols (fixedGroupCols g.2.2) (tableRow r) col) gs trs →
      List.Forall₂ (fun g tr =>
        let inp :=
          let height := nextPow2 g.2.1
          let init : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F) :=
            (1, [], [], [])
          let (prepWidth, _, lookups, constraints) :=
            g.2.2.zipIdx.foldl (fixedTableFoldStep (F := F) height) init
          ({ name := s!"<table:{g.1}>"
             mainWidth := g.2.2.length
             preprocessed := if height == 0 then {} else ⟨prepWidth, height⟩
             constraints := constraints
             lookups := lookups
             lookupGroupSize := if pairLookups g.2.2.length height logBlowup then 2 else 1 } : CircuitInput F)
        0 < inp.preprocessed.height →
          ∀ r < tr.height, ∀ l ∈ inp.lookups,
            l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId)) gs trs := by
    intro gs trs hgs hm
    induction hm with
    | nil => exact .nil
    | @cons g tr gs' trs' head _ ih =>
        refine List.Forall₂.cons ?_ (ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')))
        rcases g with ⟨inputName, realHeight, groupMaps⟩
        dsimp only at head ⊢
        intro hpos r hr l hl
        have hposH : 0 < nextPow2 realHeight := by
          by_cases hz : nextPow2 realHeight = 0
          · have : (nextPow2 realHeight == 0) = true := beq_iff_eq.mpr hz
            simp [this] at hpos
          · exact Nat.pos_of_ne_zero hz
        obtain ⟨hHle, hprep⟩ := head hposH
        have hgMem : ∀ m ∈ groupMaps, m ∈ fixedMaps ∧ m.rowCount = realHeight :=
          hgs (inputName, realHeight, groupMaps) List.mem_cons_self
        have hwf0 : ColsWellFormed 1 [] :=
          ⟨le_rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ _ hi => by cases hi)⟩
        have hcompatG : FixedMapsWidthConsistent groupMaps := fun m₁ hm₁ m₂ hm₂ =>
          hcompat m₁ (hgMem m₁ hm₁).1 m₂ (hgMem m₂ hm₂).1
        have hspec := fixedTableFold_nonempty_spec (F := F) hposH groupMaps hcompatG groupMaps 0 1 [] []
          (fun _ h => h) hwf0 (fun _ h => by cases h) (fun _ hj => by cases hj) rfl
        have hcolsEq := fixedTableFold_cols_eq (F := F) (nextPow2 realHeight) groupMaps 0 1 [] [] []
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        obtain ⟨_, m, hmG, inOff, outOff, hinMem, houtMem, hargsEq⟩ := hspec.2.2.2 j hj
        have hcolsFin : ((groupMaps.zipIdx 0).foldl (fixedTableFoldStep (F := F) (nextPow2 realHeight))
            (1, [], [], [])).2.1 = fixedGroupCols groupMaps :=
          congrArg Prod.snd hcolsEq
        rw [hcolsFin] at hinMem houtMem
        have hwfFin : ColsWellFormed _ (fixedGroupCols groupMaps) := hcolsFin ▸ hspec.2.1
        have heval : ((groupMaps.zipIdx 0).foldl (fixedTableFoldStep (F := F) (nextPow2 realHeight))
            (1, [], [], [])).2.2.1[j].args.map (tr.evalExpr r) =
            [(callTag : F), (m.callableId : F)] ++
              (List.range m.inputWidth).map (fun k => (tableRow r m.inputTableId).getD k 0) ++
              (List.range m.outputWidth).map (fun k => (tableRow r m.outputTableId).getD k 0) := by
          rw [hargsEq, List.map_append, List.map_append]
          refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
          · simp [CircuitTrace.evalExpr, AirExpr.eval]
          · rw [List.map_map]
            apply List.map_congr_left
            intro k hk
            have hkLt : k < m.inputWidth := List.mem_range.mp hk
            simp only [Function.comp_apply, CircuitTrace.evalExpr, AirExpr.eval, hprep r hr]
            exact fixedPrepRowOfCols_read hwfFin (tableRow r) hinMem hkLt
          · rw [List.map_map]
            apply List.map_congr_left
            intro k hk
            have hkLt : k < m.outputWidth := List.mem_range.mp hk
            simp only [Function.comp_apply, CircuitTrace.evalExpr, AirExpr.eval, hprep r hr]
            exact fixedPrepRowOfCols_read hwfFin (tableRow r) houtMem hkLt
        rw [heval]
        have hmSpec := hgMem m hmG
        rw [← hmSpec.2] at hposH hHle
        exact hclaims m hmSpec.1 hposH r (Nat.lt_of_lt_of_le hr hHle)
  exact go (groupFixedMaps fixedMaps) tblTraces hgroups hmatch

end FixedTableBuilder

/-! ### Discharged Goldilocks Full-Modulus End-to-End Soundness (`S7-09`) -/

/-- **Full-Modulus `checkDepthPlan` + Memo Bridge (Unsegmented Goldilocks, Discharged Static Facts):**
Uses `goldilocks_smallCast_modulus` (lifting `< 2^63` up to `< modulus`, matching Rust
`< Val::ORDER_U64`) AND automatically discharges both `Shaped.check` and empty-ROM
`checkContext` via `Tiling.Grouped.static_of_checkDepthPlan`! -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_discharged_goldilocks
    {source : Generic.Source GF} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    {name : String} (entry : name ∈ entries)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (entryPlain : cfg.recursive name = false)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (chanIds : ∀ x ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
      ∀ y ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
        callableId x = callableId y → x = y)
    (chanBound : ∀ x ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
      callableId x < modulus)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (WeightedRow GF),
      wrows.length ≤ totalRows (fnTracesOf callableId plan traces) ∧
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨hshaped, hctxEmpty⟩ := static_of_checkDepthPlan compiled physical plan certOK
    entry signed rooted outside entryPlain callableId chanIds chanBound
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen, hlen.trans hrowsBound, hchecked⟩

/-- **Full-Modulus End-to-End Lowered Multi-STARK → Source Evaluation (Discharged `hshaped` & `hctxEmpty`):**
Discharges BOTH `hshaped` and `hctxEmpty` automatically via `Tiling.Grouped.static_of_checkDepthPlan`
and lifts all cast bounds from `< 2^63` up to full Goldilocks `< modulus` (`goldilocks_smallCast_modulus`). -/
theorem lowerFullSystem_checkDepthPlan_eval_discharged_goldilocks
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (entryPlain : cfg.recursive entry.resolved.name = false)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (chanIds : ∀ x ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
      ∀ y ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
        callableId x = callableId y → x = y)
    (chanBound : ∀ x ∈ Aiur.Tiling.Bridge.channels (Depth.system cfg physical.system) (allChips plan) root,
      callableId x < modulus)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, _, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_discharged_goldilocks compiled.circuit physical plan
      certOK (Aiur.Modules.Prepared.entry_mem selected) signed rooted outside entryPlain
      callableId idOk names chanIds chanBound fixedMaps romWidths hndRom logBlowup extDegree
      romLayout traces hsat hrowsBound hbudget hromCap hromWidths hmemWidth
  exact ⟨hromValid,
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-! ### Unified Finite-Field Schwartz-Zippel Lemma for Stage-2 LogUp (`S7-09`) -/

section SchwartzZippel

variable {F K : Type} [Field F] [DecidableEq F] [Field K]

/-- Univariate polynomial in `γ` corresponding to `rlcEval γ args`. -/
noncomputable def rlcPoly (args : List K) : _root_.Polynomial K :=
  args.foldr (fun a acc => acc * _root_.Polynomial.X + _root_.Polynomial.C a) 0

theorem eval_rlcPoly (γ : K) (args : List K) :
    (rlcPoly args).eval γ = rlcEval γ args := by
  induction args with
  | nil => simp [rlcPoly, rlcEval]
  | cons a rest ih =>
      simp only [rlcPoly, rlcEval, List.foldr_cons, _root_.Polynomial.eval_add,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C] at ih ⊢
      rw [ih]

theorem coeff_rlcPoly : ∀ (args : List K) (i : Nat),
    (rlcPoly args).coeff i = args.getD i 0
  | [], i => by simp [rlcPoly]
  | a :: rest, 0 => by
      simp [rlcPoly, _root_.Polynomial.coeff_C_zero]
  | a :: rest, i + 1 => by
      simp only [rlcPoly, List.foldr_cons, _root_.Polynomial.coeff_add,
        _root_.Polynomial.coeff_mul_X, _root_.Polynomial.coeff_C_succ, add_zero]
      exact coeff_rlcPoly rest i

theorem natDegree_rlcPoly_le : ∀ (args : List K),
    (rlcPoly args).natDegree ≤ args.length - 1
  | [] => by simp [rlcPoly]
  | [a] => by
      simp only [rlcPoly, List.foldr_cons, List.foldr_nil, zero_mul, zero_add,
        _root_.Polynomial.natDegree_C, List.length_singleton, Nat.sub_self, le_rfl]
  | a :: b :: rest => by
      have ih := natDegree_rlcPoly_le (b :: rest)
      change (rlcPoly (b :: rest) * _root_.Polynomial.X + _root_.Polynomial.C a).natDegree ≤
        (a :: b :: rest).length - 1
      refine (_root_.Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (_root_.Polynomial.natDegree_mul_le (p := rlcPoly (b :: rest)) (q := _root_.Polynomial.X)).trans ?_
      rw [_root_.Polynomial.natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

/-- **Finite-Field `γ`-Collision Bound (`card_rlcEval_bad_gamma_le`):**
For any two distinct trimmed tuples `k₁ ≠ k₂` (`trimZeros k₁ = k₁`, `trimZeros k₂ = k₂`),
at most `max k₁.length k₂.length - 1` challenges `γ ∈ K` can cause an RLC collision
`rlcEval γ (k₁.map embed) = rlcEval γ (k₂.map embed)`. -/
theorem card_rlcEval_bad_gamma_le [Fintype K] [DecidableEq K] (embed : F →+* K)
    {k₁ k₂ : List F} (ht₁ : trimZeros k₁ = k₁) (ht₂ : trimZeros k₂ = k₂) (hne : k₁ ≠ k₂) :
    (Finset.univ.filter fun γ : K =>
      rlcEval γ (k₁.map embed) = rlcEval γ (k₂.map embed)).card ≤
      max k₁.length k₂.length - 1 := by
  set P := rlcPoly (k₁.map embed) - rlcPoly (k₂.map embed)
  have hPne : P ≠ 0 := by
    intro h0
    apply hne
    rw [← ht₁, ← ht₂, trimZeros_eq_iff]
    intro i
    have hcoeff := congrArg (fun p : _root_.Polynomial K => p.coeff i) h0
    simp only [P, _root_.Polynomial.coeff_sub, _root_.Polynomial.coeff_zero,
      coeff_rlcPoly, sub_eq_zero] at hcoeff
    have hget : ∀ (xs : List F), (xs.map embed).getD i 0 = embed (xs.getD i 0) := by
      intro xs
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xs[i]? <;> simp [map_zero]
    rw [hget k₁, hget k₂] at hcoeff
    exact embed.injective hcoeff
  have hdeg : P.natDegree ≤ max k₁.length k₂.length - 1 := by
    refine (_root_.Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have := natDegree_rlcPoly_le (k₁.map embed)
      simp only [List.length_map] at this
      omega
    · have := natDegree_rlcPoly_le (k₂.map embed)
      simp only [List.length_map] at this
      omega
  have hsub : (Finset.univ.filter fun γ : K =>
      rlcEval γ (k₁.map embed) = rlcEval γ (k₂.map embed)) ⊆ P.roots.toFinset := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hPne, _root_.Polynomial.IsRoot.def]
    simp [P, eval_rlcPoly, hγ]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((_root_.Polynomial.card_roots' P).trans hdeg))

/-- **Unified Finite-Field Schwartz-Zippel Lemma for Stage-2 LogUp (`stage2_schwartz_zippel_bad_beta_bound`):**
Combines `card_stage2_logup_bad_beta_le` and `trimmed_ledger_zero_of_logup_sum`:
given any extension field `embed : F →+* K` (`[Fintype K] [DecidableEq K]`), any trimmed
ledger `L : Ledger F`, and any `γ : K` separating distinct entries of `L.support`:
1. Either `L = 0`, OR the bad challenge set `B := {β : K | (∀ k ∈ L.support, fp β γ k ≠ 0) ∧ ledgerLogUpSum embed β γ L = 0}`
   has cardinality `B.card ≤ L.support.card - 1`;
2. Consequently, for EVERY `β ∉ B`, if all denominators are nonzero and
   `ledgerLogUpSum embed β γ L = 0`, then `L = 0`! -/
theorem stage2_schwartz_zippel_bad_beta_bound [Fintype K] [DecidableEq K]
    (embed : F →+* K) (γ : K) (L : Ledger F)
    (hsep : ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
      rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed)) :
    let badBetas : Finset K := Finset.univ.filter fun β : K =>
      (∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0) ∧
      ledgerLogUpSum embed β γ L = 0
    (L = 0 ∨ badBetas.card ≤ L.support.card - 1) ∧
    (∀ β : K, β ∉ badBetas →
      (∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0) →
      ledgerLogUpSum embed β γ L = 0 → L = 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · by_cases h0 : L = 0
    · exact Or.inl h0
    · right
      obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr h0
      exact card_stage2_logup_bad_beta_le embed γ L hk₀ (fun k' hk' hne => hsep k₀ hk₀ k' hk' hne)
  · intro β hnotBad hden hzero
    by_contra hne
    apply hnotBad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ β, hden, hzero⟩

end SchwartzZippel

end S709

/-! ## Section 2 (`S7-08`): Policy-Parametric `MultiStarkBridge` (`isZk` & `LookupGroupPolicy.friAware`) -/

section S708

variable {F : Type}

/-- Compile and policy-retune a single `CircuitInput F`, matching `lowerFullSystemWithPolicy`
(covering `v6-zk` via `isZk = true` and `LookupGroupPolicy.friAware`). -/
def compileRetuneWithPolicy [Ring F] [DecidableEq F] (logBlowup extDegree : Nat)
    (isZk : Bool := false) (numQueries : Nat := 128)
    (policy : LookupGroupPolicy := .fftDominance)
    (inp : CircuitInput F) : CompiledCircuit F :=
  retuneWithPolicy (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree isZk numQueries policy

theorem lowerFullSystemWithPolicy_eq_map [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksExtDegree)
    (romLayout : RomLayout := .vectorized)
    (isZk : Bool := false) (numQueries : Nat := 128)
    (policy : LookupGroupPolicy := .fftDominance) :
    lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy =
      (lowerPlanFunctionsOrdered callableId plan ++
        lowerFixedTables (F := F) fixedMaps logBlowup ++
        lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
          (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy) := rfl

/-- AIR row satisfaction of a policy-retuned compiled circuit is equivalent to every
constraint of the uncompiled `CircuitInput` vanishing on the row. -/
theorem circuitRowSatisfied_retuneWithPolicy_compile_iff [Ring F] [DecidableEq F]
    (inp : CircuitInput F) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) (r : Nat) :
    CircuitRowSatisfied
        (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr r ↔
      ∀ e ∈ inp.constraints, tr.evalExpr r e = 0 := by
  have hcons :
      (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp).constraints =
      (compileRetune logBlowup extDegree inp).constraints :=
    (retuneWithPolicy_vs_retune_metadata (compileCircuit inp extDegree)
      (2 ^ logBlowup) extDegree isZk numQueries policy).2.2.2.1
  have hiff :
      CircuitRowSatisfied (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr r ↔
      CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr r := by
    simp only [CircuitRowSatisfied, hcons]
  exact hiff.trans (circuitRowSatisfied_retune_compile_iff inp logBlowup extDegree tr r)

/-- Policy-aware compilation and retuning preserve the exact per-row LogUp ledger
for any `isZk`, `numQueries`, and `LookupGroupPolicy`. -/
theorem circuitRowLedger_retuneWithPolicy_compile_eq [Field F] [DecidableEq F]
    (inp : CircuitInput F) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) (r : Nat) :
    circuitRowLedger
        (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr r =
      (inp.lookups.map (airLookupLedger tr r)).sum := by
  unfold circuitRowLedger compileRetuneWithPolicy
  have hperm :
      (retuneWithPolicy (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree
        isZk numQueries policy).lookups.Perm inp.lookups := by
    simpa [compileCircuit] using
      (retuneWithPolicy_lookups_perm (compileCircuit inp extDegree)
        (2 ^ logBlowup) extDegree isZk numQueries policy).1
  exact (hperm.map (airLookupLedger tr r)).sum_eq

theorem circuitLedger_retuneWithPolicy_compile_eq [Field F] [DecidableEq F]
    (inp : CircuitInput F) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) :
    circuitLedger
        (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr =
      circuitLedger (compileRetune logBlowup extDegree inp) tr := by
  unfold circuitLedger
  congr 1
  apply List.map_congr_left
  intro r _
  rw [circuitRowLedger_retuneWithPolicy_compile_eq, circuitRowLedger_retune_compile_eq]

/-- Trace-wide `CircuitAirSatisfied` over `lowerFullSystemWithPolicy` is equivalent
to `CircuitAirSatisfied` over `lowerFullSystem` for every `isZk`, `numQueries`, and `policy`. -/
theorem lowerFullSystemWithPolicy_air_iff [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.Forall₂ CircuitAirSatisfied
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy) traces ↔
      List.Forall₂ CircuitAirSatisfied
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout) traces := by
  have hrel := lowerFullSystemWithPolicy_forall₂_lowerFullSystem callableId plan fixedMaps
    romWidths logBlowup segmented extDegree romLayout isZk numQueries policy
  have go : ∀ {cs₁ cs₂ : List (CompiledCircuit F)} {trs : List (CircuitTrace F)},
      List.Forall₂ (fun c₁ c₂ => c₁.constraints = c₂.constraints) cs₁ cs₂ →
      (List.Forall₂ CircuitAirSatisfied cs₁ trs ↔ List.Forall₂ CircuitAirSatisfied cs₂ trs) := by
    intro cs₁ cs₂ trs hr
    induction hr generalizing trs with
    | nil =>
        cases trs <;> simp
    | @cons c₁ c₂ _ _ hc _ ih =>
        cases trs with
        | nil => simp
        | cons tr rest =>
            simp only [List.forall₂_cons]
            have heq : CircuitAirSatisfied c₁ tr ↔ CircuitAirSatisfied c₂ tr := by
              simp only [CircuitAirSatisfied, CircuitRowSatisfied, hc]
            exact and_congr heq (ih (trs := rest))
  exact go (hrel.imp fun _ _ h => h.2.2.2.1)

/-- The combined circuit LogUp ledgers of `lowerFullSystemWithPolicy` are identical
to those of `lowerFullSystem` for every `isZk`, `numQueries`, and `policy`. -/
theorem lowerFullSystemWithPolicy_ledger_eq [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.zipWith circuitLedger
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy) traces =
      List.zipWith circuitLedger
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout) traces := by
  have hrel := lowerFullSystemWithPolicy_forall₂_lowerFullSystem callableId plan fixedMaps
    romWidths logBlowup segmented extDegree romLayout isZk numQueries policy
  have go : ∀ {cs₁ cs₂ : List (CompiledCircuit F)} {trs : List (CircuitTrace F)},
      List.Forall₂ (fun c₁ c₂ => c₁.lookups.Perm c₂.lookups) cs₁ cs₂ →
      List.zipWith circuitLedger cs₁ trs = List.zipWith circuitLedger cs₂ trs := by
    intro cs₁ cs₂ trs hr
    induction hr generalizing trs with
    | nil =>
        cases trs <;> rfl
    | @cons c₁ c₂ _ _ hperm _ ih =>
        cases trs with
        | nil => rfl
        | cons tr rest =>
            simp only [List.zipWith_cons_cons]
            congr 1
            · unfold circuitLedger circuitRowLedger
              congr 1
              apply List.map_congr_left
              intro r _
              exact (hperm.map (airLookupLedger tr r)).sum_eq
            · exact ih
  exact go (hrel.imp fun _ _ h => h.2.2.2.2.2)

/-- `systemLookupBudget` is invariant across `isZk`, `numQueries`, and `LookupGroupPolicy`. -/
theorem lowerFullSystemWithPolicy_budget_eq [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    systemLookupBudget
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy) traces =
      systemLookupBudget
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout) traces := by
  unfold systemLookupBudget
  congr 1
  congr 1
  have hrel := lowerFullSystemWithPolicy_forall₂_lowerFullSystem callableId plan fixedMaps
    romWidths logBlowup segmented extDegree romLayout isZk numQueries policy
  have go : ∀ {cs₁ cs₂ : List (CompiledCircuit F)} {trs : List (CircuitTrace F)},
      List.Forall₂ (fun c₁ c₂ => c₁.lookups.Perm c₂.lookups) cs₁ cs₂ →
      List.zipWith (fun c tr => tr.height * c.lookups.length) cs₁ trs =
      List.zipWith (fun c tr => tr.height * c.lookups.length) cs₂ trs := by
    intro cs₁ cs₂ trs hr
    induction hr generalizing trs with
    | nil => cases trs <;> rfl
    | @cons c₁ c₂ _ _ hperm _ ih =>
        cases trs with
        | nil => rfl
        | cons tr rest =>
            simp only [List.zipWith_cons_cons, hperm.length_eq]
            exact congrArg _ ih
  exact go (hrel.imp fun _ _ h => h.2.2.2.2.2)

/-- Policy- and ZK-aware counterpart of `LoweredSystemSatisfied` over
`lowerFullSystemWithPolicy` (supporting `v6-zk` and `LookupGroupPolicy.friAware`). -/
structure LoweredSystemSatisfiedWithPolicy [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F)) : Prop where
  airOk : List.Forall₂ CircuitAirSatisfied
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy)
    traces
  fixedValid : FixedTablesValid source callableId
    (lowerFixedTables (F := F) fixedMaps logBlowup)
    (tblTracesOf callableId plan fixedMaps logBlowup traces)
  enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true
  boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F)
  logupBalanced :
    Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
            extDegree romLayout isZk numQueries policy)
          traces).sum +
        Finsupp.single (encode callableId root) 1 +
        boundaryLedger) = 0

/-- Exact equivalence between `LoweredSystemSatisfiedWithPolicy` and `LoweredSystemSatisfied`. -/
theorem loweredSystemSatisfiedWithPolicy_iff [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F)) :
    LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy root boundaryLedger traces ↔
      LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout root boundaryLedger traces := by
  have hair := lowerFullSystemWithPolicy_air_iff callableId plan fixedMaps romWidths
    logBlowup segmented extDegree romLayout isZk numQueries policy traces
  have hled := lowerFullSystemWithPolicy_ledger_eq callableId plan fixedMaps romWidths
    logBlowup segmented extDegree romLayout isZk numQueries policy traces
  constructor
  · intro h
    exact ⟨hair.mp h.airOk, h.fixedValid, h.enablesOk, h.boundaryOk, hled ▸ h.logupBalanced⟩
  · intro h
    exact ⟨hair.mpr h.airOk, h.fixedValid, h.enablesOk, h.boundaryOk, hled.symm ▸ h.logupBalanced⟩

end S708

/-! ## Section 3 (`S7-05`): Segmented Stage-2, `EvalFnBounded` Headlines & Multi-Shard `MEMSEG` Closure -/

section S705

/-! ### Reusable Core: Memory Validity, Provider Coverage & `checkMemo` from Balanced `FnRow`s -/

section FnRowCore

variable {F : Type} [Field F] [DecidableEq F]

/-- Every active `FnRow` in a balanced multi-circuit system has all enabled memory lookups
present in `Erasure.rawROM rom` (factored out for single-shard, multi-shard, and vectorized reuse). -/
theorem fnRows_memory_valid {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (root : Circuit.Message F)
    (fnRows : List (FnRow F plan))
    (hfnHolds : ∀ row ∈ fnRows, row.Holds callableId)
    (tblLed : Ledger F)
    (htblSupp : ∀ t, tblLed t ≠ 0 → t ∈ source.mapClaims.map (encode callableId))
    (rom : WidthROM F) (romLed : Ledger F)
    (hromSupp : ∀ t, romLed t ≠ 0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨ t.head? = some (memsegTag : F))
    (boundaryLedger : Ledger F)
    (hboundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F))
    (hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum + tblLed + romLed +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound)
    (hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true) :
    ∀ row ∈ fnRows, ∀ c a, row.activeChipAssign = some (c, a) →
      ∀ m ∈ (Activation.compile c).memory, MemoryLookup.Valid (Erasure.rawROM rom) a m := by
  have hshapedP : Shaped source (allChips plan) callableId root bound := Shaped.of_check hshaped
  have hcallNe0 : (Aiur.Tiling.Bridge.CALL : F) ≠ 0 := by simp [Aiur.Tiling.Bridge.CALL]
  have hromNe0 : (Aiur.Tiling.Bridge.ROM : F) ≠ 0 := by
    intro h; have := small Aiur.Tiling.Bridge.ROM (by simp [Aiur.Tiling.Bridge.ROM]; omega) h
    simp [Aiur.Tiling.Bridge.ROM] at this
  have hcallNeRom : (Aiur.Tiling.Bridge.CALL : F) ≠ (Aiur.Tiling.Bridge.ROM : F) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := Aiur.Tiling.Bridge.ROM)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) (by simp [Aiur.Tiling.Bridge.ROM]; omega) h
    simp [Aiur.Tiling.Bridge.CALL, Aiur.Tiling.Bridge.ROM] at this
  have hromNeMem : (Aiur.Tiling.Bridge.ROM : F) ≠ (memsegTag : F) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.ROM) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.ROM]; omega) htags h
    simp [Aiur.Tiling.Bridge.ROM, memsegTag] at this
  have hcallRom : ∀ (m : Message F) (e : F × WireValue F),
      trimZeros (encode callableId m) ≠ trimZeros (encodeRom e) := by
    intro m e heq
    have hh := trimZeros_head heq (by simp [encode]) hcallNe0
    simp [encodeRom] at hh
    exact hcallNeRom hh.symm
  have hromMem : ∀ (e : F × WireValue F) (u : List F), u.head? = some (memsegTag : F) →
      trimZeros (encodeRom e) ≠ trimZeros u := by
    intro e u hu heq
    have hh := trimZeros_head heq (by simp [encodeRom]) hromNe0
    rw [hu, Option.some.injEq] at hh
    exact hromNeMem hh.symm
  intro row hrow c a hact m hm henab
  set x := (m.address.denote a, m.value.map (Circuit.ArithExpr.denote a))
  set k := trimZeros (encodeRom x)
  have hbalK := congrArg (fun L : Ledger F => L k) hbal
  simp only [Finsupp.mapDomain_add, Aiur.Tiling.Grouped.mapDomain_list_sum, Finsupp.add_apply,
    Finsupp.coe_zero, Pi.zero_apply, Tiling.System.ledger_list_sum, List.map_map,
    Function.comp_def, Finsupp.mapDomain_single, Finsupp.single_apply,
    FnRow.trim_ledger_apply] at hbalK
  have hrecv0 : ∀ r' ∈ fnRows, r'.recvVal callableId k = 0 := by
    intro r' hr'
    by_contra hne
    obtain ⟨c', a', _, _, _, _, heq⟩ :=
      FnRow.active_of_recvVal_ne_zero callableId idOk (hfnHolds r' hr') hne
    exact hcallRom (c'.conclusion a') x heq
  have hfnSum : (fnRows.map fun r' => r'.recvVal callableId k + (r'.pushVals callableId k).sum).sum =
      (fnRows.flatMap fun r' => r'.pushVals callableId k).sum := by
    rw [Aiur.Tiling.Bridge.sum_flatMap']
    congr 1
    apply List.map_congr_left
    intro r' hr'
    rw [hrecv0 r' hr', zero_add]
  have htbl0 : Finsupp.mapDomain trimZeros tblLed k = 0 := by
    by_contra hne
    obtain ⟨u, hu, heq⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    obtain ⟨mc, _, rfl⟩ := List.mem_map.mp (htblSupp u hu)
    exact hcallRom mc x heq
  have hbnd0 : Finsupp.mapDomain trimZeros boundaryLedger k = 0 := by
    by_contra hne
    obtain ⟨u, hu, heq⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    exact hromMem x u (hboundaryOk u hu) heq.symm
  have hroot0 : trimZeros (encode callableId root) ≠ k := hcallRom root x
  simp only [hfnSum, htbl0, hbnd0, hroot0, ↓reduceIte, add_zero] at hbalK
  have hpushNe : (fnRows.flatMap fun r' => r'.pushVals callableId k).sum ≠ 0 := by
    apply Aiur.Tiling.Bridge.zero_one_sum small
    · intro v hv
      obtain ⟨r', hr', hv'⟩ := List.mem_flatMap.mp hv
      exact FnRow.pushVals_bits callableId idOk henables (hfnHolds r' hr') k v hv'
    · exact List.mem_flatMap.mpr ⟨row, hrow,
        FnRow.one_mem_pushVals_of_memory callableId idOk (hfnHolds row hrow) hact hm henab⟩
    · rw [List.length_flatMap]
      have hlenEq : (fnRows.map fun r' => (r'.pushVals callableId k).length).sum =
          (fnRows.map FnRow.pushCount).sum := by
        congr 1; apply List.map_congr_left; intro r' _; exact FnRow.pushVals_length callableId k r'
      omega
  have hromNe : Finsupp.mapDomain trimZeros romLed k ≠ 0 := by
    intro h0; rw [h0, add_zero] at hbalK; exact hpushNe hbalK
  obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hromNe
  rcases hromSupp u hu with ⟨e, he, rfl⟩ | hheadMem
  · have htypeM : m.value.type = .tuple (List.replicate m.value.words.length .field) ∧
        m.value.words.length < bound := by
      have hactSpec := FnRow.activeChipAssign_spec callableId (hfnHolds row hrow)
        (by
          cases row with
          | single _ _ _ =>
              simp only [FnRow.activeChipAssign] at hact
              split_ifs at hact with h1
              simp [FnRow.isActive, h1]
          | group _ _ _ =>
              simp only [FnRow.activeChipAssign] at hact
              split_ifs at hact with h1
              simp [FnRow.isActive, h1])
      obtain ⟨c1, a1, hact1, hc1In, _, _⟩ := hactSpec
      rw [hact] at hact1
      simp only [Option.some.injEq, Prod.mk.injEq] at hact1
      obtain ⟨rfl, rfl⟩ := hact1
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact ⟨hshapedP.memory c hc1In m0 hm0, hmemWidth c hc1In m0 hm0⟩
    have hone := trimZeros_eq_iff.mp eu 1
    rw [Aiur.Tiling.Grouped.encodeRom_getD_one, Aiur.Tiling.Grouped.encodeRom_getD_one] at hone
    have hwlen : e.2.words.length = x.2.words.length :=
      small.inj (hromEntryWidth e he) (by simpa [x, WireValue.map] using htypeM.2) hone
    have hsame : encodeRom e = encodeRom x :=
      trimZeros_inj_of_length (by simp [encodeRom, hwlen]) eu
    simp only [encodeRom, List.cons.injEq] at hsame
    obtain ⟨_, _, haddr, hwords⟩ := hsame
    have heq : e = x := by
      obtain ⟨ea, ev⟩ := e
      have hty : ev.type = .tuple (List.replicate ev.words.length .field) :=
        Aiur.Tiling.WideStage.rawROM_packed rom (ea, ev) he
      cases ev
      simp only [x, WireValue.map, WireValue.mk.injEq, Prod.mk.injEq] at *
      refine ⟨haddr, ?_, hwords⟩
      rw [hty, htypeM.1, hwords]; simp
    rw [← heq]; exact he
  · exact absurd eu.symm (hromMem x u hheadMem)

/-- Every non-static required claim (the public `root` or any premise of an active `FnRow`)
has an active provider in `fnRows` (factored out for single-shard, multi-shard, and vectorized reuse). -/
theorem fnRows_provider_exists {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (root : Circuit.Message F)
    (fnRows : List (FnRow F plan))
    (hfnHolds : ∀ row ∈ fnRows, row.Holds callableId)
    (tblLed : Ledger F)
    (htblSupp : ∀ t, tblLed t ≠ 0 → t ∈ source.mapClaims.map (encode callableId))
    (rom : WidthROM F) (romLed : Ledger F)
    (hromSupp : ∀ t, romLed t ≠ 0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨ t.head? = some (memsegTag : F))
    (boundaryLedger : Ledger F)
    (hboundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F))
    (hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum + tblLed + romLed +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true) :
    ∀ {q : Message F}, ¬ source.MapClaim q →
      (q = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        q ∈ (Activation.compile c).requirements a) →
      ∃ row ∈ fnRows, ∃ c a, row.isActive = true ∧ row.activeChipAssign = some (c, a) ∧
        (Activation.compile c).conclusion a = q := by
  have hshapedP : Shaped source (allChips plan) callableId root bound := Shaped.of_check hshaped
  have hcallNe0 : (Aiur.Tiling.Bridge.CALL : F) ≠ 0 := by simp [Aiur.Tiling.Bridge.CALL]
  have hcallNeRom : (Aiur.Tiling.Bridge.CALL : F) ≠ (Aiur.Tiling.Bridge.ROM : F) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := Aiur.Tiling.Bridge.ROM)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) (by simp [Aiur.Tiling.Bridge.ROM]; omega) h
    simp [Aiur.Tiling.Bridge.CALL, Aiur.Tiling.Bridge.ROM] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : F) ≠ (memsegTag : F) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) htags h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have hcallRom : ∀ (m : Message F) (e : F × WireValue F),
      trimZeros (encode callableId m) ≠ trimZeros (encodeRom e) := by
    intro m e heq
    have hh := trimZeros_head heq (by simp [encode]) hcallNe0
    simp [encodeRom] at hh
    exact hcallNeRom hh.symm
  have hcallMem : ∀ (m : Message F) (u : List F), u.head? = some (memsegTag : F) →
      trimZeros (encode callableId m) ≠ trimZeros u := by
    intro m u hu heq
    have hh := trimZeros_head heq (by simp [encode]) hcallNe0
    rw [hu, Option.some.injEq] at hh
    exact hcallNeMem hh.symm
  intro q hnotStatic hreq
  have hchipOfAct : ∀ {row : FnRow F plan} {c : Chip F} {a : Nat → F},
      row.activeChipAssign = some (c, a) → c ∈ allChips plan := by
    intro row c a hact
    cases row with
    | single c' hc' w =>
        simp only [FnRow.activeChipAssign] at hact
        split_ifs at hact
        simp only [Option.some.injEq, Prod.mk.injEq] at hact
        exact hact.1 ▸ List.mem_append_left _ hc'
    | group p hp w =>
        simp only [FnRow.activeChipAssign] at hact
        split_ifs at hact
        cases hf : p.checked.layout.members.find? (fun n => decide (w n.selector = 1)) with
        | none => simp [hf] at hact
        | some mem =>
            simp only [hf, Option.some.injEq, Prod.mk.injEq] at hact
            exact hact.1 ▸ Aiur.Tiling.Grouped.origin_allChips plan hp
              (List.mem_of_find?_eq_some hf)
  have hqChan : q.channel ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root := by
    rcases hreq with rfl | ⟨row, _, c, a, hact, hq⟩
    · simp [Aiur.Tiling.Bridge.channels]
    · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
      simp only [Aiur.Tiling.Bridge.channels, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr ⟨c, hchipOfAct hact, s, hs, rfl⟩))
  have hchipShape : ∀ c ∈ allChips plan, c.name = q.channel →
      Erasure.messageShape q = Erasure.signature c := by
    intro c hc hname
    rcases hreq with rfl | ⟨_, _, c0, _, hact0, hq⟩
    · exact hshapedP.rootChip c hc hname
    · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
      rw [Aiur.Tiling.Bridge.message_shape]
      exact hshapedP.calls c0 (hchipOfAct hact0) s hs c hc hname
  have hmapShape : ∀ mc ∈ source.mapClaims, mc.channel = q.channel →
      Erasure.messageShape mc = Erasure.messageShape q := by
    intro mc hmc hname
    rcases hreq with rfl | ⟨_, _, c0, _, hact0, hq⟩
    · exact hshapedP.rootMaps mc hmc hname
    · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
      rw [Aiur.Tiling.Bridge.message_shape]
      exact hshapedP.maps c0 (hchipOfAct hact0) s hs mc hmc hname
  have hidEq : ∀ x ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root,
      ∀ y ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root,
      (callableId x : F) = (callableId y : F) → x = y := fun x hx y hy h =>
    hshapedP.ids x hx y hy (small.inj (hshapedP.idBound x hx) (hshapedP.idBound y hy) h)
  set k := trimZeros (encode callableId q)
  have hbalK := congrArg (fun L : Ledger F => L k) hbal
  simp only [Finsupp.mapDomain_add, Aiur.Tiling.Grouped.mapDomain_list_sum, Finsupp.add_apply,
    Finsupp.coe_zero, Pi.zero_apply, Tiling.System.ledger_list_sum, List.map_map,
    Function.comp_def, Finsupp.mapDomain_single, Finsupp.single_apply,
    FnRow.trim_ledger_apply] at hbalK
  have htbl0 : Finsupp.mapDomain trimZeros tblLed k = 0 := by
    by_contra hne
    obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp (htblSupp u hu)
    have hids := trimZeros_eq_iff.mp eu 1
    rw [Aiur.Tiling.Grouped.encode_getD_one, Aiur.Tiling.Grouped.encode_getD_one] at hids
    have hsame : mc.channel = q.channel := hidEq _ (by
      simp only [Aiur.Tiling.Bridge.channels, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨mc, hmc, rfl⟩)) _ hqChan hids
    have hsh := hmapShape mc hmc hsame
    have heqT := trimZeros_inj_of_length (Aiur.Tiling.Grouped.encode_length callableId hsh) eu
    exact hnotStatic (Aiur.Tiling.Bridge.encode_inj heqT hsame hsh ▸ hmc)
  have hrom0 : Finsupp.mapDomain trimZeros romLed k = 0 := by
    by_contra hne
    obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    rcases hromSupp u hu with ⟨e, _, rfl⟩ | hmem
    · exact hcallRom q e eu.symm
    · exact hcallMem q u hmem eu.symm
  have hbnd0 : Finsupp.mapDomain trimZeros boundaryLedger k = 0 := by
    by_contra hne
    obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    exact hcallMem q u (hboundaryOk u hu) eu.symm
  rw [htbl0, hrom0, hbnd0, add_zero, add_zero, add_zero] at hbalK
  have hsplit :
      (fnRows.map fun r' => r'.recvVal callableId k + (r'.pushVals callableId k).sum).sum =
      (fnRows.map fun r' => r'.recvVal callableId k).sum +
        (fnRows.map fun r' => (r'.pushVals callableId k).sum).sum := by
    rw [← List.sum_map_add]
  rw [hsplit] at hbalK
  have hySum : ((fnRows.flatMap fun r' => r'.pushVals callableId k) ++
      [if trimZeros (encode callableId root) = k then (1 : F) else 0]).sum ≠ 0 := by
    apply Aiur.Tiling.Bridge.zero_one_sum small
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨r', hr', hv'⟩ := List.mem_flatMap.mp hv
        exact FnRow.pushVals_bits callableId idOk henables (hfnHolds r' hr') k v hv'
      · simp only [List.mem_singleton] at hv
        split_ifs at hv <;> simp [hv]
    · rcases hreq with rfl | ⟨row, hrow, c, a, hact, hq⟩
      · simp [k]
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨row, hrow,
          FnRow.one_mem_pushVals_of_requirement callableId idOk (hfnHolds row hrow) hact hq⟩)
    · rw [List.length_append, List.length_flatMap, List.length_singleton]
      have hlenEq : (fnRows.map fun r' => (r'.pushVals callableId k).length).sum =
          (fnRows.map FnRow.pushCount).sum := by
        congr 1; apply List.map_congr_left; intro r' _; exact FnRow.pushVals_length callableId k r'
      omega
  rw [List.sum_append, List.sum_singleton, Aiur.Tiling.Bridge.sum_flatMap'] at hySum
  have hrecvNe : (fnRows.map fun r' => r'.recvVal callableId k).sum ≠ 0 := by
    intro h0
    apply hySum
    rw [h0, zero_add] at hbalK
    linear_combination hbalK
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hrecvNe
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
  obtain ⟨c, a, hisAct, hact, hcIn, _, henc⟩ :=
    FnRow.active_of_recvVal_ne_zero callableId idOk (hfnHolds row hrow) hne
  have hids := trimZeros_eq_iff.mp henc 1
  rw [Aiur.Tiling.Grouped.encode_getD_one, Aiur.Tiling.Grouped.encode_getD_one] at hids
  have hcChan : c.name ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root := by
    simp only [Aiur.Tiling.Bridge.channels, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨c, hcIn, rfl⟩))
  have hsame : c.name = q.channel := hidEq _ hcChan _ hqChan (by simpa [Chip.conclusion] using hids)
  have hsh : Erasure.messageShape (c.conclusion a) = Erasure.messageShape q := by
    rw [Aiur.Tiling.Bridge.conclusion_shape]
    exact (hchipShape c hcIn hsame).symm
  have hconc : c.conclusion a = q :=
    Aiur.Tiling.Bridge.encode_inj
      (trimZeros_inj_of_length (Aiur.Tiling.Grouped.encode_length callableId hsh) henc) hsame hsh
  exact ⟨row, hrow, c, a, hisAct, hact, by rw [Activation.conclusion_eq]; exact hconc⟩

/-- General `FnRow`-to-`Grouping.Plan.checkMemo` reconstruction theorem (reused by multi-shard
`MEMSEG` closure and arbitrary multi-batch compositions). -/
theorem fnRows_balanced_implies_checkMemo {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (activated : plan.WellFormedActivation) (names : (circuitNames plan).Nodup)
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (root : Circuit.Message F)
    (fnRows : List (FnRow F plan))
    (hfnHolds : ∀ row ∈ fnRows, row.Holds callableId)
    (tblLed : Ledger F)
    (htblSupp : ∀ t, tblLed t ≠ 0 → t ∈ source.mapClaims.map (encode callableId))
    (rom : WidthROM F) (romLed : Ledger F)
    (hromSupp : ∀ t, romLed t ≠ 0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨ t.head? = some (memsegTag : F))
    (boundaryLedger : Ledger F)
    (hboundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F))
    (hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum + tblLed + romLed +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound)
    (hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true)
    (hctx : source.checkContext (Erasure.rawROM rom) root = .ok ()) :
    ∃ wrows : List (WeightedRow F),
      wrows.length ≤ fnRows.length ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  classical
  have hmemValid := fnRows_memory_valid callableId idOk plan henables root fnRows hfnHolds
    tblLed htblSupp rom romLed hromSupp boundaryLedger hboundaryOk hbal small htags
    hpushLenBound hromEntryWidth hmemWidth hshaped
  have hprovider : ∀ {q : Message F}, ¬ source.MapClaim q →
      (q = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        q ∈ (Activation.compile c).requirements a) →
      ∃ row ∈ fnRows, ∃ c a, row.isActive = true ∧ row.activeChipAssign = some (c, a) ∧
        (Activation.compile c).conclusion a = q := fun hns hr =>
    fnRows_provider_exists callableId idOk plan henables root fnRows hfnHolds
      tblLed htblSupp rom romLed hromSupp boundaryLedger hboundaryOk hbal small htags
      hpushLenBound hshaped hns hr
  let actives := fnRows.filter FnRow.isActive
  have hactMem : ∀ r ∈ actives, r ∈ fnRows ∧ r.isActive = true := fun r hr => by
    simpa [actives] using hr
  let claimsOf : FnRow F plan → RuleClaims (Message F) := fun row =>
    match row.activeChipAssign with
    | some (c, a) => ((Activation.compile c).conclusion a, (Activation.compile c).requirements a)
    | none => (root, [])
  let physRowOf : FnRow F plan → Circuit.Row F
    | .single c _ w => Row.ofAssignment c.name (c.numVars + 1) w
    | .group p _ w => Row.ofAssignment p.checked.layout.name p.checked.layout.width w
  have hinspectAct : ∀ row ∈ actives,
      plan.inspectRow (Erasure.rawROM rom) (physRowOf row) = .ok (some (claimsOf row)) := by
    intro row hrow
    obtain ⟨hmem, hisAct⟩ := hactMem row hrow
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
          Aiur.Tiling.Bridge.find_single plan hc', hchk, hsel1, ↓reduceIte]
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
            have hvalid : Scalar.Circuit.Satisfies p.checked.layout.constraints w :=
              fun q hq => hfnHolds _ hmem q (List.mem_append_left _ hq)
            exact group_inspect plan names hp hmIn hvalid hisAct hsel hmemRow
  let rules := actives.map claimsOf
  let static : Message F → Bool := fun c => decide (source.MapClaim c)
  let weighted := Balance.weigh (Balance.required static root rules) rules
  have hfst : weighted.map Prod.fst = actives.map claimsOf := Balance.weigh_rules _ _
  have hlenW : weighted.length = actives.length := by
    simpa using congrArg List.length hfst
  have hweighOk : ∀ x ∈ actives.zip weighted,
      plan.weigh (Erasure.rawROM rom) ⟨physRowOf x.1, x.2.2⟩ = .ok (some x.2) := by
    intro x hx
    have hr := (List.of_mem_zip hx).1
    have hcl := Aiur.Tiling.Bridge.zip_fst claimsOf actives weighted hfst x hx
    simp only [Grouping.Plan.weigh, hinspectAct x.1 hr]
    rw [show x.2 = (x.2.1, x.2.2) from rfl, hcl]
  let wrows : List (WeightedRow F) := (actives.zip weighted).map fun x => ⟨physRowOf x.1, x.2.2⟩
  have hmapped : wrows.mapM (plan.weigh (Erasure.rawROM rom)) = .ok (weighted.map some) := by
    have := Aiur.Tiling.Bridge.mapM_map_ok (actives.zip weighted)
      (fun x => (⟨physRowOf x.1, x.2.2⟩ : WeightedRow F))
      (plan.weigh (Erasure.rawROM rom)) (fun x => some x.2) hweighOk
    rw [this, show (fun x : FnRow F plan × (RuleClaims (Message F) × Int) => some x.2) =
      some ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by omega)]
  have hactOut : Grouping.activeRules (weighted.map some) = weighted := by
    simp [Grouping.activeRules, List.filterMap_map]
  have hcovered : ∀ claim ∈ Balance.required static root rules, ∃ rule ∈ rules, rule.1 = claim := by
    intro claim hclaim
    simp only [Balance.required, List.mem_filter, Bool.not_eq_true', static,
      decide_eq_false_iff_not] at hclaim
    obtain ⟨hmemC, hnotStatic⟩ := hclaim
    have hreq : claim = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        claim ∈ (Activation.compile c).requirements a := by
      rcases List.mem_cons.mp hmemC with rfl | hmemC
      · exact Or.inl rfl
      · obtain ⟨rule, hrule, hcl⟩ := List.mem_flatMap.mp hmemC
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrule
        obtain ⟨hrIn, hrAct⟩ := hactMem row hrow
        obtain ⟨c, a, hact, _, _, _⟩ := FnRow.activeChipAssign_spec callableId (hfnHolds row hrIn) hrAct
        simp only [claimsOf, hact] at hcl
        exact Or.inr ⟨row, hrIn, c, a, hact, hcl⟩
    obtain ⟨row, hrow, c, a, hisAct, hact, hconc⟩ := hprovider hnotStatic hreq
    refine ⟨claimsOf row, List.mem_map.mpr ⟨row, ?_, rfl⟩, by simp [claimsOf, hact, hconc]⟩
    exact List.mem_filter.mpr ⟨hrow, hisAct⟩
  refine ⟨wrows, ?_, ?_⟩
  · have hlenLe : actives.length ≤ fnRows.length := List.length_filter_le _ _
    simp only [wrows, List.length_map, List.length_zip, hlenW, min_self]
    exact hlenLe
  · have hzero := Balance.weigh_balanced (static := static) (root := root) hcovered
    simp only [Grouping.Plan.checkMemo, hctx, hmapped, hactOut]
    simp only [weighted]
    simp only [static] at hzero ⊢
    simp only [hzero, ↓reduceIte]

end FnRowCore

/-! ### Segmented `checkMemo`, Stage-2 & `EvalFnBounded` Headlines (Goldilocks) -/

section GoldilocksS705

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- **End-to-End CheckDepthPlan + Memo Bridge (Segmented Goldilocks, Full Modulus):**
Delivers `(DepthCertified ∧ cfg.bits ≤ 24 ∧ WellFormedActivation) ∧ rom.Valid ∧
∃ wrows, wrows.length ≤ totalRows fnTraces ∧ wrows.length ≤ maxBatchRows ∧
plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()` for `segmented = true` with
`memsegPreambleLedger`. -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks
    {source : Generic.Source GF} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message GF)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (WeightedRow GF),
      wrows.length ≤ totalRows (fnTracesOf callableId plan traces) ∧
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_segmented_zmod goldilocks_sixteen_lt_modulus callableId idOk plan
      fixedMaps romWidths hndRom hromWidths logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf)
      traces hsat goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget
      hromWidths hmemWidth hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen, hlen.trans hrowsBound, hchecked⟩

/-- **Full Stage-2 Grouped Rational LogUp → Call-Depth-Bounded Source Evaluation (Standalone Goldilocks):**
Concludes `Generic.OpenSource.EvalFnBounded` (with explicit call-depth bound derived from
`totalRows (fnTracesOf ...) ≤ maxBatchRows`) + `Represents` + `rom.Valid`, directly
composable into `IxVMCertChain` and `BigNatChainBridge`! -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbal⟩
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth
      hshaped hctx
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside (hlen.trans hrowsBound)
      hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

/-- **Full Stage-2 Grouped Rational LogUp → Call-Depth-Bounded Source Evaluation (Segmented Goldilocks with `MEMSEG` Preamble):**
Starts directly from retuned Stage-2 rational LogUp constraints (`CircuitStage2Satisfied`)
in segmented mode (`segmented = true`, `memsegPreambleLedger`), concludes
`Generic.OpenSource.EvalFnBounded` + `Represents` + `rom.Valid`! -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside hbound hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

/-- **Full Stage-2 Grouped Rational LogUp → Source Evaluation (Segmented Goldilocks):**
Unbounded `prepared.EvalFn` corollary of
`lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`. -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨hromValid, value, heap, heval, hrep⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf
      hdisj traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden
      hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨hromValid, value, heap, ⟨entry, selected, heval.toEvalFn⟩, hrep⟩

/-! ### Policy-Parametric Goldilocks End-to-End Headlines (`S7-08`: `isZk = true` & `LookupGroupPolicy.friAware`) -/

/-- **Policy- & ZK-Aware Stage-2 Grouped Rational LogUp → Source Evaluation (Standalone Goldilocks):**
Covers both `v6-zk` (`isZk = true`) and `LookupGroupPolicy.friAware` / `friAwareWeighted`
over `MultiStarkSpec.lowerFullSystemWithPolicy`. -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbalP : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbalP⟩
  have hsat := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths logBlowup
    false extDegree romLayout isZk numQueries policy root 0 traces).mp hsatP
  have hbud : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus := by
    rwa [← lowerFullSystemWithPolicy_budget_eq callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy traces]
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbud hromWidths hmemWidth
      hshaped hctx
  exact ⟨hromValid,
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected hromValid signed rooted outside (hlen.trans hrowsBound) hchecked
      arguments decoded⟩

/-- **Policy- & ZK-Aware Stage-2 Segmented Call-Depth-Bounded Soundness (Goldilocks):**
Covers `v6-zk` (`isZk = true`) AND `LookupGroupPolicy.friAware` in segmented mode
(`segmented = true`, `memsegPreambleLedger`), concluding `Generic.OpenSource.EvalFnBounded`. -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbalP : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbalP⟩
  have hsat := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths logBlowup
    true extDegree romLayout isZk numQueries policy root (memsegPreambleLedger romWidths ivlsOf)
    traces).mp hsatP
  have hbud : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus := by
    rwa [← lowerFullSystemWithPolicy_budget_eq callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy traces]
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hrowsBound hbud hromCnt hromWidths hmemWidth hshaped hctxEmpty
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside hbound hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

end GoldilocksS705

/-! ### Multi-Shard `MEMSEG` Closure (`ShardWitness`, `ShardBatch`) -/

section MultiShard

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- Per-shard AIR traces and Stage-2 rational LogUp accumulators for a segmented Multi-STARK batch. -/
structure ShardWitness (F K : Type) where
  traces : List (CircuitTrace F)
  acc : Nat → Nat → Nat → K
  accInitial : Nat → K
  accFinal : Nat → K

/-- Total Stage-2 rational LogUp accumulator delta across all circuits of one shard. -/
def ShardWitness.logUpSum {F K : Type} [AddCommMonoid K] [Sub K] (numCircuits : Nat)
    (s : ShardWitness F K) : K :=
  ((List.range numCircuits).map fun i => s.accFinal i - s.accInitial i).sum

/-- Total circuit LogUp ledger of one shard. -/
noncomputable def ShardWitness.ledger {F K : Type} [Field F]
    (circuits : List (CompiledCircuit F)) (s : ShardWitness F K) : Ledger F :=
  (List.zipWith circuitLedger circuits s.traces).sum

/-- Merged `WidthROM F` obtained by concatenating per-shard extracted ROM entries across all shards. -/
def mergeShardWidthROM {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (romLayout : RomLayout)
    (shards : List (ShardWitness F K)) : WidthROM F :=
  ⟨shards.flatMap fun s =>
    (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup s.traces)).entries⟩

/-- Per-width ROM entries concatenated across all shards at ROM-width index `i`. -/
def mergeShardWidthEntries {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (romLayout : RomLayout)
    (shards : List (ShardWitness F K)) (i : Nat) (hi : i < romWidths.length) :
    List (F × List F) :=
  shards.flatMap fun s =>
    let romTrs := romTracesOf callableId plan fixedMaps logBlowup s.traces
    match romTrs[i]? with
    | some tr => extractRomEntries romWidths[i] romLayout tr
    | none => []

/-- Total physical function rows summed across all shards. -/
def totalShardsRows {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (shards : List (ShardWitness F K)) : Nat :=
  (shards.map fun s => totalRows (fnTracesOf callableId plan s.traces)).sum

/-- Total lookup budget across all shards (`1 + ∑_s ∑_i H_{s,i} * L_i`). -/
def multiShardLookupBudget {F K : Type}
    (circuits : List (CompiledCircuit F)) (shards : List (ShardWitness F K)) : Nat :=
  1 + (shards.map fun s =>
    (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits s.traces).sum).sum

/-- **Multi-Shard Segmented Proof Bundle (`ShardBatch`):**
Each shard satisfies AIR constraints, `FixedTablesValid`, and `CircuitStage2Satisfied` on the
shared segmented compiled circuits, while the cross-shard Stage-2 rational sums close against
the public root claim and global sorted disjoint `MEMSEG` preamble intervals (allowing arbitrary
cross-shard `MEMSEG` boundary handoffs to cancel automatically across shards). -/
structure ShardBatch {F K : Type} [Field F] [DecidableEq F] [Field K]
    {source : Circuit.System F} {id : String → Except String Nat}
    (embed : F →+* K) (β γ : K)
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (ivlsOf : Nat → List (Nat × Nat))
    (shards : List (ShardWitness F K)) : Prop where
  airOk : ∀ s ∈ shards,
    List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      s.traces
  fixedValid : ∀ s ∈ shards,
    FixedTablesValid source callableId
      (lowerFixedTables (F := F) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup s.traces)
  enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true
  stage2Ok : ∀ s ∈ shards,
    ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      ∀ (hsi : i < s.traces.length),
        CircuitStage2Satisfied embed β γ
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout)[i]
          s.traces[i] (s.acc i) (s.accInitial i) (s.accFinal i)
  hclose :
    (shards.map (ShardWitness.logUpSum
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout).length)).sum +
      (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
      ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0

/-- Per-shard AIR slice split helper (does not require per-shard LogUp balance). -/
private theorem shard_air_split {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {traces : List (CircuitTrace F)}
    (hair : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
      traces) :
    let fnCs := (lowerPlanFunctionsOrdered callableId plan).map (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := fnTracesOf callableId plan traces
    let tblTrs := tblTracesOf callableId plan fixedMaps logBlowup traces
    let romTrs := romTracesOf callableId plan fixedMaps logBlowup traces
    List.Forall₂ CircuitAirSatisfied fnCs fnTrs ∧
    List.Forall₂ CircuitAirSatisfied tblCs tblTrs ∧
    List.Forall₂ CircuitAirSatisfied romCs romTrs ∧
    (List.zipWith circuitLedger
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
        traces).sum =
      (List.zipWith circuitLedger fnCs fnTrs).sum +
      (List.zipWith circuitLedger tblCs tblTrs).sum +
      (List.zipWith circuitLedger romCs romTrs).sum ∧
    (List.zipWith (fun c tr => tr.height * c.lookups.length) fnCs fnTrs).sum ≤
      (List.zipWith (fun c tr => tr.height * c.lookups.length)
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
        traces).sum := by
  dsimp only
  set fnIn := lowerPlanFunctionsOrdered callableId plan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set romIn := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  set cr := compileRetune (F := F) logBlowup extDegree
  have hfull :
      lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout =
      (fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr := by
    rw [lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout,
      List.map_append, List.map_append]
  rw [hfull] at hair
  obtain ⟨hFT, hRom⟩ := forall₂_append_left_split hair
  obtain ⟨hFn, hTbl⟩ := forall₂_append_left_split hFT
  have hlenFn : (fnIn.map cr).length = fnIn.length := List.length_map _
  have hlenTbl : (tblIn.map cr).length = tblIn.length := List.length_map _
  have hlenFT : (fnIn.map cr ++ tblIn.map cr).length = fnIn.length + tblIn.length := by
    simp [hlenFn, hlenTbl]
  have hfnEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).take (fnIn.map cr).length =
      fnTracesOf callableId plan traces := by
    unfold fnTracesOf
    rw [List.take_take, hlenFT, hlenFn, Nat.min_eq_left (Nat.le_add_right _ _)]
  have htblEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).drop (fnIn.map cr).length =
      tblTracesOf callableId plan fixedMaps logBlowup traces := by
    unfold tblTracesOf
    rw [List.drop_take, hlenFT, hlenFn, Nat.add_sub_cancel_left]
  have hromEq : traces.drop (fnIn.map cr ++ tblIn.map cr).length =
      romTracesOf callableId plan fixedMaps logBlowup traces := by
    unfold romTracesOf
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
  · rw [hfull, zipWith_append_left_split _ hlenAll, zipWith_append_left_split _ hlenFT',
      hfnEq, htblEq, hromEq, List.sum_append, List.sum_append]
    omega

/-- Cross-shard Stage-2 rational sum telescopes to `ledgerLogUpSum` of the summed trimmed ledger. -/
theorem multiShard_stage2_logup_eq_trimmed_sum {F K : Type} [Field F] [DecidableEq F] [Field K]
    (embed : F →+* K) (β γ : K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (ivlsOf : Nat → List (Nat × Nat))
    (shards : List (ShardWitness F K))
    (hbatch : ShardBatch embed β γ callableId plan fixedMaps romWidths logBlowup extDegree
      romLayout root ivlsOf shards) :
    let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout
    ledgerLogUpSum embed β γ
      (Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)) = 0 := by
  dsimp only
  set circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
    extDegree romLayout
  rw [ledgerLogUpSum_mapDomain_trimZeros, ledgerLogUpSum_add, ledgerLogUpSum_add,
    ledgerLogUpSum_single, map_one, one_mul, ledgerLogUpSum_list_sum, List.map_map]
  have hcongr : (shards.map (ledgerLogUpSum embed β γ ∘ ShardWitness.ledger circuits)) =
      shards.map (ShardWitness.logUpSum circuits.length) := by
    apply List.map_congr_left
    intro s hs
    simp only [Function.comp_apply, ShardWitness.ledger, ShardWitness.logUpSum,
      ledgerLogUpSum_list_sum]
    have hlen : s.traces.length = circuits.length := (hbatch.airOk s hs).length_eq.symm
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < circuits.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
      exact (circuitStage2_delta_eq_ledger embed β γ circuits[i] (s.traces[i]'(hlen ▸ hi))
        (s.acc i) (s.accInitial i) (s.accFinal i) (hbatch.stage2Ok s hs i hi (hlen ▸ hi))).symm
  rw [hcongr]
  exact hbatch.hclose

/-- **Multi-Shard `MEMSEG` Closure → Merged `WidthROM.Valid` + `Plan.checkMemo` + `EvalFnBounded` (Goldilocks):**
Given a `ShardBatch` of segmented Goldilocks shards with non-degenerate challenges `(β, γ)`,
global sorted disjoint `MEMSEG` intervals `ivlsOf`, total physical rows `≤ maxBatchRows`,
and per-width merged ROM entry count `+ 1 < modulus`:
1. The cross-shard merged `WidthROM GF` is `Valid` (via multi-shard `MEMSEG` cancellation);
2. Concatenating extracted active `WeightedRow`s across all shards yields a single accepted
   `plan.checkMemo (Erasure.rawROM mergedRom) root allRows = .ok ()` with
   `allRows.length ≤ totalShardsRows callableId plan shards ≤ maxBatchRows`;
3. Composing with `depth_grouped_activated_heap_sound_bounded_goldilocks` yields
   `Generic.OpenSource.EvalFnBounded` + `Represents`! -/
theorem multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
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
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (shards : List (ShardWitness GF K))
    (hbatch : ShardBatch embed β γ callableId plan fixedMaps romWidths logBlowup extDegree
      romLayout root ivlsOf shards)
    (hden :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalShardsRows callableId plan shards ≤ maxBatchRows)
    (hbudget : multiShardLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      shards < modulus)
    (hromCnt : ∀ (i : Nat) (hi : i < romWidths.length),
      (mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi).length + 1 < modulus)
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let mergedRom := mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout shards
    mergedRom.Valid ∧
    (∃ allRows : List (WeightedRow GF),
      allRows.length ≤ totalShardsRows callableId plan shards ∧
      allRows.length ≤ maxBatchRows ∧
      plan.checkMemo (Erasure.rawROM mergedRom) root allRows = .ok ()) ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalShardsRows callableId plan shards *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system mergedRom).decode
        compiled.specialized.program.enums) heap value result := by
  dsimp only
  set circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
    extDegree romLayout
  set fnCs := (lowerPlanFunctionsOrdered callableId plan).map (compileRetune logBlowup extDegree)
  set tblCs := (lowerFixedTables (F := GF) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)
  set romCs := (lowerRomCircuitsWithLayout (F := GF) romWidths true romLayout).map
    (compileRetune logBlowup extDegree)
  set mergedRom := mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout shards
  have hsum0 := multiShard_stage2_logup_eq_trimmed_sum embed β γ callableId plan fixedMaps
    romWidths logBlowup extDegree romLayout root ivlsOf shards hbatch
  have hbalTotal : Finsupp.mapDomain trimZeros
      ((shards.map (ShardWitness.ledger circuits)).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  -- Aggregate per-shard fnRows, tblLed, and romLed across all shards
  have hextractAll : ∀ (ss : List (ShardWitness GF K)),
      (∀ s ∈ ss, List.Forall₂ CircuitAirSatisfied circuits s.traces) →
      (∀ s ∈ ss, FixedTablesValid (Depth.system cfg physical.system) callableId
        (lowerFixedTables (F := GF) fixedMaps logBlowup)
        (tblTracesOf callableId plan fixedMaps logBlowup s.traces)) →
      ∃ (allFnRows : List (FnRow GF plan)) (allTblLed allRomLed : Ledger GF),
        allFnRows.length = totalShardsRows callableId plan ss ∧
        (∀ r ∈ allFnRows, r.Holds callableId) ∧
        (ss.map (ShardWitness.ledger circuits)).sum =
          (allFnRows.map (FnRow.ledger callableId)).sum + allTblLed + allRomLed ∧
        (allFnRows.map FnRow.pushCount).sum ≤
          (ss.map fun s => (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits s.traces).sum).sum ∧
        (∀ t, allTblLed t ≠ 0 →
          t ∈ (Depth.system cfg physical.system).mapClaims.map (encode callableId)) ∧
        (∀ t, allRomLed t ≠ 0 →
          (∃ e ∈ (Erasure.rawROM (mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout ss)).entries,
            t = encodeRom e) ∨
          t.head? = some (memsegTag : GF)) ∧
        (∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
          Finsupp.mapDomain trimZeros allRomLed (trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]) =
          (((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout ss i hi).filter
              fun e => decide (e.1 = x)).length : GF) -
          (((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout ss i hi).filter
              fun e => decide (e.1 = x - 1)).length : GF)) := by
    intro ss
    induction ss with
    | nil =>
        intro _ _
        refine ⟨[], 0, 0, rfl, (fun _ h => by cases h), by simp, Nat.zero_le _,
          (fun _ h => by simp at h), (fun _ h => by simp at h), fun i hi x => ?_⟩
        simp [mergeShardWidthEntries]
    | cons s rest ih =>
        intro hairS hfixS
        obtain ⟨fnRest, tblRest, romRest, hlenR, hholdsR, hledR, hpushR, htblR, hromR, hmemsegR⟩ :=
          ih (fun s' hs' => hairS s' (List.mem_cons_of_mem _ hs'))
            (fun s' hs' => hfixS s' (List.mem_cons_of_mem _ hs'))
        obtain ⟨hFnAir, hTblAir, hRomAir, hledS, hbudS⟩ :=
          shard_air_split (hairS s List.mem_cons_self)
        obtain ⟨fnS, hlenS, hholdsS, hfnLedS, hpushS⟩ :=
          FnRow.extract_fnRows callableId plan logBlowup extDegree
            (lowerPlanFunctionsOrdered callableId plan)
            (fnTracesOf callableId plan s.traces) (fun _ h => h) hFnAir
        set tblS := (List.zipWith circuitLedger tblCs
          (tblTracesOf callableId plan fixedMaps logBlowup s.traces)).sum
        set romS := (List.zipWith circuitLedger romCs
          (romTracesOf callableId plan fixedMaps logBlowup s.traces)).sum
        have htblSuppS : ∀ t, tblS t ≠ 0 →
            t ∈ (Depth.system cfg physical.system).mapClaims.map (encode callableId) :=
          fixedTables_ledger_support callableId fixedMaps logBlowup extDegree _ hTblAir
            (hfixS s List.mem_cons_self)
        have hromSuppS : ∀ t, romS t ≠ 0 →
            (∃ e ∈ (Erasure.rawROM (extractWidthROM romWidths romLayout
              (romTracesOf callableId plan fixedMaps logBlowup s.traces))).entries,
              t = encodeRom e) ∨ t.head? = some (memsegTag : GF) := by
          have hstep : ∀ (ws : List Nat) (trs : List (CircuitTrace GF)),
              List.Forall₂ CircuitAirSatisfied
                ((lowerRomCircuitsWithLayout (F := GF) ws true romLayout).map
                  (compileRetune logBlowup extDegree)) trs →
              ∀ t, (List.zipWith circuitLedger
                ((lowerRomCircuitsWithLayout (F := GF) ws true romLayout).map
                  (compileRetune logBlowup extDegree)) trs).sum t ≠ 0 →
              (∃ e ∈ (Erasure.rawROM (extractWidthROM ws romLayout trs)).entries, t = encodeRom e) ∨
              t.head? = some (memsegTag : GF) := by
            intro ws trs hR
            induction ws generalizing trs with
            | nil =>
                cases trs with
                | nil => intro t ht; simp [lowerRomCircuitsWithLayout_eq] at ht
                | cons _ _ => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
            | cons w ws' ihW =>
                cases trs with
                | nil => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
                | cons tr trs' =>
                    rw [lowerRomCircuitsWithLayout_eq] at hR ⊢
                    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                      Finsupp.add_apply] at hR ⊢
                    obtain ⟨hRH, hRT⟩ := List.forall₂_cons.mp hR
                    intro t ht
                    by_cases hh : circuitLedger (compileRetune logBlowup extDegree
                        (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) true)) tr t = 0
                    · rw [hh, zero_add] at ht
                      rcases ihW trs' (by rw [lowerRomCircuitsWithLayout_eq]; exact hRT) t
                          (by rw [lowerRomCircuitsWithLayout_eq]; exact ht) with ⟨e, he, rfl⟩ | hmem
                      · left
                        refine ⟨e, ?_, rfl⟩
                        simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                          List.flatten_cons, List.map_append, List.mem_append] at he ⊢
                        exact Or.inr he
                      · exact Or.inr hmem
                    · rcases klaneRom_circuitLedger_support w (romLayoutLanes romLayout w) true
                          logBlowup extDegree tr hRH t hh with ⟨e, he, rfl⟩ | ⟨_, hhead, _, _⟩
                      · left
                        refine ⟨(e.1, Erasure.pack e.2), ?_, rfl⟩
                        simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                          List.flatten_cons, List.map_append, List.mem_append, List.mem_map]
                        exact Or.inl ⟨e, he, rfl⟩
                      · exact Or.inr hhead
          exact hstep romWidths (romTracesOf callableId plan fixedMaps logBlowup s.traces) hRomAir
        have hlenRomS : (romTracesOf callableId plan fixedMaps logBlowup s.traces).length = romWidths.length := by
          have := hRomAir.length_eq
          rw [lowerRomCircuitsWithLayout_eq] at this
          simp at this
          exact this.symm
        have hmemsegS : ∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
            Finsupp.mapDomain trimZeros romS (trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]) =
            (((extractRomEntries romWidths[i] romLayout
                ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi))).filter
                fun e => decide (e.1 = x)).length : GF) -
            (((extractRomEntries romWidths[i] romLayout
                ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi))).filter
                fun e => decide (e.1 = x - 1)).length : GF) := by
          intro i hi x
          set romTrsS := romTracesOf callableId plan fixedMaps logBlowup s.traces
          set k := trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]
          have hmapSum : ∀ (ls : List (Ledger GF)),
              Finsupp.mapDomain trimZeros ls.sum = (ls.map (Finsupp.mapDomain trimZeros)).sum := by
            intro ls
            induction ls with
            | nil => simp
            | cons a as ihL => simp [Finsupp.mapDomain_add, ihL]
          unfold romS
          rw [hmapSum]
          simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def]
          have hsumIdx :
              ((List.zipWith circuitLedger romCs romTrsS).map
                (fun L => Finsupp.mapDomain trimZeros L k)).sum =
              ((List.range romWidths.length).map fun j =>
                if hj : j < romWidths.length then
                  Finsupp.mapDomain trimZeros
                    (circuitLedger (compileRetune logBlowup extDegree
                      (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                      (romTrsS[j]'(hlenRomS ▸ hj))) k
                else 0).sum := by
            refine congrArg List.sum ?_
            apply List.ext_getElem
            · simp [romCs, lowerRomCircuitsWithLayout_eq, hlenRomS]
            · intro j hj1 hj2
              have hj : j < romWidths.length := by simpa using hj2
              simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, hj, ↓reduceDIte]
              refine congrArg (fun L => Finsupp.mapDomain trimZeros L k) ?_
              refine congrArg (fun c => circuitLedger c (romTrsS[j]'(hlenRomS ▸ hj))) ?_
              simp [romCs, lowerRomCircuitsWithLayout_eq]
          rw [hsumIdx]
          have hpick : ∀ (xs : List Nat) (f : Nat → GF), xs.Nodup → i ∈ xs →
              (∀ j ∈ xs, j ≠ i → f j = 0) → (xs.map f).sum = f i := by
            intro xs f hndX hiX hzeroX
            induction xs with
            | nil => cases hiX
            | cons a as ihP =>
                obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndX
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hiX with rfl | hmemAs
                · have hrest0 : (as.map f).sum = 0 :=
                    List.sum_eq_zero fun v hv => by
                      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                      exact hzeroX b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                  rw [hrest0, add_zero]
                · rw [hzeroX a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                  exact ihP hndAs hmemAs (fun b hb => hzeroX b (List.mem_cons_of_mem _ hb))
          rw [hpick (List.range romWidths.length) _ List.nodup_range (List.mem_range.mpr hi) (by
            intro j hj hne
            have hjLt : j < romWidths.length := List.mem_range.mp hj
            simp only [hjLt, ↓reduceDIte]
            have hwNe : romWidths[j] ≠ romWidths[i] := fun heq =>
              hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndRom)
                (a₁ := ⟨j, hjLt⟩) (a₂ := ⟨i, hi⟩) heq))
            have hsatJ : CircuitAirSatisfied
                (compileRetune logBlowup extDegree
                  (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                (romTrsS[j]'(hlenRomS ▸ hjLt)) := by
              have := (List.forall₂_iff_get.mp hRomAir).2 j
                (by simp [lowerRomCircuitsWithLayout_eq, hjLt]) (by simp [hlenRomS, hjLt])
              simpa [romCs, lowerRomCircuitsWithLayout_eq] using this
            exact klaneRom_memseg_trim_other_width goldilocks_smallCast_modulus
              goldilocks_sixteen_lt_modulus (hromWidths _ (List.getElem_mem hi))
              (hromWidths _ (List.getElem_mem hjLt)) hwNe logBlowup extDegree
              (romTrsS[j]'(hlenRomS ▸ hjLt)) hsatJ x)]
          simp only [hi, ↓reduceDIte]
          have hsatI : CircuitAirSatisfied
              (compileRetune logBlowup extDegree
                (lowerKLaneRomCircuit romWidths[i] (romLayoutLanes romLayout romWidths[i]) true))
              (romTrsS[i]'(hlenRomS ▸ hi)) := by
            have := (List.forall₂_iff_get.mp hRomAir).2 i
              (by simp [lowerRomCircuitsWithLayout_eq, hi]) (by simp [hlenRomS, hi])
            simpa [romCs, lowerRomCircuitsWithLayout_eq] using this
          exact klaneRom_memseg_trim_apply goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
            romWidths[i] (romLayoutLanes romLayout romWidths[i]) logBlowup extDegree
            (romTrsS[i]'(hlenRomS ▸ hi)) hsatI x
        refine ⟨fnS ++ fnRest, tblS + tblRest, romS + romRest, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [totalShardsRows, hlenS, hlenR]
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hholdsS r hr
          · exact hholdsR r hr
        · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
          rw [hledR]
          change (List.zipWith circuitLedger circuits s.traces).sum + _ = _
          rw [hledS, ← hfnLedS]
          abel
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hpushS.trans hbudS) hpushR
        · intro t ht
          simp only [Finsupp.add_apply] at ht
          by_cases h1 : tblS t = 0
          · rw [h1, zero_add] at ht; exact htblR t ht
          · exact htblSuppS t h1
        · intro t ht
          simp only [Finsupp.add_apply] at ht
          by_cases h1 : romS t = 0
          · rw [h1, zero_add] at ht
            rcases hromR t ht with ⟨e, he, rfl⟩ | hm
            · left
              refine ⟨e, ?_, rfl⟩
              simp only [Erasure.rawROM, mergeShardWidthROM, List.flatMap_cons, List.map_append,
                List.mem_append] at he ⊢
              exact Or.inr he
            · exact Or.inr hm
          · rcases hromSuppS t h1 with ⟨e, he, rfl⟩ | hm
            · left
              refine ⟨e, ?_, rfl⟩
              simp only [Erasure.rawROM, mergeShardWidthROM, List.flatMap_cons, List.map_append,
                List.mem_append] at he ⊢
              exact Or.inl he
            · exact Or.inr hm
        · intro i hi x
          rw [Finsupp.mapDomain_add, Finsupp.add_apply, hmemsegS i hi x, hmemsegR i hi x]
          have hgetS : (romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]? =
              some ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi)) :=
            List.getElem?_eq_getElem (hlenRomS ▸ hi)
          simp only [mergeShardWidthEntries, List.flatMap_cons, hgetS, List.filter_append,
            List.length_append, Nat.cast_add]
          ring
  obtain ⟨allFnRows, allTblLed, allRomLed, hallLen, hallHolds, hallLed, hallPush, hallTblSupp,
    hallRomSupp, hallMemseg⟩ := hextractAll shards hbatch.airOk hbatch.fixedValid
  have hbalSplit : Finsupp.mapDomain trimZeros
      ((allFnRows.map (FnRow.ledger callableId)).sum + allTblLed + allRomLed +
        Finsupp.single (encode callableId root) 1 + memsegPreambleLedger romWidths ivlsOf) = 0 := by
    rwa [hallLed] at hbalTotal
  -- Prove mergedRom.Valid via multi-shard `MEMSEG` uniqueness (`memseg_balance_implies_unique_zmod`)!
  have hmemNe0 : (memsegTag : GF) ≠ 0 := by
    intro h; have := goldilocks_smallCast_modulus memsegTag goldilocks_sixteen_lt_modulus h
    simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : GF) ≠ (memsegTag : GF) := by
    intro h
    have := goldilocks_smallCast_modulus.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL, modulus])
      goldilocks_sixteen_lt_modulus h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have hsingleCount : ∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
      ((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi).filter
        fun e => decide (e.1 = x)).length ≤ 1 := by
    intro i hi
    set w := romWidths[i]
    set es := mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi
    have hbalW : ∀ x : GF,
        (((es.filter fun e => decide (e.1 = x)).length : GF) -
         ((es.filter fun e => decide (e.1 = x - 1)).length : GF)) +
        memsegBoundaryZ modulus (ivlsOf w) x = 0 := by
      intro x
      set k := trimZeros [(memsegTag : GF), (w : GF), x]
      have hkHead : k.head? = some (memsegTag : GF) := by simp [k, trimZeros, hmemNe0]
      have hbalK := congrArg (fun L : Ledger GF => L k) hbalSplit
      simp only [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hbalK
      have hfn0 : Finsupp.mapDomain trimZeros (allFnRows.map (FnRow.ledger callableId)).sum k = 0 := by
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
        exact FnRow.trim_ledger_memseg_zero goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
          callableId idOk (hallHolds row hrow) hkHead
      have htbl0 : Finsupp.mapDomain trimZeros allTblLed k = 0 := by
        by_contra hne
        obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
        obtain ⟨mc, _, rfl⟩ := List.mem_map.mp (hallTblSupp u hu)
        have hh := trimZeros_head (t := [(memsegTag : GF), (w : GF), x]) eu.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hrootNe : trimZeros (encode callableId root) ≠ k := by
        intro heq
        have hh := trimZeros_head (t := [(memsegTag : GF), (w : GF), x]) heq.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hpreEq : Finsupp.mapDomain trimZeros (memsegPreambleLedger romWidths ivlsOf) k =
          memsegBoundaryZ modulus (ivlsOf w) x := by
        unfold memsegPreambleLedger
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        have hpair3 : ∀ (w' : Nat) (a : GF),
            trimZeros [(memsegTag : GF), (w' : GF), a] = k ↔ (w' : GF) = (w : GF) ∧ a = x := by
          intro w' a
          constructor
          · intro heq
            have h3 := trimZeros_inj_of_length (by simp) heq
            simp only [List.cons.injEq] at h3
            exact ⟨h3.2.1, h3.2.2.1⟩
          · rintro ⟨hw', ha⟩; simp [k, hw', ha]
        have hwidthEval : ∀ w' ∈ romWidths,
            Finsupp.mapDomain trimZeros
              (((ivlsOf w').map fun iv =>
                Finsupp.single [(memsegTag : GF), (w' : GF), (iv.2 : GF)] 1 +
                Finsupp.single [(memsegTag : GF), (w' : GF), (iv.1 : GF)] (-1)).sum) k =
            if w' = w then memsegBoundaryZ modulus (ivlsOf w) x else 0 := by
          intro w' hw'
          rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
          simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def,
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_apply,
            hpair3]
          by_cases heqW : w' = w
          · subst heqW
            simp only [↓reduceIte, true_and]
            unfold memsegBoundaryZ
            congr 1
            apply List.map_congr_left
            intro iv _
            have h2' : ((iv.2 : GF) = x) ↔ (x = (iv.2 : GF)) := eq_comm
            have h1' : ((iv.1 : GF) = x) ↔ (x = (iv.1 : GF)) := eq_comm
            simp only [h1', h2']
            have hif : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
                ((if P then (1 : GF) else 0) + if Q then (-1 : GF) else 0) =
                (if P then (1 : GF) else 0) - (if Q then (1 : GF) else 0) := by
              intro P Q _ _
              by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
            exact hif (x = (iv.2 : GF)) (x = (iv.1 : GF))
          · have hcastNe : (w' : GF) ≠ (w : GF) := fun h =>
              heqW (goldilocks_smallCast_modulus.inj (hromWidths w' hw') (hromWidths w (List.getElem_mem hi)) h)
            simp only [heqW, ↓reduceIte, hcastNe, false_and]
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
            simp
        have hpickW : ∀ (ws : List Nat) (f : Nat → GF), ws.Nodup → w ∈ ws →
            (∀ w' ∈ ws, w' ≠ w → f w' = 0) → (ws.map f).sum = f w := by
          intro ws f hndW hwIn hzeroW
          induction ws with
          | nil => cases hwIn
          | cons a as ihP =>
              obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndW
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hwIn with rfl | hmemAs
              · have hrest0 : (as.map f).sum = 0 :=
                  List.sum_eq_zero fun v hv => by
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                    exact hzeroW b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                rw [hrest0, add_zero]
              · rw [hzeroW a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                exact ihP hndAs hmemAs (fun b hb => hzeroW b (List.mem_cons_of_mem _ hb))
        rw [hpickW romWidths _ hndRom (List.getElem_mem hi) (fun w' hw' hne => by
          have := hwidthEval w' hw'; simpa [hne] using this)]
        simpa using hwidthEval w (List.getElem_mem hi)
      rw [hfn0, htbl0, hallMemseg i hi x, hpreEq] at hbalK
      simp only [Finsupp.mapDomain_single, Finsupp.single_apply, hrootNe, ↓reduceIte] at hbalK
      linear_combination hbalK
    have hsumCard : (∑ x : GF, (es.filter fun e => decide (e.1 = x)).length) = es.length := by
      have hcard : ∀ (xs : List (GF × List GF)),
          (∑ x : GF, (xs.filter fun e => decide (e.1 = x)).length) = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons e rest ihC =>
            simp only [List.filter_cons, apply_ite List.length, List.length_cons]
            have hstep : (∑ x : GF,
                (if decide (e.1 = x) = true then
                  (rest.filter fun e' => decide (e'.1 = x)).length + 1
                else (rest.filter fun e' => decide (e'.1 = x)).length)) =
                (∑ x : GF, (rest.filter fun e' => decide (e'.1 = x)).length) +
                (∑ x : GF, if e.1 = x then 1 else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : e.1 = x <;> simp [hx]
            rw [hstep, ihC]; simp
      exact hcard es
    intro x
    exact (memseg_balance_implies_unique_zmod (hdisj w (List.getElem_mem hi))
      (hsumCard ▸ hromCnt i hi) hbalW x).2
  have hmemMergedToIdx : ∀ e ∈ mergedRom.entries,
      ∃ (i : Nat) (hi : i < romWidths.length),
        e.2.length = romWidths[i] ∧
        e ∈ mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi := by
    intro e he
    simp only [mergedRom, mergeShardWidthROM, List.mem_flatMap] at he
    obtain ⟨s, hs, heS⟩ := he
    unfold extractWidthROM at heS
    obtain ⟨xs, hxs, heIn⟩ := List.mem_flatten.mp heS
    obtain ⟨i, hi, hxsEq⟩ := List.mem_iff_getElem.mp hxs
    have hRomAirS := (shard_air_split (hbatch.airOk s hs)).2.2.1
    have hlenRS : (romTracesOf callableId plan fixedMaps logBlowup s.traces).length = romWidths.length := by
      have := hRomAirS.length_eq
      rw [lowerRomCircuitsWithLayout_eq] at this
      simp at this
      exact this.symm
    have hiLt : i < romWidths.length := by simp [List.length_zipWith, hlenRS] at hi; exact hi
    rw [List.getElem_zipWith] at hxsEq
    subst hxsEq
    refine ⟨i, hiLt, klaneRomEntries_payload_length _ _ _ heIn, ?_⟩
    unfold mergeShardWidthEntries
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    dsimp only
    rw [List.getElem?_eq_getElem (hlenRS ▸ hiLt)]
    exact heIn
  have hmergedValid : mergedRom.Valid := by
    intro a ha b hb haddrEq hlenEq
    obtain ⟨iA, hiA, hlenA, haIn⟩ := hmemMergedToIdx a ha
    obtain ⟨iB, hiB, hlenB, hbIn⟩ := hmemMergedToIdx b hb
    have hwEq : romWidths[iA] = romWidths[iB] := hlenA.symm.trans (hlenEq.trans hlenB)
    have hiEq : iA = iB := congrArg Fin.val
      ((List.nodup_iff_injective_getElem.mp hndRom) (a₁ := ⟨iA, hiA⟩) (a₂ := ⟨iB, hiB⟩) hwEq)
    subst hiEq
    have hle1 := hsingleCount iA hiA a.1
    set es := mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards iA hiA
    have haF : a ∈ es.filter fun e => decide (e.1 = a.1) :=
      List.mem_filter.mpr ⟨haIn, decide_eq_true rfl⟩
    have hbF : b ∈ es.filter fun e => decide (e.1 = a.1) :=
      List.mem_filter.mpr ⟨hbIn, decide_eq_true haddrEq.symm⟩
    cases hfilt : es.filter fun e => decide (e.1 = a.1) with
    | nil => rw [hfilt] at haF; cases haF
    | cons x rest =>
        rw [hfilt, List.length_cons] at hle1
        have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrestNil
        rw [hfilt, List.mem_singleton] at haF hbF
        rw [haF, hbF]
  have hromEntryWidth : ∀ e ∈ (Erasure.rawROM mergedRom).entries, e.2.words.length < modulus := by
    intro e he
    simp only [Erasure.rawROM, List.mem_map] at he
    obtain ⟨⟨addr, ws⟩, hmem, rfl⟩ := he
    obtain ⟨i, hi, hlenWs, _⟩ := hmemMergedToIdx (addr, ws) hmem
    simpa [Erasure.pack_words, hlenWs] using hromWidths romWidths[i] (List.getElem_mem hi)
  have hpushBound : (allFnRows.map FnRow.pushCount).sum + 1 < modulus := by
    unfold multiShardLookupBudget at hbudget
    omega
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM mergedRom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hmergedValid, hwf⟩
  obtain ⟨allRows, hlenAll, hchecked⟩ :=
    fnRows_balanced_implies_checkMemo callableId idOk plan activated names hbatch.enablesOk root
      allFnRows hallHolds allTblLed hallTblSupp mergedRom allRomLed hallRomSupp
      (memsegPreambleLedger romWidths ivlsOf) (memsegPreambleLedger_head romWidths ivlsOf)
      hbalSplit goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hpushBound
      hromEntryWidth hmemWidth hshaped hctx
  have hlenShards : allRows.length ≤ totalShardsRows callableId plan shards := by omega
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hmergedValid signed rooted outside (hlenShards.trans hrowsBound)
      hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((allRows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalShardsRows callableId plan shards *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlenShards)) _
  exact ⟨hmergedValid, ⟨allRows, hlenShards, hlenShards.trans hrowsBound, hchecked⟩,
    value, heap, heval.mono hdepthLe, hrep⟩

end MultiShard

end S705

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
                exact Or.inr (Or.inr ⟨e, heMem, hsingle, heSpec.1.1.1.1.1, hlanesE, hx'⟩)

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
      simp only [Function.comp_apply, Finsupp.single_apply, hno s hs, ↓reduceIte]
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
                  simp only [callRaw, Finsupp.add_apply, Finsupp.single_apply,
                    finsupp_list_sum_apply, List.map_map]
                  congr 1
                  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
                  simp only [Function.comp_apply, Finsupp.add_apply, Finsupp.single_apply,
                    finsupp_list_sum_apply, List.map_map]
                  congr 1
                  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
                  simp [Finsupp.single_apply]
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
      {wires : List (Circuit.WireValue F)} {output : Circuit.WireValue F},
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

/-! ## Section 6: Axiom Audit Guards

Pins every flagship theorem across Sections 1–5 strictly to standard Lean axioms
(`[propext, Classical.choice, Quot.sound]` or a subset thereof). -/

section AxiomAudit

/-- info: 'Aiur.MultiStarkBridge.goldilocks_smallCast_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.goldilocks_smallCast_modulus

/-- info: 'Aiur.MultiStarkBridge.fixedTablesValid_of_lowerFixedTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.fixedTablesValid_of_lowerFixedTables

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_eval_discharged_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_eval_discharged_goldilocks

/-- info: 'Aiur.MultiStarkBridge.card_rlcEval_bad_gamma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.card_rlcEval_bad_gamma_le

/-- info: 'Aiur.MultiStarkBridge.stage2_schwartz_zippel_bad_beta_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.stage2_schwartz_zippel_bad_beta_bound

/-- info: 'Aiur.MultiStarkBridge.circuitRowSatisfied_retuneWithPolicy_compile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.circuitRowSatisfied_retuneWithPolicy_compile_iff

/-- info: 'Aiur.MultiStarkBridge.circuitRowLedger_retuneWithPolicy_compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.circuitRowLedger_retuneWithPolicy_compile_eq

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_air_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_air_iff

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_ledger_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_ledger_eq

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridge.multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridge.lowerVectorizedFullSystem_satisfied_implies_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerVectorizedFullSystem_satisfied_implies_checkMemo

/-- info: 'Aiur.MultiStarkBridge.lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridge.trimmed_balance_implies_stage2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.trimmed_balance_implies_stage2

/-- info: 'Aiur.MultiStarkBridge.loweredSystemSatisfied_implies_stage2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.loweredSystemSatisfied_implies_stage2

/-- info: 'Aiur.MultiStarkBridge.checkMemo_implies_lowerFullSystem_satisfied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.checkMemo_implies_lowerFullSystem_satisfied

/-- info: 'Aiur.MultiStarkBridge.modulesArtifact_depth_grouped_multistark_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.modulesArtifact_depth_grouped_multistark_complete_exact

/-- info: 'Aiur.MultiStarkBridge.modulesArtifact_depth_grouped_multistark_complete_exact_noGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridge.modulesArtifact_depth_grouped_multistark_complete_exact_noGap

end AxiomAudit

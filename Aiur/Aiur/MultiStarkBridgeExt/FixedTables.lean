import Aiur.MultiStarkBridge

set_option autoImplicit false

namespace Aiur.MultiStarkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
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
  simp only [hfnSum, htbl0, hbnd0, hroot0, hroot0.symm, ↓reduceIte, add_zero] at hbalK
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
    simp only [eq_comm (a := k)] at hbalK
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


end S705

end Aiur.MultiStarkBridge

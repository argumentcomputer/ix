import Ix.Cert.ProgramBridge.Tiling2Run.Check
import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.MultiStark.FormalKeySem
import Aiur.Tiling.PeriodicFixed

set_option autoImplicit false

/-! # Executable checks for `TilingCircuitSem` and `TilingFixedMatch`

## Circuits

The verifying key of a `LeanTiling2V1` hop is not a syntactic image of the exported graph: the
backend unfolds the exported graph of each `Aiur.Tiling.Circuit` back into multi-stark expression
trees (a variable `j < width` is main column `j`, any other is preprocessed column `j - width`)
and compiles them with multi-stark's graph compiler, which `Ix.Cert.MultiStark.KeyGraph.compileGraph`
ports (lookups first, then constraints, constants folded, commutative operands sorted, roots
sorted and deduplicated; the lookups may later be reordered).

`tilingCircuitSemB kc C` therefore recompiles `C` with `compileGraph` and compares the result with
the key circuit: equal widths, `C` in bounds, the key's node vector equal to the compiled one with
constants mapped by `toFelt`, equal roots, and the key's lookups a permutation of the compiled ones
(both sorted lexicographically and compared). `tilingCircuitSem_of_check` derives
`TilingCircuitSem kc C` from it through `compileGraph_sound`.

## Fixed traces

`tilingFixedMatchB sys T ci rows fixed` compares, for `r < rows` and `j` below the key's fixed
width, the key's fixed trace with `fixed r j` (`tilingFixedMatch_of_check`). It calls `fixed` once
per cell, so it is linear when `fixed` is cheap, as for the wide units' row-id column. -/

namespace Ix.Cert.ProgramBridge.Tiling2Check

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model
open Aiur.MultiStarkSpec
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.MultiStark.FormalKey (toFelt toZMod_toFelt)
open Ix.Cert.ProgramBridge (tilingExprVal TilingCircuitSem TilingFixedMatch)
open Ix.Cert.IxVMBridge (keyNodeVal fixedRowFp)
open CertiFri.P3.FixedKeygen (FixedTrace)

/-! ## Circuit check -/

section Sem

variable {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)

theorem evalA_tilingAir (W : ℕ) :
    ∀ e : Aiur.Scalar.Circuit.ArithExpr Fp, evalA φ v (tilingAir W e) = tilingExprVal φ W v e
  | .const c => rfl
  | .var j => by
    by_cases h : j < W
    · simp only [tilingAir, tilingExprVal, h, ↓reduceIte]; rfl
    · simp only [tilingAir, tilingExprVal, h, ↓reduceIte]; rfl
  | .add l r => by
    simp only [tilingAir, tilingExprVal, ← evalA_tilingAir W l, ← evalA_tilingAir W r]; rfl
  | .sub l r => by
    simp only [tilingAir, tilingExprVal, ← evalA_tilingAir W l, ← evalA_tilingAir W r]; rfl
  | .mul l r => by
    simp only [tilingAir, tilingExprVal, ← evalA_tilingAir W l, ← evalA_tilingAir W r]; rfl

/-- On a key graph equal to a compiled graph with constants mapped by `toFelt`, `keyNodeVal` is
the compiled graph's swept value. -/
theorem keyNodeVal_of_nodes {kc : CertiFri.Stark.Circuit Goldilocks} {nodes : Array (Node Fp)}
    (h : kc.graph.nodes = nodes.map (mapNode toFelt)) (z : ℕ) :
    keyNodeVal φ kc v z = den φ v nodes z := by
  unfold keyNodeVal den
  rw [h, sweep_map_mapNode]
  have hc : ((fun x => φ (Goldilocks.toZMod x)) ∘ toFelt) = ⇑φ :=
    funext fun x => by simp only [Function.comp_apply, toZMod_toFelt]
  rw [hc]

end Sem

/-- **`tilingCircuitSemB` is sound.** -/
theorem tilingCircuitSem_of_check {kc : CertiFri.Stark.Circuit Goldilocks}
    {C : Aiur.Tiling.Circuit Fp} (h : tilingCircuitSemB kc C = true) :
    TilingCircuitSem kc C := by
  unfold tilingCircuitSemB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmw, hfw⟩, hin⟩, hg⟩ := h
  cases hc : compileGraph (tilingInput C) with
  | error _ => rw [hc] at hg; cases hg
  | ok g =>
    rw [hc] at hg
    simp only [graphMatchB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨hnodes, hzeros⟩, hsort⟩ := hg
    refine ⟨hmw, hfw, hin, ?_, ?_⟩
    · intro R _ φ v hz e he
      obtain ⟨-, -, -, -, hiff⟩ := compileGraph_sound φ v hc
      have hall := hiff.mp fun z hz' => by
        rw [← keyNodeVal_of_nodes φ v hnodes z]
        exact hz z (by rw [← Array.mem_toList_iff, hzeros]; exact hz')
      have := hall (tilingAir C.width e) (List.mem_map_of_mem he)
      rwa [evalA_tilingAir] at this
    · intro R _ φ v
      obtain ⟨-, -, hvals, -, -⟩ := compileGraph_sound φ v hc
      have hperm : (keyLookupIds kc).Perm g.lookups :=
        (List.mergeSort_perm _ _).symm.trans
          ((List.Perm.of_eq hsort).trans (List.mergeSort_perm _ _))
      have hk : keyNodeVal φ kc v = den φ v g.interner.nodes :=
        funext (keyNodeVal_of_nodes φ v hnodes)
      have hkey : (kc.graph.lookups.toList.map fun lk =>
          (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v))) =
          (keyLookupIds kc).map (denPair φ v g.interner.nodes) := by
        simp only [keyLookupIds, List.map_map, hk]
        rfl
      rw [hkey]
      refine (hperm.map _).trans (List.Perm.of_eq ?_)
      rw [hvals]
      simp only [tilingInput, List.map_map]
      apply List.map_congr_left
      intro l _
      show (evalA φ v (tilingAir C.width l.multiplicity),
          (l.args.map (tilingAir C.width)).map (evalA φ v)) = _
      rw [evalA_tilingAir, List.map_map]
      congr 1
      exact List.map_congr_left fun a _ => evalA_tilingAir φ v C.width a

/-! ## Fixed-trace checks -/

theorem allFrom_spec {p : ℕ → Bool} :
    ∀ {i k : ℕ}, allFrom p i k = true → ∀ j, i ≤ j → j < i + k → p j = true
  | _, 0, _, j, h1, h2 => by omega
  | i, k + 1, h, j, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allFrom_spec h.2 j hlt (by omega)

section Fixed

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci : ℕ)

variable {sys T ci}

theorem keyFixedRow_eq (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci r j : ℕ) :
    keyFixedRow sys T ci r j = fixedRowFp sys T ci r j := rfl

theorem tilingFixedMatch_of_header {rows : ℕ} {fixed : ℕ → ℕ → Fp}
    (h : fixedHeaderB sys ci rows = true)
    (agree : ∀ r < rows, ∀ j < keyFixedWidth sys ci, fixedRowFp sys T ci r j = fixed r j) :
    TilingFixedMatch sys T ci rows fixed := by
  simp only [fixedHeaderB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2, agree⟩

theorem rowMatchB_spec {p : ℕ} {row : Array Fp} (h : rowMatchB sys T ci p row = true) :
    ∀ j < keyFixedWidth sys ci, fixedRowFp sys T ci p j = (row.toList[j]?).getD 0 := by
  intro j hj
  have := allFrom_spec h j (Nat.zero_le j) (by omega)
  simp only [decide_eq_true_eq] at this
  rw [← keyFixedRow_eq, this, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

theorem rowZeroB_spec {p : ℕ} (h : rowZeroB sys T ci p = true) :
    ∀ j < keyFixedWidth sys ci, fixedRowFp sys T ci p j = 0 := by
  intro j hj
  have := allFrom_spec h j (Nat.zero_le j) (by omega)
  rw [← keyFixedRow_eq]
  exact of_decide_eq_true this

/-- **`tilingFixedMatchB` is sound.** -/
theorem tilingFixedMatch_of_check {rows : ℕ} {fixed : ℕ → ℕ → Fp}
    (h : tilingFixedMatchB sys T ci rows fixed = true) :
    TilingFixedMatch sys T ci rows fixed := by
  simp only [tilingFixedMatchB, Bool.and_eq_true] at h
  refine tilingFixedMatch_of_header h.1 fun r hr j hj => ?_
  have hrow := allFrom_spec h.2 r (Nat.zero_le r) (by omega)
  have := allFrom_spec hrow j (Nat.zero_le j) (by omega)
  rw [← keyFixedRow_eq]
  exact of_decide_eq_true this

end Fixed

/-! ## Fast fixed-trace checks for narrow shards and compact tables

`Sharded.fixedAt L p c` and `Compact.fixedAt` locate row `p` through list searches, so
`tilingFixedMatchB` on them is superlinear. `shardFixedMatchB` walks the templates of `L`
instead, building each fixed row once from its per-template-row parts (`Sharded.emit`, equal to
`fixedAt` at the row's closed-form place by `Sharded.emit_eq`); `compactFixedMatchB` walks the
parts of the table with a running row offset (`Compact.fixedAt_offset`). Rows past the layout's
places or the table's rows are checked to be zero. -/

section FastFixed

open Aiur.Tiling.Periodic (Sharded Layout Template2 Row2 Compact CPart Buses blockOffset)

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci : ℕ)

theorem emit_split (S : Sharded Fp) (pre rm : List Fp) (key : Bool) (cells : List (Option ℕ))
    (mults : List Fp) (lb : ℕ) (id : Fp) :
    S.emit pre rm key cells mults lb id =
      pre ++ rowMsgCols rm key id ++
        labelCols ((List.range S.width).map fun j => cells.getD j none) lb ++
        (List.range S.width).map fun j => mults.getD j 0 := by
  simp only [Sharded.emit, rowMsgCols, labelCols, List.map_map]
  rfl

/-- The number of physical rows of a system, in closed form. -/
theorem places_length {F : Type} (sh : Aiur.Tiling.System F) :
    sh.places.length = sh.blockBase sh.rowCount sh.templates.length := by
  simp [Aiur.Tiling.System.places, Aiur.Tiling.System.enumerate, Aiur.Tiling.System.blockBase,
    List.length_flatMap, List.map_const', List.sum_replicate]

variable {sys T ci}

/-- **`shardFixedMatchB` is sound.** -/
theorem shardFixedMatch_of_check {S : Sharded Fp} {L : Layout Fp} {rows : ℕ}
    (h : shardFixedMatchB sys T ci S L rows = true) :
    TilingFixedMatch sys T ci rows (S.fixedAt L) := by
  simp only [shardFixedMatchB, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    ← places_length] at h
  obtain ⟨⟨hhead, htmpl⟩, hpad⟩ := h
  refine tilingFixedMatch_of_header hhead fun p hp j hj => ?_
  cases hpl : (L.shadow S.width).places[p]? with
  | none =>
    have hge : (L.shadow S.width).places.length ≤ p := List.getElem?_eq_none_iff.mp hpl
    rw [rowZeroB_spec (allFrom_spec hpad p hge (by omega)) j hj]
    simp [Sharded.fixedAt, hpl]
  | some x =>
    obtain ⟨f, i, r⟩ := x
    obtain ⟨hf, hi, hr⟩ := (L.shadow S.width).mem_places.mp (List.mem_of_getElem? hpl)
    have hf' : f < L.templates.length := by simpa [Layout.shadow] using hf
    obtain ⟨Tm, hTm⟩ : ∃ Tm, L.templates[f]? = some Tm := ⟨_, List.getElem?_eq_getElem hf'⟩
    have hsht : (L.shadow S.width).templates[f]? = some Tm.shadow := by
      simp [Layout.shadow, hTm]
    have hrc : (L.shadow S.width).rowCount f = Tm.rows.length := by
      simp [Aiur.Tiling.System.rowCount, hsht, Template2.shadow]
    have hr' : r < Tm.rows.length := hrc ▸ hr
    obtain ⟨row, hrow⟩ : ∃ row, Tm.rows[r]? = some row := ⟨_, List.getElem?_eq_getElem hr'⟩
    have ht := htmpl f hf'
    simp only [shardTemplateB, hTm, List.all_eq_true] at ht
    have hz := ht (row, r) (List.mem_zipIdx_iff_getElem?.mpr hrow)
    simp only [Bool.and_eq_true, List.all_eq_true] at hz
    obtain ⟨hslots, hloop⟩ := hz
    have hins : ∀ s, some s ∈ Tm.rowCells row → s < Tm.slots.length := fun s hs => by
      simpa using hslots _ hs
    have hrm := rowMatchB_spec (allFrom_spec hloop i (Nat.zero_le i) (by omega)) j hj
    have hid : (L.shadow S.width).instId f 0 + i = (L.shadow S.width).instId f i := by
      simp [Aiur.Tiling.System.instId]
    rw [hid, List.toList_toArray, ← emit_split] at hrm
    have hclosed := (L.shadow S.width).places_closed hf hi hr
    have e1 := List.getElem?_eq_some_iff.mp hclosed
    have e2 := List.getElem?_eq_some_iff.mp hpl
    have hnd := (L.shadow S.width).places_nodup
    have i1 := hnd.idxOf_getElem _ e1.1
    have i2 := hnd.idxOf_getElem _ e2.1
    rw [e1.2] at i1
    rw [e2.2] at i2
    rw [← i1.symm.trans i2, hrm, Sharded.emit_eq (S := S) L hf' hTm hi hrow hins j]

theorem compactCol_eq (buses : Buses Fp) (q : CPart Fp) (c k : ℕ) :
    compactCol ((buses.lookup (q.rowKey c)).getD (0, false)) (q.rowCells c).toArray k =
      Compact.rowFixed buses q c k := by
  rcases k with _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · simp [compactCol, Compact.rowFixed, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

variable (sys T ci)

variable {sys T ci}

theorem compactPartsB_spec {buses : Buses Fp} :
    ∀ {qs : List (CPart Fp)} {off : ℕ}, compactPartsB sys T ci buses qs off = true →
      ∀ i (hi : i < qs.length), ∀ c < qs[i].nrows,
        compactRowB sys T ci buses qs[i] c (off + blockOffset (qs.map CPart.nrows) i + c) = true
  | [], _, _, i, hi, _, _ => by simp at hi
  | q :: qs, off, h, i, hi, c, hc => by
    simp only [compactPartsB, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have := allFrom_spec h.1 c (Nat.zero_le c) (by simpa using hc)
      simpa [blockOffset] using this
    | succ i =>
      have := compactPartsB_spec h.2 i (by simpa using hi) c (by simpa using hc)
      simp only [blockOffset, List.map_cons, List.take_succ_cons, List.sum_cons] at this ⊢
      simp only [List.getElem_cons_succ]
      rwa [show off + (q.nrows + (List.take i (List.map CPart.nrows qs)).sum) + c =
        off + q.nrows + (List.take i (List.map CPart.nrows qs)).sum + c by omega]

theorem exists_blockOffset : ∀ (ns : List ℕ) {r : ℕ}, r < ns.sum →
    ∃ i, ∃ hi : i < ns.length, ∃ c < ns[i], r = blockOffset ns i + c
  | [], r, h => by simp at h
  | n :: ns, r, h => by
    by_cases hr : r < n
    · exact ⟨0, by simp, r, by simpa using hr, by simp [blockOffset]⟩
    · simp only [List.sum_cons] at h
      obtain ⟨i, hi, c, hc, he⟩ := exists_blockOffset ns (r := r - n) (by omega)
      refine ⟨i + 1, by simpa using hi, c, by simpa using hc, ?_⟩
      simp only [blockOffset, List.take_succ_cons, List.sum_cons] at he ⊢
      omega

/-- **`compactFixedMatchB` is sound.** -/
theorem compactFixedMatch_of_check {buses : Buses Fp} {Tb : Compact Fp} {rows : ℕ}
    (h : compactFixedMatchB sys T ci buses Tb rows = true) :
    TilingFixedMatch sys T ci rows (Tb.fixedAt buses) := by
  simp only [compactFixedMatchB, Bool.and_eq_true] at h
  obtain ⟨⟨hhead, hparts⟩, hpad⟩ := h
  refine tilingFixedMatch_of_header hhead fun p hp j hj => ?_
  by_cases hlt : p < Tb.rows
  · obtain ⟨i, hi, c, hc, rfl⟩ := exists_blockOffset Tb.counts hlt
    have hi' : i < Tb.parts.length := by simpa [Compact.counts] using hi
    have hc' : c < Tb.parts[i].nrows := by simpa [Compact.counts] using hc
    rw [Compact.fixedAt_offset buses hi' hc' j]
    have hrow := compactPartsB_spec hparts i hi' c hc'
    have hcounts : Tb.parts.map CPart.nrows = Tb.counts := rfl
    rw [Nat.zero_add, hcounts] at hrow
    have := allFrom_spec hrow j (Nat.zero_le j) (by omega)
    simp only [decide_eq_true_eq] at this
    rw [← keyFixedRow_eq, this, compactCol_eq]
  · rw [rowZeroB_spec (allFrom_spec hpad p (by omega) (by omega)) j hj,
      Compact.fixedAt_pad buses (by omega) j]

end FastFixed

end Ix.Cert.ProgramBridge.Tiling2Check

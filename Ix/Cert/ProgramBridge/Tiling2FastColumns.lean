import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot
import Aiur.Tiling.PeriodicFixed

set_option autoImplicit false

/-! # A fast source of the fixed columns of a mixed tiling2 layout

`tiling2FixedRootB_root` (`OuterTiling2FixedRoot.lean`) concludes the key's fixed-trace commitment
from a run of `tiling2FixedRootB p sys commit specs col`, given `hcol`: the source `col` gives the
columns of the matrices `specs`, `col ci c = tilingFixedColumn specs[ci] c`. With
`specs := tiling2MixedFixedSpecs S H HT wideUnits tables`, `tilingFixedColumn` itself is not
runnable at the shipped sizes: an entry of a shard is `S.fixedAt L p c`, which rebuilds the list of
places and searches labels and anchors on every call, and an entry of a compact table is
`Compact.fixedAt`, which walks the list of parts (about `2 ^ 21` of them) on every call.

`Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)` computes the same
columns from tables built once per layout:

* a shard row is `Sharded.emit` of the parts of its template row, the multiplicities of each
  template computed once (`Sharded.multTable`), at the place's label base and id; `Sharded.emit_eq`
  (`Aiur/Aiur/Tiling/PeriodicFixed.lean`) is the equality with `Sharded.fixedAt` at the place's
  closed-form index, which is its index in `places` because `places` has no duplicates;
* a compact table column is the table's rows part by part (`Compact.rowFixed`), as one list;
* a wide unit column is `tilingFixedColumn` itself (`keyBase + r`).

`col_eq` is `hcol` for that source under `tiling2FastOkB S`, a Boolean on the templates only
(every physical cell of a template row names a slot of the template; `Sharded.check` contains it).
`tiling2FixedRootB_root_fast` composes it with `tiling2FixedRootB_root`. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark (Fp)
open Aiur.Tiling.Periodic

namespace Tiling2FastColumns

/-! ## One shard row -/

/-- The parts of a template row that `Sharded.emit` reads, as arrays. -/
structure RowParts where
  pre : Array Fp
  rm : Array Fp
  key : Bool
  cells : Array (Option Nat)
  mults : Array Fp
  deriving Inhabited

/-- Entry `c` of `Sharded.emit` of the parts `q` at label base `lb` and id `id`, read without
building the row: static columns, the five row-message columns (the id in column 3 of a key
row), the `W` labels, the `W` multiplicities. -/
def emitAt (W : Nat) (q : RowParts) (lb : Nat) (id : Fp) (c : Nat) : Fp :=
  if c < q.pre.size then q.pre.getD c 0
  else if c < q.pre.size + 5 then
    (if c - q.pre.size = 3 then (if q.key then id else 0) else q.rm.getD (c - q.pre.size) 0)
  else if c < q.pre.size + 5 + W then
    (match q.cells.getD (c - q.pre.size - 5) none with
      | some s => ((lb + s + 1 : Nat) : Fp)
      | none => 0)
  else if c < q.pre.size + 5 + W + W then q.mults.getD (c - q.pre.size - 5 - W) 0
  else 0

theorem emitAt_eq (S : Sharded Fp) (pre rm : List Fp) (key : Bool) (cells : List (Option Nat))
    (mults : List Fp) (lb : Nat) (id : Fp) (c : Nat) :
    emitAt S.width ⟨pre.toArray, rm.toArray, key, cells.toArray, mults.toArray⟩ lb id c =
      ((S.emit pre rm key cells mults lb id)[c]?).getD 0 := by
  unfold emitAt Sharded.emit
  simp only [List.size_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.append_assoc]
  by_cases h1 : c < pre.length
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left h1]
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_right (by omega)]
    by_cases h2 : c < pre.length + 5
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem?_map, List.getElem?_range (show c - pre.length < 5 by omega), Option.map_some,
        Option.getD_some, List.getD_eq_getElem?_getD]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]
      by_cases h3 : c < pre.length + 5 + S.width
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
        simp only [List.getElem?_map, List.getElem?_range (show c - pre.length - 5 < S.width by omega),
          Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
        cases (cells[c - pre.length - 5]?.getD none) <;> rfl
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
        simp only [List.length_map, List.length_range]
        by_cases h4 : c < pre.length + 5 + S.width + S.width
        · simp only [h4, ↓reduceIte]
          simp only [List.getElem?_map,
            List.getElem?_range (show c - pre.length - 5 - S.width < S.width by omega),
            Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
        · simp only [h4, ↓reduceIte]
          rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)]
          rfl

/-! ## The tables of one shard layout -/

/-- The parts of row `r` of template `T`, its multiplicity table being `table`. -/
def rowPartsWith (S : Sharded Fp) (T : Template2 Fp) (table : Array (Array Fp)) (r : Nat)
    (row : Row2 Fp) : RowParts where
  pre := (S.staticCols T row).toArray
  rm := ((List.range 5).map (row.rowMsg T S.buses 0)).toArray
  key := row.keyFlag T
  cells := (T.rowCells row).toArray
  mults := ((List.range S.width).map (Sharded.multOf T table r)).toArray

/-- The parts of every row of template `T`, its multiplicity table computed once. -/
def templateParts (S : Sharded Fp) (T : Template2 Fp) : Array RowParts :=
  let table := Sharded.multTable T
  (T.rows.mapIdx (rowPartsWith S T table)).toArray

/-- What the fast entries of a shard read, computed once per layout: the places, the parts of
every template row, and per template the label base, the slot count and the first id. -/
structure ShardTables where
  places : Array (Nat × Nat × Nat)
  parts : Array (Array RowParts)
  slotBase : Array Nat
  slotCount : Array Nat
  idBase : Array Nat
  deriving Inhabited

/-- The tables of layout `L`. -/
def shardTables (S : Sharded Fp) (L : Layout Fp) : ShardTables :=
  let sh := L.shadow S.width
  let n := L.templates.length
  { places := sh.places.toArray
    parts := (L.templates.map (templateParts S)).toArray
    slotBase := ((List.range n).map (sh.blockBase sh.slotCount)).toArray
    slotCount := ((List.range n).map sh.slotCount).toArray
    idBase := ((List.range n).map fun f => ((List.range f).map sh.cap).sum).toArray }

/-- Fixed column `c` of physical row `p` of a shard, from its tables. -/
def shardAt (W : Nat) (tb : ShardTables) (p c : Nat) : Fp :=
  match tb.places[p]? with
  | some (f, i, r) =>
      match tb.parts[f]? with
      | some ps =>
          match ps[r]? with
          | some q => emitAt W q (tb.slotBase.getD f 0 + i * tb.slotCount.getD f 0)
              ((tb.idBase.getD f 0 + i : Nat) : Fp) c
          | none => 0
      | none => 0
  | none => 0

/-- The condition of `Sharded.emit_eq` on a layout's templates, as a Boolean: every physical cell
of every template row names a slot of its template. -/
def slotsOkB (L : Layout Fp) : Bool :=
  L.templates.all fun T => T.rows.all fun row =>
    (T.rowCells row).all fun cell => cell.all fun s => decide (s < T.slots.length)

theorem inSlots_of_slotsOkB {L : Layout Fp} (hok : slotsOkB L = true) {f r : Nat}
    {T : Template2 Fp} {row : Row2 Fp} (hT : L.templates[f]? = some T) (hrow : T.rows[r]? = some row) :
    ∀ s, some s ∈ T.rowCells row → s < T.slots.length := by
  intro s hs
  simp only [slotsOkB, List.all_eq_true] at hok
  have h := hok T (List.mem_of_getElem? hT) row (List.mem_of_getElem? hrow) (some s) hs
  simpa using h

theorem getD_toArray_map_range {α : Type} (n : Nat) (g : Nat → α) (d : α) {f : Nat} (hf : f < n) :
    (((List.range n).map g).toArray).getD f d = g f := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hf]
  rfl

/-- **The fast entry of a shard is `Sharded.fixedAt`.** -/
theorem shardAt_eq (S : Sharded Fp) (L : Layout Fp) (hok : slotsOkB L = true) (p c : Nat) :
    shardAt S.width (shardTables S L) p c = S.fixedAt L p c := by
  have hpl : (shardTables S L).places[p]? = (L.shadow S.width).places[p]? := by
    simp only [shardTables, List.getElem?_toArray]
  unfold shardAt
  rw [hpl]
  cases hp : (L.shadow S.width).places[p]? with
  | none =>
    unfold Sharded.fixedAt
    simp only [hp]
  | some x =>
    obtain ⟨f, i, r⟩ := x
    have hmem : (f, i, r) ∈ (L.shadow S.width).places := List.mem_of_getElem? hp
    obtain ⟨hf, hi, hr⟩ := (L.shadow S.width).mem_places.mp hmem
    have hf' : f < L.templates.length := by simpa [Layout.shadow] using hf
    obtain ⟨T, hT⟩ : ∃ T, L.templates[f]? = some T := ⟨_, List.getElem?_eq_getElem hf'⟩
    have hsh : (L.shadow S.width).templates[f]? = some T.shadow := by
      simp [Layout.shadow, hT]
    have hrc : (L.shadow S.width).rowCount f = T.rows.length := by
      simp [Aiur.Tiling.System.rowCount, hsh, Template2.shadow]
    have hr' : r < T.rows.length := hrc ▸ hr
    obtain ⟨row, hrow⟩ : ∃ row, T.rows[r]? = some row := ⟨_, List.getElem?_eq_getElem hr'⟩
    -- `p` is the closed-form index of the place
    have hq := (L.shadow S.width).places_closed hf hi hr
    have hpq : p = (L.shadow S.width).blockBase (L.shadow S.width).rowCount f +
        i * (L.shadow S.width).rowCount f + r := by
      obtain ⟨hplt, hpe⟩ := List.getElem?_eq_some_iff.mp hp
      obtain ⟨hqlt, hqe⟩ := List.getElem?_eq_some_iff.mp hq
      exact (List.Nodup.getElem_inj_iff (L.shadow S.width).places_nodup (hi := hplt) (hj := hqlt)).mp
        (hpe.trans hqe.symm)
    -- the tables at `f` and `r`
    have h1 : (shardTables S L).parts[f]? = some (templateParts S T) := by
      simp [shardTables, List.getElem?_toArray, hT]
    have h2 : (templateParts S T)[r]? = some (rowPartsWith S T (Sharded.multTable T) r row) := by
      simp [templateParts, List.getElem?_toArray, List.getElem?_mapIdx, hrow]
    have h3 : (shardTables S L).slotBase.getD f 0 =
        (L.shadow S.width).blockBase (L.shadow S.width).slotCount f :=
      getD_toArray_map_range _ _ _ hf'
    have h4 : (shardTables S L).slotCount.getD f 0 = (L.shadow S.width).slotCount f :=
      getD_toArray_map_range _ _ _ hf'
    have h5 : (shardTables S L).idBase.getD f 0 + i = (L.shadow S.width).instId f i := by
      show (((List.range L.templates.length).map fun f =>
        ((List.range f).map (L.shadow S.width).cap).sum).toArray).getD f 0 + i = _
      rw [getD_toArray_map_range _ _ _ hf']
      rfl
    simp only [h1, h2, h3, h4]
    rw [h5]
    show emitAt S.width ⟨(S.staticCols T row).toArray, ((List.range 5).map (row.rowMsg T S.buses 0)).toArray,
      row.keyFlag T, (T.rowCells row).toArray,
      ((List.range S.width).map (Sharded.multOf T (Sharded.multTable T) r)).toArray⟩ _ _ c = _
    rw [emitAt_eq, hpq]
    exact Sharded.emit_eq L hf' hT hi hrow (inSlots_of_slotsOkB hok hT hrow) c

/-- Column `c` of a shard of `rows` rows, from its tables. -/
def shardColumn (W : Nat) (tb : ShardTables) (rows c : Nat) : Array Goldilocks :=
  FixedRootStream.parRange (fun p => fpWord (shardAt W tb p c)) 0 0 rows

theorem shardColumn_eq (S : Sharded Fp) (L : Layout Fp) (hok : slotsOkB L = true) (rows c : Nat) :
    shardColumn S.width (shardTables S L) rows c =
      Array.ofFn (n := rows) fun p => fpWord (S.fixedAt L p.val c) := by
  unfold shardColumn
  rw [FixedRootStream.parRange_eq]
  congr 1
  funext p
  rw [Nat.zero_add, shardAt_eq S L hok]

/-! ## Compact tables -/

/-- Column `k` of the rows of the parts `parts`, part by part (`Compact.rowFixed`). -/
def compactFlat (buses : Buses Fp) (parts : List (CPart Fp)) (k : Nat) : List Fp :=
  parts.flatMap fun q => (List.range q.nrows).map fun c => Compact.rowFixed buses q c k

theorem fixedAt_eq_compactFlat (buses : Buses Fp) (k : Nat) :
    ∀ (parts : List (CPart Fp)) (n r : Nat),
      (⟨n, parts⟩ : Compact Fp).fixedAt buses r k = (compactFlat buses parts k).getD r 0
  | [], n, r => by
    simp [Compact.fixedAt, Compact.at?, Compact.counts, locateBlock, compactFlat]
  | q :: qs, n, r => by
    by_cases hr : r < q.nrows
    · have hat : (⟨n, q :: qs⟩ : Compact Fp).at? r = some (q, r) := by
        simp [Compact.at?, Compact.counts, locateBlock, hr]
      have hfx : (⟨n, q :: qs⟩ : Compact Fp).fixedAt buses r k = Compact.rowFixed buses q r k := by
        unfold Compact.fixedAt Compact.rowFixed
        rw [hat]
      rw [hfx]
      simp only [compactFlat, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa using hr), List.getElem?_map, List.getElem?_range hr]
      rfl
    · have hat : (⟨n, q :: qs⟩ : Compact Fp).at? r = (⟨n, qs⟩ : Compact Fp).at? (r - q.nrows) := by
        simp only [Compact.at?, Compact.counts, List.map_cons, locateBlock, hr, ↓reduceIte]
        cases locateBlock (qs.map CPart.nrows) (r - q.nrows) <;> simp
      have hfx : (⟨n, q :: qs⟩ : Compact Fp).fixedAt buses r k =
          (⟨n, qs⟩ : Compact Fp).fixedAt buses (r - q.nrows) k := by
        unfold Compact.fixedAt
        rw [hat]
      rw [hfx, fixedAt_eq_compactFlat buses k qs n (r - q.nrows)]
      simp only [compactFlat, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]

/-- Column `k` of a compact table of `rows` rows. -/
def compactColumn (buses : Buses Fp) (T : Compact Fp) (rows k : Nat) : Array Goldilocks :=
  let flat := (compactFlat buses T.parts k).toArray
  FixedRootStream.parRange (fun r => fpWord (flat.getD r 0)) 0 0 rows

theorem compactColumn_eq (buses : Buses Fp) (T : Compact Fp) (rows k : Nat) :
    compactColumn buses T rows k = Array.ofFn (n := rows) fun r => fpWord (T.fixedAt buses r.val k) := by
  unfold compactColumn
  rw [FixedRootStream.parRange_eq]
  congr 1
  funext r
  rw [Nat.zero_add]
  obtain ⟨n, parts⟩ := T
  rw [fixedAt_eq_compactFlat buses k parts n r.val, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

/-! ## The columns of a mixed layout -/

/-- The layout and the tables of its shards, computed once. -/
structure Tables where
  S : Sharded Fp
  H : ℕ → ℕ
  HT : ℕ → ℕ
  wideUnits : List (WideUnit Fp)
  tables : List (Compact Fp)
  shards : Array ShardTables

/-- The tables of a mixed layout. -/
def mk (S : Sharded Fp) (H HT : ℕ → ℕ) (wideUnits : List (WideUnit Fp))
    (tables : List (Compact Fp)) : Tables :=
  ⟨S, H, HT, wideUnits, tables,
    ((List.range S.shards.length).map fun k => shardTables S (S.layout k)).toArray⟩

/-- **The fast column source**: column `c` of circuit `ci`, in the order of
`tiling2MixedFixedSpecs` (shards, wide units, compact tables). -/
def col (tb : Tables) (ci c : ℕ) : Array Goldilocks :=
  if ci < tb.S.shards.length then
    shardColumn tb.S.width (tb.shards.getD ci default) (tb.H ci) c
  else if ci < tb.S.shards.length + tb.wideUnits.length then
    match tb.wideUnits[ci - tb.S.shards.length]? with
    | some u => Array.ofFn (n := u.rows) fun r =>
        fpWord (if c = 0 then ((u.keyBase + r.val : ℕ) : Fp) else 0)
    | none => #[]
  else
    match tb.tables[ci - tb.S.shards.length - tb.wideUnits.length]? with
    | some T => compactColumn tb.S.buses T (tb.HT (ci - tb.S.shards.length - tb.wideUnits.length)) c
    | none => #[]

/-- The side condition of the fast source, on the templates of the shards only. -/
def tiling2FastOkB (S : Sharded Fp) : Bool :=
  (List.range S.shards.length).all fun k => slotsOkB (S.layout k)

/-- **`hcol` for the fast source.** -/
theorem col_eq {S : Sharded Fp} {H HT : ℕ → ℕ} {wideUnits : List (WideUnit Fp)}
    {tables : List (Compact Fp)} (hok : tiling2FastOkB S = true) :
    ∀ ci (hci : ci < (tiling2MixedFixedSpecs S H HT wideUnits tables).length),
      ∀ c < ((tiling2MixedFixedSpecs S H HT wideUnits tables)[ci]'hci).width,
        col (mk S H HT wideUnits tables) ci c =
          tilingFixedColumn ((tiling2MixedFixedSpecs S H HT wideUnits tables)[ci]'hci) c := by
  intro ci hci c _
  have hlen := tiling2MixedFixedSpecs_length S H HT wideUnits tables
  have spec_of : ∀ {s : TilingFixedSpec},
      (tiling2MixedFixedSpecs S H HT wideUnits tables)[ci]? = some s →
        (tiling2MixedFixedSpecs S H HT wideUnits tables)[ci]'hci = s := by
    intro s hs
    rw [List.getElem?_eq_getElem hci] at hs
    exact Option.some.inj hs
  by_cases hs : ci < S.shards.length
  · rw [spec_of (tiling2MixedFixedSpecs_shard S H HT wideUnits tables hs)]
    have hk : slotsOkB (S.layout ci) = true := by
      simp only [tiling2FastOkB, List.all_eq_true, List.mem_range] at hok
      exact hok ci hs
    have hsh : (mk S H HT wideUnits tables).shards.getD ci default = shardTables S (S.layout ci) :=
      getD_toArray_map_range _ _ _ hs
    simp only [col, mk, hs, ↓reduceIte]
    rw [show (((List.range S.shards.length).map fun k => shardTables S (S.layout k)).toArray).getD ci default
        = shardTables S (S.layout ci) from hsh, shardColumn_eq S (S.layout ci) hk]
    rfl
  · by_cases hw : ci < S.shards.length + wideUnits.length
    · obtain ⟨t, rfl⟩ : ∃ t, ci = S.shards.length + t := ⟨ci - S.shards.length, by omega⟩
      have ht : t < wideUnits.length := by omega
      rw [spec_of (tiling2MixedFixedSpecs_wide S H HT wideUnits tables ht)]
      simp only [col, mk, hs, hw, ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem ht]
      rfl
    · obtain ⟨t, rfl⟩ : ∃ t, ci = S.shards.length + wideUnits.length + t :=
        ⟨ci - S.shards.length - wideUnits.length, by omega⟩
      have ht : t < tables.length := by rw [hlen] at hci; omega
      rw [spec_of (tiling2MixedFixedSpecs_table S H HT wideUnits tables ht)]
      have e : S.shards.length + wideUnits.length + t - S.shards.length - wideUnits.length = t := by omega
      simp only [col, mk, hs, hw, ↓reduceIte, e, List.getElem?_eq_getElem ht]
      rw [compactColumn_eq]
      rfl

end Tiling2FastColumns

open Tiling2FastColumns in
/-- **`hRoot` from a root run with the fast column source.** One evaluation of
`tiling2FixedRootB p sys commit specs (col (mk S H HT wideUnits tables))` and of
`tiling2FastOkB S`, with `specs := tiling2MixedFixedSpecs S H HT wideUnits tables`, gives the
key's commitment as `FixedKeygen.fixedRoot` of the layout's fixed traces. -/
theorem tiling2FixedRootB_root_fast {p : FixedRootStream.StreamPar}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {commit : Option (Array Digest)}
    {S : Sharded Fp} {H HT : ℕ → ℕ} {wideUnits : List (WideUnit Fp)} {tables : List (Compact Fp)}
    (hok : tiling2FastOkB S = true)
    (h : tiling2FixedRootB p sys commit (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (col (mk S H HT wideUnits tables)) = true) :
    commit = some #[FixedKeygen.fixedRoot sys (tiling2MixedFixedTrace S H HT wideUnits tables)] :=
  tiling2FixedRootB_root (col_eq hok) h

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.Tiling2FastColumns.col_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tiling2FastColumns.col_eq

/-- info: 'Ix.Cert.ProgramBridge.tiling2FixedRootB_root_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2FixedRootB_root_fast

end Ix.Cert.ProgramBridge

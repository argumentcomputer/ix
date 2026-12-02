import Ix.Cert.MultiStark.FixedTables
import Aiur.MultiStarkBridge

/-! # The fixed tables against their lowered circuits (`Ix.Cert.MultiStark.FixedTablesLowering`)

Two descriptions of the fixed tables of an Aiur program meet here:

* `Source.fixedTables` (`Ix.Cert.MultiStark.FixedTables`) computes the rows the key's
  preprocessed commitment is the root of;
* `lowerFixedTables` (`Aiur.MultiStarkSpec`) builds the circuits that read those rows through
  `AirExpr.preprocessed` columns, from the map metadata `fixedMapsOfBytecode`.

For a bytecode program `b` over the naturals:

* `groupFixedMaps_fixedMapsOfBytecode`: the groups of `lowerFixedTables` are the groups of
  `Source.groups`, in order, with the same row counts and the same member maps;
* `lowerFixedTables_shape`: every lowered circuit has the width and height of its fixed table, and
  `lowerGroupCircuit_lookups` names the preprocessed columns its lookups read: map `mi` of the
  group reads its input and output tables at the offsets `Source.columns` gives them;
* `fixedLookup_eval`: on row `r` of the fixed table, the lookup of map `mi` evaluates to the call
  tuple `[callTag, fnCount + mi] ++ input[src] ++ output[src]`, `src = if r < n then r else 0`;
* `fixedTablesValid_ofBytecode`: `FixedTablesValid` for traces whose preprocessed rows are the
  rows of the fixed tables, given that every such call tuple is an encoded map claim of the
  source system (`Source.ClaimsCovered`).

The fixed tables hold `Goldilocks.ofNat v`, the value reduced modulo `p`; a lowered circuit over a
field `G` of characteristic `p` reads `(v : G)`. The row semantics needs every row of the tables
a map names, up to the row count of its input table, to have the width of its table's first row;
`Source.shapeOk` decides that.
-/

namespace Ix.Cert.MultiStark.FixedTables

open CertiFri.P3 (Goldilocks)
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge

/-! ## The map metadata of a bytecode program -/

/-- The metadata of map `m`, the `mi`-th map of `bc`, as `crates/aiur/src/trace/stark/tables.rs`
reads it: callable ids number the functions, then the maps. -/
def fixedMapMeta {F : Type} (bc : Aiur.Execution.Bytecode F) (m : Aiur.Execution.Map) (mi : Nat) :
    FixedMapMeta :=
  let inTable := bc.tables[m.input]?.getD ⟨"", .tuple [], []⟩
  let inWidth := (inTable.rows.head?.map List.length).getD 0
  let outTable := bc.tables[m.output]?.getD ⟨"", .tuple [], []⟩
  let outWidth := (outTable.rows.head?.map List.length).getD 0
  { name := m.name
    callableId := bc.functions.length + mi
    inputTableId := m.input
    outputTableId := m.output
    inputTableName := inTable.name
    rowCount := inTable.rows.length
    inputWidth := inWidth
    outputWidth := outWidth }

/-- The fixed-map metadata of a bytecode program, one entry per map, in program order. -/
def fixedMapsOfBytecode {F : Type} (bc : Aiur.Execution.Bytecode F) : List FixedMapMeta :=
  bc.maps.zipIdx.map fun (m, mi) => fixedMapMeta bc m mi

theorem fixedMapsOfBytecode_getElem? {F : Type} (bc : Aiur.Execution.Bytecode F) (mi : Nat) :
    (fixedMapsOfBytecode bc)[mi]? = bc.maps[mi]?.map fun m => fixedMapMeta bc m mi := by
  simp only [fixedMapsOfBytecode, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases bc.maps[mi]? <;> simp

theorem length_fixedMapsOfBytecode {F : Type} (bc : Aiur.Execution.Bytecode F) :
    (fixedMapsOfBytecode bc).length = bc.maps.length := by
  simp [fixedMapsOfBytecode]

/-! ## The source of a bytecode program -/

/-- Row `r` of table `t` (empty when either is missing). -/
def Source.row (s : Source) (t r : Nat) : Array Nat := (s.tables.getD t #[]).getD r #[]

/-- Every table a map names has, up to the row count of the map's input table, rows of the width
of its first row. -/
def Source.shapeOk (s : Source) : Bool :=
  s.maps.all fun (i, o) => [i, o].all fun t =>
    (List.range (s.rowCount i)).all fun r => (s.row t r).size == s.tableWidth t

/-- The default table of `fixedMapMeta`. -/
abbrev emptyTable : Aiur.Execution.Table Nat := ⟨"", .tuple [], []⟩

theorem Source.ofBytecode_maps (b : Aiur.Execution.Bytecode Nat) :
    (Source.ofBytecode b).maps = (b.maps.map fun m => (m.input, m.output)).toArray := by
  simp [Source.ofBytecode]

theorem Source.rowCount_ofBytecode (b : Aiur.Execution.Bytecode Nat) (t : Nat) :
    (Source.ofBytecode b).rowCount t = (b.tables[t]?.getD emptyTable).rows.length := by
  simp only [Source.rowCount, Source.ofBytecode, Array.getD_eq_getD_getElem?]
  cases h : b.tables[t]? <;> simp [h]

theorem Source.tableWidth_ofBytecode (b : Aiur.Execution.Bytecode Nat) (t : Nat) :
    (Source.ofBytecode b).tableWidth t =
      ((b.tables[t]?.getD emptyTable).rows.head?.map List.length).getD 0 := by
  simp only [Source.tableWidth, Source.ofBytecode, Array.getD_eq_getD_getElem?]
  cases h : b.tables[t]? with
  | none => simp [h]
  | some tb => cases hr : tb.rows <;> simp [h, hr]

theorem Source.maps_getD_ofBytecode (b : Aiur.Execution.Bytecode Nat) {mi : Nat}
    {m : Aiur.Execution.Map} (hm : b.maps[mi]? = some m) :
    (Source.ofBytecode b).maps.getD mi (0, 0) = (m.input, m.output) := by
  simp [Source.ofBytecode_maps, Array.getD_eq_getD_getElem?, hm]

theorem fixedMapMeta_fields (b : Aiur.Execution.Bytecode Nat) {mi : Nat}
    {m : Aiur.Execution.Map} (hm : b.maps[mi]? = some m) :
    let s := Source.ofBytecode b
    let M := fixedMapMeta b m mi
    M.inputTableId = (s.maps.getD mi (0, 0)).1 ∧ M.outputTableId = (s.maps.getD mi (0, 0)).2 ∧
      M.inputWidth = s.tableWidth (s.maps.getD mi (0, 0)).1 ∧
      M.outputWidth = s.tableWidth (s.maps.getD mi (0, 0)).2 ∧
      M.callableId = b.functions.length + mi ∧
      M.rowCount = s.rowCount (s.maps.getD mi (0, 0)).1 := by
  simp only [Source.maps_getD_ofBytecode b hm, Source.tableWidth_ofBytecode,
    Source.rowCount_ofBytecode]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The groups -/

/-- One step of `groupFixedMaps`. -/
def metaGroupStep (groups : List (String × Nat × List FixedMapMeta)) (m : FixedMapMeta) :
    List (String × Nat × List FixedMapMeta) :=
  match groups.findIdx? (fun (_, rows, _) => rows == m.rowCount) with
  | some idx => groups.modify idx fun (nm, rows, ms) => (nm, rows, ms ++ [m])
  | none => groups ++ [(m.inputTableName, m.rowCount, [m])]

theorem groupFixedMaps_eq (maps : List FixedMapMeta) :
    groupFixedMaps maps = maps.foldl metaGroupStep [] := rfl

/-- One step of `Source.groups`. -/
def Source.groupStep (s : Source) (gs : Array (Nat × Array Nat)) (x : (Nat × Nat) × Nat) :
    Array (Nat × Array Nat) :=
  match gs.findIdx? (fun g => s.rowCount g.1 == s.rowCount x.1.1) with
  | some i => gs.modify i fun g => (g.1, g.2.push x.2)
  | none => gs.push (x.1.1, #[x.2])

theorem Source.groups_eq (s : Source) :
    s.groups = s.maps.zipIdx.toList.foldl s.groupStep #[] := by
  rw [Array.foldl_toList]; rfl

/-- A group of `Source.groups` as `groupFixedMaps` describes it: the name of its input table, its
row count and the metadata of its maps. -/
def groupView (b : Aiur.Execution.Bytecode Nat) (g : Nat × Array Nat) :
    String × Nat × List FixedMapMeta :=
  ((b.tables[g.1]?.getD emptyTable).name, (Source.ofBytecode b).rowCount g.1,
    g.2.toList.filterMap fun mi => (fixedMapsOfBytecode b)[mi]?)

theorem foldl_map_comm {α β γ δ : Type} (f : α → β → α) (g : γ → δ → γ) (v : γ → α)
    (e : δ → β) (P : δ → Prop) (h : ∀ x c, P x → f (v c) (e x) = v (g c x)) :
    ∀ (xs : List δ) (c : γ), (∀ x ∈ xs, P x) → (xs.map e).foldl f (v c) = v (xs.foldl g c)
  | [], _, _ => rfl
  | x :: xs, c, hP => by
    simp only [List.map_cons, List.foldl_cons]
    rw [h x c (hP x List.mem_cons_self)]
    exact foldl_map_comm f g v e P h xs _ fun y hy => hP y (List.mem_cons_of_mem _ hy)

theorem map_modify_comm {α β : Type} (l : List α) (i : Nat) (f : α → α) (g : β → β) (v : α → β)
    (h : ∀ a, v (f a) = g (v a)) : (l.modify i f).map v = (l.map v).modify i g := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_modify]
  split <;> simp [h]

theorem array_findIdx?_eq {α : Type} (c : Array α) (p : α → Bool) :
    c.findIdx? p = c.toList.findIdx? p := by
  cases c; exact List.findIdx?_toArray p _

theorem groupStep_view (b : Aiur.Execution.Bytecode Nat) (c : Array (Nat × Array Nat))
    (m : Aiur.Execution.Map) (mi : Nat) (hm : b.maps[mi]? = some m) :
    metaGroupStep (c.toList.map (groupView b)) (fixedMapMeta b m mi) =
      ((Source.ofBytecode b).groupStep c ((m.input, m.output), mi)).toList.map (groupView b) := by
  have hrow : (fixedMapMeta b m mi).rowCount = (Source.ofBytecode b).rowCount m.input := by
    rw [Source.rowCount_ofBytecode]; rfl
  have hget : (fixedMapsOfBytecode b)[mi]? = some (fixedMapMeta b m mi) := by
    rw [fixedMapsOfBytecode_getElem?, hm]; rfl
  unfold metaGroupStep Source.groupStep
  have hfind : (c.toList.map (groupView b)).findIdx?
      (fun (_, rows, _) => rows == (fixedMapMeta b m mi).rowCount) =
      c.findIdx? (fun g => (Source.ofBytecode b).rowCount g.1 ==
        (Source.ofBytecode b).rowCount ((m.input, m.output), mi).1.1) := by
    rw [List.findIdx?_map, array_findIdx?_eq, hrow]; rfl
  rw [hfind]
  cases c.findIdx? (fun g => (Source.ofBytecode b).rowCount g.1 ==
      (Source.ofBytecode b).rowCount ((m.input, m.output), mi).1.1) with
  | some i =>
    rw [Array.toList_modify, map_modify_comm]
    intro g
    simp [groupView, Array.toList_push, List.filterMap_append, hget]
  | none =>
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    congr 2
    simp [groupView, hget, fixedMapMeta, Source.rowCount_ofBytecode]

/-- **The groups of the lowered fixed tables are the groups of the source**: `groupFixedMaps` on
the metadata of a bytecode program lists, in order, the groups of `Source.groups`, each with the
name of its input table, its row count and the metadata of its maps in group order. -/
theorem groupFixedMaps_fixedMapsOfBytecode (b : Aiur.Execution.Bytecode Nat) :
    groupFixedMaps (fixedMapsOfBytecode b) =
      (Source.ofBytecode b).groups.toList.map (groupView b) := by
  rw [groupFixedMaps_eq, Source.groups_eq, fixedMapsOfBytecode]
  have hzip : (Source.ofBytecode b).maps.zipIdx.toList =
      b.maps.zipIdx.map fun x => ((x.1.input, x.1.output), x.2) := by
    rw [Source.ofBytecode_maps, Array.toList_zipIdx]
    simp [List.zipIdx_map]
  rw [hzip, List.foldl_map (l := b.maps.zipIdx) (g := (Source.ofBytecode b).groupStep)]
  exact foldl_map_comm metaGroupStep
    (fun c (x : Aiur.Execution.Map × Nat) =>
      (Source.ofBytecode b).groupStep c ((x.1.input, x.1.output), x.2))
    (fun c => c.toList.map (groupView b)) (fun x => fixedMapMeta b x.1 x.2)
    (fun x => b.maps[x.2]? = some x.1) (fun x c hx => groupStep_view b c x.1 x.2 hx)
    b.maps.zipIdx #[] (fun x hx => List.mem_zipIdx_iff_getElem?.mp hx)

theorem length_groupFixedMaps_fixedMapsOfBytecode (b : Aiur.Execution.Bytecode Nat) :
    (groupFixedMaps (fixedMapsOfBytecode b)).length = (Source.ofBytecode b).groups.size := by
  simp [groupFixedMaps_fixedMapsOfBytecode]

/-- Every map of a group is a map of the source, and its input table has the row count of the
group's. -/
theorem Source.groups_mem (s : Source) {g : Nat × Array Nat} (hg : g ∈ s.groups) {mi : Nat}
    (hmi : mi ∈ g.2) : mi < s.maps.size ∧ s.rowCount (s.maps.getD mi (0, 0)).1 = s.rowCount g.1 := by
  let Inv (c : Array (Nat × Array Nat)) : Prop := ∀ g ∈ c.toList, ∀ mi ∈ g.2.toList,
    mi < s.maps.size ∧ s.rowCount (s.maps.getD mi (0, 0)).1 = s.rowCount g.1
  have step : ∀ (xs : List ((Nat × Nat) × Nat)) (c : Array (Nat × Array Nat)),
      (∀ x ∈ xs, s.maps[x.2]? = some x.1) → Inv c → Inv (xs.foldl s.groupStep c) := by
    intro xs
    induction xs with
    | nil => intro c _ hc; exact hc
    | cons x rest ih =>
      intro c hxs hc
      simp only [List.foldl_cons]
      apply ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have hx := hxs x List.mem_cons_self
      have hxlt : x.2 < s.maps.size := by
        rcases (Array.getElem?_eq_some_iff.mp hx) with ⟨h, _⟩; exact h
      have hxget : s.maps.getD x.2 (0, 0) = x.1 := by
        simp [Array.getD_eq_getD_getElem?, hx]
      unfold Source.groupStep
      cases hf : c.findIdx? (fun g => s.rowCount g.1 == s.rowCount x.1.1) with
      | some i =>
        obtain ⟨hi, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
        intro g' hg' mi' hmi'
        rw [Array.toList_modify] at hg'
        rw [List.mem_iff_getElem] at hg'
        obtain ⟨n, hn, rfl⟩ := hg'
        simp only [List.getElem_modify] at hmi' ⊢
        split at hmi'
        · rename_i hin
          subst hin
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmi'
          simp only [Array.getElem_toList] at hmi' ⊢
          rcases hmi' with hmi' | rfl
          · exact hc _ (Array.getElem_mem_toList _) _ hmi'
          · refine ⟨hxlt, ?_⟩
            rw [hxget]; exact (beq_iff_eq.mp hpi).symm
        · simp only [show ¬(i = n) by assumption, ↓reduceIte]
          exact hc _ (List.getElem_mem _) _ hmi'
      | none =>
        intro g' hg' mi' hmi'
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hg'
        rcases hg' with hg' | rfl
        · exact hc g' hg' mi' hmi'
        · replace hmi' : mi' = x.2 := by simpa using hmi'
          subst hmi'
          exact ⟨hxlt, by rw [hxget]⟩
  have hinv := step s.maps.zipIdx.toList #[]
    (fun x hx => by
      rw [Array.toList_zipIdx] at hx
      have := List.mem_zipIdx_iff_getElem?.mp hx
      simpa using this)
    (fun g hg => by simp at hg)
  rw [← Source.groups_eq] at hinv
  exact hinv g (Array.mem_toList_iff.mpr hg) mi (Array.mem_toList_iff.mpr hmi)

/-! ## The columns of a group -/

/-- Add table `t` to the columns and width of a group: one table of a step of `Source.columns`. -/
def Source.addTable (s : Source) (acc : Array (Nat × Nat) × Nat) (t : Nat) :
    Array (Nat × Nat) × Nat :=
  if acc.1.any (·.1 == t) then acc else (acc.1.push (t, acc.2), acc.2 + s.tableWidth t)

/-- One step of `Source.columns`: the input, then the output table of map `mi`. -/
def Source.colStep (s : Source) (acc : Array (Nat × Nat) × Nat) (mi : Nat) :
    Array (Nat × Nat) × Nat :=
  s.addTable (s.addTable acc (s.maps.getD mi (0, 0)).1) (s.maps.getD mi (0, 0)).2

theorem Source.columns_eq (s : Source) (maps : Array Nat) :
    s.columns maps = maps.toList.foldl s.colStep (#[], 1) := by
  rw [Array.foldl_toList]; rfl

/-- Consecutive columns: `cs` lists tables with their first columns, the first at `n`, each
after the previous one's `wd` columns, and the last ending at `m`. -/
def Consec (wd : Nat → Nat) : Nat → List (Nat × Nat) → Nat → Prop
  | n, [], m => n = m
  | n, p :: rest, m => p.2 = n ∧ Consec wd (n + wd p.1) rest m

theorem Consec.snoc {wd : Nat → Nat} {t : Nat} :
    ∀ {cs : List (Nat × Nat)} {n m : Nat}, Consec wd n cs m →
      Consec wd n (cs ++ [(t, m)]) (m + wd t)
  | [], n, m, h => by
    simp only [Consec] at h; subst h; exact ⟨rfl, rfl⟩
  | p :: rest, n, m, h => ⟨h.1, Consec.snoc h.2⟩

theorem Source.addTable_spec (s : Source) (C : Array (Nat × Nat)) (w t : Nat) :
    (∃ D, (s.addTable (C, w) t).1.toList = C.toList ++ D ∧ ∀ p ∈ D, p.1 = t) ∧
      t ∈ (s.addTable (C, w) t).1.toList.map Prod.fst ∧
      (Consec s.tableWidth 1 C.toList w →
        Consec s.tableWidth 1 (s.addTable (C, w) t).1.toList (s.addTable (C, w) t).2) := by
  unfold Source.addTable
  split
  · rename_i hany
    refine ⟨⟨[], by simp, by simp⟩, ?_, fun h => h⟩
    obtain ⟨p, hp, hpt⟩ := Array.any_eq_true'.mp hany
    exact List.mem_map.mpr ⟨p, Array.mem_toList_iff.mpr hp, beq_iff_eq.mp hpt⟩
  · refine ⟨⟨[(t, w)], by simp, by simp⟩, by simp, fun h => ?_⟩
    simpa [Array.toList_push] using h.snoc

theorem Source.columns_spec (s : Source) (ids : Array Nat) :
    Consec s.tableWidth 1 (s.columns ids).1.toList (s.columns ids).2 ∧
      (∀ p ∈ (s.columns ids).1.toList, ∃ mi ∈ ids.toList,
        p.1 = (s.maps.getD mi (0, 0)).1 ∨ p.1 = (s.maps.getD mi (0, 0)).2) ∧
      ∀ mi ∈ ids.toList, (s.maps.getD mi (0, 0)).1 ∈ (s.columns ids).1.toList.map Prod.fst ∧
        (s.maps.getD mi (0, 0)).2 ∈ (s.columns ids).1.toList.map Prod.fst := by
  rw [Source.columns_eq]
  have key : ∀ (xs pre : List Nat) (C : Array (Nat × Nat)) (w : Nat),
      Consec s.tableWidth 1 C.toList w →
      (∀ p ∈ C.toList, ∃ mi ∈ pre,
        p.1 = (s.maps.getD mi (0, 0)).1 ∨ p.1 = (s.maps.getD mi (0, 0)).2) →
      (∀ mi ∈ pre, (s.maps.getD mi (0, 0)).1 ∈ C.toList.map Prod.fst ∧
        (s.maps.getD mi (0, 0)).2 ∈ C.toList.map Prod.fst) →
      let R := xs.foldl s.colStep (C, w)
      Consec s.tableWidth 1 R.1.toList R.2 ∧
        (∀ p ∈ R.1.toList, ∃ mi ∈ pre ++ xs,
          p.1 = (s.maps.getD mi (0, 0)).1 ∨ p.1 = (s.maps.getD mi (0, 0)).2) ∧
        ∀ mi ∈ pre ++ xs, (s.maps.getD mi (0, 0)).1 ∈ R.1.toList.map Prod.fst ∧
          (s.maps.getD mi (0, 0)).2 ∈ R.1.toList.map Prod.fst := by
    intro xs
    induction xs with
    | nil =>
      intro pre C w h1 h2 h3
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨h1, h2, h3⟩
    | cons mi rest ih =>
      intro pre C w h1 h2 h3
      simp only [List.foldl_cons]
      have e := ih (pre ++ [mi]) (s.colStep (C, w) mi).1 (s.colStep (C, w) mi).2
      simp only [List.append_assoc, List.singleton_append] at e
      apply e
      · unfold Source.colStep
        exact (s.addTable_spec _ _ _).2.2 ((s.addTable_spec _ _ _).2.2 h1)
      · intro p hp
        unfold Source.colStep at hp
        obtain ⟨⟨D2, hD2, hD2t⟩, -, -⟩ := s.addTable_spec (s.addTable (C, w) (s.maps.getD mi (0, 0)).1).1
          (s.addTable (C, w) (s.maps.getD mi (0, 0)).1).2 (s.maps.getD mi (0, 0)).2
        obtain ⟨⟨D1, hD1, hD1t⟩, -, -⟩ := s.addTable_spec C w (s.maps.getD mi (0, 0)).1
        rw [hD2, hD1] at hp
        simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · obtain ⟨mi', hmi', h⟩ := h2 p hp
          exact ⟨mi', List.mem_append_left _ hmi', h⟩
        · exact ⟨mi, by simp, Or.inl (hD1t p hp)⟩
        · exact ⟨mi, by simp, Or.inr (hD2t p hp)⟩
      · intro mi' hmi'
        unfold Source.colStep
        obtain ⟨⟨D2, hD2, -⟩, hin2, -⟩ := s.addTable_spec (s.addTable (C, w) (s.maps.getD mi (0, 0)).1).1
          (s.addTable (C, w) (s.maps.getD mi (0, 0)).1).2 (s.maps.getD mi (0, 0)).2
        obtain ⟨⟨D1, hD1, -⟩, hin1, -⟩ := s.addTable_spec C w (s.maps.getD mi (0, 0)).1
        have hsub : ∀ t ∈ C.toList.map Prod.fst, t ∈
            (s.addTable (s.addTable (C, w) (s.maps.getD mi (0, 0)).1)
              (s.maps.getD mi (0, 0)).2).1.toList.map Prod.fst := by
          intro t ht; rw [hD2, hD1]; simp only [List.map_append, List.mem_append]; exact Or.inl (Or.inl ht)
        rcases List.mem_append.mp hmi' with hmi' | hmi'
        · exact ⟨hsub _ (h3 mi' hmi').1, hsub _ (h3 mi' hmi').2⟩
        · simp only [List.mem_singleton] at hmi'
          subst hmi'
          refine ⟨?_, hin2⟩
          rw [hD2]; simp only [List.map_append, List.mem_append]; exact Or.inl hin1
  simpa using key ids.toList [] #[] 1 rfl (by simp) (by simp)

/-! ## The lowered circuit of a group -/

section Lowered

variable {F : Type} [Field F]

/-- Add table `t` of width `w` to the lowered columns of a group: the new width, the columns, and
the first column of `t`. -/
def addCol (width : Nat) (cols : List (Nat × Nat × Nat)) (t w : Nat) :
    Nat × List (Nat × Nat × Nat) × Nat :=
  match cols.find? (fun (tid, _, _) => tid == t) with
  | some (_, start, _) => (width, cols, start)
  | none => (width + w, cols ++ [(t, width, w)], width)

/-- One step of the fold of `lowerFixedTables`. -/
def lowerStep (height : Nat) :
    Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F) → FixedMapMeta × Nat →
      Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F) :=
  fun (width, cols, lookups, constraints) (m, colIdx) =>
    let (width1, cols1, inOff) := addCol width cols m.inputTableId m.inputWidth
    let (width2, cols2, outOff) := addCol width1 cols1 m.outputTableId m.outputWidth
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

/-- The circuit `lowerFixedTables` builds for one group. -/
def lowerGroupCircuit (logBlowup : Nat) (g : String × Nat × List FixedMapMeta) : CircuitInput F :=
  let height := nextPow2 g.2.1
  let res := g.2.2.zipIdx.foldl (lowerStep height) (1, [], [], [])
  { name := s!"<table:{g.1}>"
    mainWidth := g.2.2.length
    preprocessed := if height == 0 then {} else ⟨res.1, height⟩
    constraints := res.2.2.2
    lookups := res.2.2.1
    lookupGroupSize := if pairLookups g.2.2.length height logBlowup then 2 else 1 }

theorem lowerFixedTables_eq (maps : List FixedMapMeta) (logBlowup : Nat) :
    lowerFixedTables (F := F) maps logBlowup =
      (groupFixedMaps maps).map (lowerGroupCircuit logBlowup) := rfl

theorem lowerStep_spec {height : Nat} (hh : height ≠ 0) (w : Nat) (L : List (Nat × Nat × Nat))
    (lk : List (AirLookup F)) (cs : List (AirExpr F)) (M : FixedMapMeta) (j : Nat)
    {w1 w2 off1 off2 : Nat} {L1 L2 : List (Nat × Nat × Nat)}
    (h1 : addCol w L M.inputTableId M.inputWidth = (w1, L1, off1))
    (h2 : addCol w1 L1 M.outputTableId M.outputWidth = (w2, L2, off2)) :
    lowerStep height (w, L, lk, cs) (M, j) =
      (w2, L2, lk ++ [AirLookup.pull (.main j)
        ([.const (callTag : F), .const (M.callableId : F)] ++
          (List.range M.inputWidth).map (fun k => AirExpr.preprocessed (off1 + k)) ++
          (List.range M.outputWidth).map (fun k => AirExpr.preprocessed (off2 + k)))], cs) := by
  have hh' : (height == 0) = false := by simpa using hh
  simp only [lowerStep, h1, h2, hh', Bool.false_eq_true, ↓reduceIte]

/-- The table and first column of a lowered column. -/
def colKey (c : Nat × Nat × Nat) : Nat × Nat := (c.1, c.2.1)

/-- The first column of table `t` in the columns `C` of a group. -/
def colStart (C : List (Nat × Nat)) (t : Nat) : Nat :=
  ((C.find? (·.1 == t)).map (·.2)).getD 0

theorem colStart_append {C : List (Nat × Nat)} {t : Nat} (ht : t ∈ C.map Prod.fst)
    (D : List (Nat × Nat)) : colStart (C ++ D) t = colStart C t := by
  have hs : (C.find? (·.1 == t)).isSome := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact List.find?_isSome.mpr ⟨p, hp, by simp⟩
  unfold colStart
  rw [List.find?_append]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  simp [hq]

theorem colStart_mem {C : List (Nat × Nat)} {t : Nat} (ht : t ∈ C.map Prod.fst) :
    (t, colStart C t) ∈ C := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  cases hq : C.find? (·.1 == p.1) with
  | none => exact absurd hq (Option.isSome_iff_ne_none.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩))
  | some q =>
    have hq1 : q.1 = p.1 := by simpa using List.find?_some hq
    have hmem := List.mem_of_find?_eq_some hq
    simp only [colStart, hq, Option.map_some, Option.getD_some]
    rw [← hq1]; exact hmem

theorem addCol_sim (s : Source) (w : Nat) (L : List (Nat × Nat × Nat)) (C : Array (Nat × Nat))
    (t : Nat) (hL : L.map colKey = C.toList) :
    (addCol w L t (s.tableWidth t)).1 = (s.addTable (C, w) t).2 ∧
      (addCol w L t (s.tableWidth t)).2.1.map colKey = (s.addTable (C, w) t).1.toList ∧
      (addCol w L t (s.tableWidth t)).2.2 = colStart (s.addTable (C, w) t).1.toList t := by
  have hfindC : C.toList.find? (·.1 == t) =
      (L.find? (fun (tid, _, _) => tid == t)).map colKey := by
    rw [← hL, List.find?_map]; rfl
  unfold addCol Source.addTable
  cases hf : L.find? (fun (tid, _, _) => tid == t) with
  | none =>
    have hnone : C.toList.find? (·.1 == t) = none := by rw [hfindC, hf]; rfl
    have hany : C.any (·.1 == t) = false := by
      rw [← Array.any_toList]
      apply List.any_eq_false.mpr
      intro p hp
      have := List.find?_eq_none.mp hnone p hp
      simpa using this
    simp [hany, hL, colStart, List.find?_append, hnone, colKey]
  | some c =>
    obtain ⟨a, st, x⟩ := c
    have hc : C.toList.find? (·.1 == t) = some (a, st) := by rw [hfindC, hf]; rfl
    have hany : C.any (·.1 == t) = true := by
      rw [← Array.any_toList]
      exact List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some hc,
        List.find?_some (p := fun x : Nat × Nat => x.1 == t) hc⟩
    simp [hany, hL, colStart, hc]

/-- The lookup of map `x.1`, the `x.2`-th map of its group, whose tables have the columns `C`:
it pulls the call of callable `fnCount + x.1` on the input row and output row it reads. -/
def fixedLookup (s : Source) (fnCount : Nat) (C : List (Nat × Nat)) (x : Nat × Nat) :
    AirLookup F :=
  AirLookup.pull (.main x.2)
    ([.const (callTag : F), .const ((fnCount + x.1 : Nat) : F)] ++
      (List.range (s.tableWidth (s.maps.getD x.1 (0, 0)).1)).map
        (fun k => AirExpr.preprocessed (colStart C (s.maps.getD x.1 (0, 0)).1 + k)) ++
      (List.range (s.tableWidth (s.maps.getD x.1 (0, 0)).2)).map
        (fun k => AirExpr.preprocessed (colStart C (s.maps.getD x.1 (0, 0)).2 + k)))

theorem fixedLookup_append (s : Source) (fnCount : Nat) {C : List (Nat × Nat)} (D : List (Nat × Nat))
    {x : Nat × Nat} (h1 : (s.maps.getD x.1 (0, 0)).1 ∈ C.map Prod.fst)
    (h2 : (s.maps.getD x.1 (0, 0)).2 ∈ C.map Prod.fst) :
    fixedLookup (F := F) s fnCount (C ++ D) x = fixedLookup s fnCount C x := by
  simp only [fixedLookup, colStart_append h1, colStart_append h2]

theorem lowerStep_fold (b : Aiur.Execution.Bytecode Nat) {height : Nat} (hh : height ≠ 0) :
    ∀ (ids pre : List Nat) (w : Nat) (L : List (Nat × Nat × Nat)) (lk : List (AirLookup F))
      (cs : List (AirExpr F)) (C : Array (Nat × Nat)),
      (∀ mi ∈ ids, mi < b.maps.length) →
      L.map colKey = C.toList →
      lk = pre.zipIdx.map (fixedLookup (Source.ofBytecode b) b.functions.length C.toList) →
      (∀ mi ∈ pre, ((Source.ofBytecode b).maps.getD mi (0, 0)).1 ∈ C.toList.map Prod.fst ∧
        ((Source.ofBytecode b).maps.getD mi (0, 0)).2 ∈ C.toList.map Prod.fst) →
      let res := ((ids.filterMap fun mi => (fixedMapsOfBytecode b)[mi]?).zipIdx pre.length).foldl
        (lowerStep height) (w, L, lk, cs)
      let src := ids.foldl (Source.ofBytecode b).colStep (C, w)
      res.1 = src.2 ∧ res.2.2.1 =
        (pre ++ ids).zipIdx.map (fixedLookup (Source.ofBytecode b) b.functions.length src.1.toList) := by
  intro ids
  induction ids with
  | nil =>
    intro pre w L lk cs C _ _ hlk _
    simp [hlk]
  | cons mi rest ih =>
    intro pre w L lk cs C hids hL hlk hpre
    set s := Source.ofBytecode b
    have hlt : mi < b.maps.length := hids mi List.mem_cons_self
    have hm : b.maps[mi]? = some b.maps[mi] := List.getElem?_eq_getElem hlt
    have hget : (fixedMapsOfBytecode b)[mi]? = some (fixedMapMeta b b.maps[mi] mi) := by
      rw [fixedMapsOfBytecode_getElem?, hm]; rfl
    obtain ⟨hin, hout, hiw, how, hcid, -⟩ := fixedMapMeta_fields b hm
    set M := fixedMapMeta b b.maps[mi] mi
    set i := (s.maps.getD mi (0, 0)).1
    set o := (s.maps.getD mi (0, 0)).2
    simp only [List.filterMap_cons, hget, List.zipIdx_cons, List.foldl_cons]
    -- the two tables of the step
    obtain ⟨e1w, e1L, e1o⟩ := addCol_sim s w L C i hL
    set q1 := s.addTable (C, w) i
    obtain ⟨e2w, e2L, e2o⟩ := addCol_sim s (addCol w L i (s.tableWidth i)).1
      (addCol w L i (s.tableWidth i)).2.1 q1.1 o (by rw [e1L])
    set q2 := s.addTable (q1.1, (addCol w L i (s.tableWidth i)).1) o
    obtain ⟨⟨D1, hD1, -⟩, hin1, -⟩ := s.addTable_spec C w i
    obtain ⟨⟨D2, hD2, -⟩, hin2, -⟩ := s.addTable_spec q1.1 (addCol w L i (s.tableWidth i)).1 o
    have hiw' : M.inputWidth = s.tableWidth i := hiw
    have how' : M.outputWidth = s.tableWidth o := how
    have hq2' : q2.1.toList = q1.1.toList ++ D2 := hD2
    have hcs : colStart q1.1.toList i = colStart q2.1.toList i := by
      rw [hq2', colStart_append (hin1 : i ∈ q1.1.toList.map Prod.fst)]
    have hstep : lowerStep height (w, L, lk, cs) (M, pre.length) =
        ((addCol (addCol w L i (s.tableWidth i)).1 (addCol w L i (s.tableWidth i)).2.1 o
            (s.tableWidth o)).1,
          (addCol (addCol w L i (s.tableWidth i)).1 (addCol w L i (s.tableWidth i)).2.1 o
            (s.tableWidth o)).2.1,
          lk ++ [fixedLookup s b.functions.length q2.1.toList (mi, pre.length)], cs) := by
      rw [lowerStep_spec hh w L lk cs M pre.length
        (show addCol w L M.inputTableId M.inputWidth = _ by rw [hin, hiw'])
        (show addCol _ _ M.outputTableId M.outputWidth = _ by rw [hout, how'])]
      simp only [fixedLookup, hcid, hiw', how', e1o, e2o, hcs]
      rfl
    rw [hstep]
    have hcol : s.colStep (C, w) mi = q2 := by
      have : q2 = s.addTable (q1.1, q1.2) o := by simp only [q2]; rw [e1w]
      rw [this]; rfl
    have e := ih (pre ++ [mi])
      q2.2
      (addCol (addCol w L i (s.tableWidth i)).1 (addCol w L i (s.tableWidth i)).2.1 o (s.tableWidth o)).2.1
      (lk ++ [fixedLookup s b.functions.length q2.1.toList
      (mi, pre.length)]) cs q2.1 (fun x hx => hids x (List.mem_cons_of_mem _ hx)) e2L ?_ ?_
    · simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at e
      rw [hcol, e2w]
      exact e
    · rw [List.zipIdx_append, List.map_append, hlk]
      have hq2 : q2.1.toList = C.toList ++ (D1 ++ D2) := by
        rw [show q2.1.toList = _ from hD2, hD1, List.append_assoc]
      congr 1
      · apply List.map_congr_left
        intro x hx
        have hx1 : x.1 ∈ pre :=
          List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
        rw [hq2, fixedLookup_append s _ _ (hpre x.1 hx1).1 (hpre x.1 hx1).2]
      · simp
    · intro mi' hmi'
      have hq2 : q2.1.toList = C.toList ++ (D1 ++ D2) := by
        rw [show q2.1.toList = _ from hD2, hD1, List.append_assoc]
      have hsub : ∀ t ∈ C.toList.map Prod.fst, t ∈ q2.1.toList.map Prod.fst := by
        intro t ht; rw [hq2, List.map_append]; exact List.mem_append_left _ ht
      rcases List.mem_append.mp hmi' with hmi' | hmi'
      · exact ⟨hsub _ (hpre mi' hmi').1, hsub _ (hpre mi' hmi').2⟩
      · simp only [List.mem_singleton] at hmi'
        subst hmi'
        refine ⟨?_, hin2⟩
        rw [show q2.1.toList = _ from hD2, List.map_append]
        exact List.mem_append_left _ hin1

theorem nextPow2_eq_nextPowerOfTwo {n : Nat} (hn : n ≠ 0) : nextPow2 n = n.nextPowerOfTwo := by
  unfold nextPow2
  simp only [hn, ↓reduceIte]
  split
  · rename_i h1
    have : n = 1 := by omega
    subst this; exact (Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩).symm
  · rename_i h1
    symm
    apply Nat.nextPowerOfTwo_eq_iff.mpr
    have hpos : n - 1 ≠ 0 := by omega
    refine ⟨?_, ⟨_, rfl⟩, ?_⟩
    · have := Nat.lt_log2_self (n := n - 1)
      rw [Nat.pow_succ]
      omega
    · rintro k hk ⟨j, rfl⟩
      have hle := Nat.log2_self_le hpos
      have hlt : 2 ^ Nat.log2 (n - 1) < 2 ^ j := by omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem nextPow2_ne_zero {n : Nat} (hn : n ≠ 0) : nextPow2 n ≠ 0 := by
  rw [nextPow2_eq_nextPowerOfTwo hn]
  have := Nat.le_nextPowerOfTwo n
  omega

/-- The circuit of a group with rows: its preprocessed shape is the width of the group's columns
by the next power of two of its row count, and the lookup of the `j`-th map `mi` of the group is
`fixedLookup` at the group's columns. -/
theorem lowerGroupCircuit_lookups (b : Aiur.Execution.Bytecode Nat) (logBlowup : Nat)
    {g : Nat × Array Nat} (hg : g ∈ (Source.ofBytecode b).groups)
    (hreal : (Source.ofBytecode b).rowCount g.1 ≠ 0) :
    (lowerGroupCircuit (F := F) logBlowup (groupView b g)).preprocessed =
        ⟨((Source.ofBytecode b).columns g.2).2,
          ((Source.ofBytecode b).rowCount g.1).nextPowerOfTwo⟩ ∧
      (lowerGroupCircuit (F := F) logBlowup (groupView b g)).lookups =
        g.2.toList.zipIdx.map
          (fixedLookup (Source.ofBytecode b) b.functions.length
            ((Source.ofBytecode b).columns g.2).1.toList) := by
  have hh := nextPow2_ne_zero hreal
  have hids : ∀ mi ∈ g.2.toList, mi < b.maps.length := by
    intro mi hmi
    have := ((Source.ofBytecode b).groups_mem hg (Array.mem_toList_iff.mp hmi)).1
    simpa [Source.ofBytecode_maps] using this
  have e := lowerStep_fold (F := F) b hh g.2.toList [] 1 [] [] [] #[] hids rfl rfl (by simp)
  simp only [List.length_nil, List.nil_append] at e
  rw [Source.columns_eq]
  have hh' : (nextPow2 ((Source.ofBytecode b).rowCount g.1) == 0) = false := by simpa using hh
  refine ⟨?_, ?_⟩
  · simp only [lowerGroupCircuit, groupView, hh', Bool.false_eq_true, ↓reduceIte]
    rw [e.1, nextPow2_eq_nextPowerOfTwo hreal]
  · simp only [lowerGroupCircuit, groupView]
    exact e.2

end Lowered

/-! ## The fixed table of a group -/

/-- The fixed table of a group (`Source.fixedTables` at `minHeight = 0`). -/
def Source.groupTable (s : Source) (g : Nat × Array Nat) : Table :=
  let real := s.rowCount g.1
  if real == 0 then { height := 0, width := 0, rows := #[] }
  else
    let height := max real.nextPowerOfTwo 0
    let (cols, width) := s.columns g.2
    let rows := (Array.range height).map fun r =>
      let src := if r < real then r else 0
      cols.foldl (init := #[Goldilocks.ofNat 1]) fun row (t, _) =>
        row ++ (((s.tables.getD t #[]).getD src #[]).map Goldilocks.ofNat)
    { height, width, rows }

theorem Source.fixedTables_eq (s : Source) : s.fixedTables = s.groups.map s.groupTable := rfl

/-- The value of cell `(r, j)` of a fixed table, `0` outside it. -/
def Table.cell (t : Table) (r j : Nat) : Nat :=
  (((t.rows.getD r #[])[j]?).map Goldilocks.toNat).getD 0

theorem Source.groupTable_shape (s : Source) (g : Nat × Array Nat) :
    (s.groupTable g).width = (if s.rowCount g.1 = 0 then 0 else (s.columns g.2).2) ∧
      (s.groupTable g).height =
        (if s.rowCount g.1 = 0 then 0 else (s.rowCount g.1).nextPowerOfTwo) := by
  unfold Source.groupTable
  by_cases h : s.rowCount g.1 = 0
  · simp [h]
  · simp [h]

theorem Source.groupTable_row (s : Source) (g : Nat × Array Nat) (hreal : s.rowCount g.1 ≠ 0)
    {r : Nat} (hr : r < (s.rowCount g.1).nextPowerOfTwo) :
    (s.groupTable g).rows.getD r #[] =
      (s.columns g.2).1.toList.foldl
        (fun row p => row ++ (s.row p.1 (if r < s.rowCount g.1 then r else 0)).map Goldilocks.ofNat)
        #[Goldilocks.ofNat 1] := by
  unfold Source.groupTable
  simp only [beq_iff_eq, hreal, ↓reduceIte, Nat.max_zero]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  simp only [hr, ↓reduceIte]
  simp only [Option.map_some, Option.getD_some]
  rw [← Array.foldl_toList]
  rfl

theorem Goldilocks.toNat_ofNat (n : Nat) :
    (Goldilocks.ofNat n).toNat = n % Goldilocks.order := by
  have hord : Goldilocks.order < 2 ^ 64 := by decide
  have hmod : n % Goldilocks.order < Goldilocks.order := Nat.mod_lt _ (by decide)
  have h1 : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold Goldilocks.ofNat Goldilocks.ofUInt64 Goldilocks.toNat
  split
  · exact h1
  · rename_i h
    exfalso
    apply h
    rw [UInt64.lt_iff_toNat_lt, h1]
    exact hmod

/-- Appending chunks of the right widths: a chunk lands at the first column `Consec` gives it,
and the earlier columns stay. -/
theorem foldl_append_chunks {α : Type} (wd : Nat → Nat) (chunk : Nat → Array α) :
    ∀ (cs : List (Nat × Nat)) (row : Array α) (n m : Nat), Consec wd n cs m → row.size = n →
      (∀ p ∈ cs, (chunk p.1).size = wd p.1) →
      (∀ i < n, (cs.foldl (fun row p => row ++ chunk p.1) row)[i]? = row[i]?) ∧
        ∀ p ∈ cs, ∀ k < wd p.1, (cs.foldl (fun row p => row ++ chunk p.1) row)[p.2 + k]? =
          (chunk p.1)[k]?
  | [], _, _, _, _, _, _ => ⟨fun _ _ => rfl, fun _ hp => nomatch hp⟩
  | p :: rest, row, n, m, hc, hsize, hw => by
    obtain ⟨hp2, hrest⟩ := hc
    have hsize' : (row ++ chunk p.1).size = n + wd p.1 := by
      rw [Array.size_append, hsize, hw p List.mem_cons_self]
    obtain ⟨ihpre, ihmem⟩ := foldl_append_chunks wd chunk rest (row ++ chunk p.1) (n + wd p.1) m
      hrest hsize' (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    simp only [List.foldl_cons]
    refine ⟨fun i hi => ?_, fun q hq k hk => ?_⟩
    · rw [ihpre i (by omega), Array.getElem?_append_left (by omega)]
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [ihpre _ (by omega), Array.getElem?_append_right (by omega), hp2]
        congr 1; omega
      · exact ihmem q hq k hk

theorem range_map_eq {G : Type} (a : Array Nat) (f : Nat → G) (g : Nat → G)
    (h : ∀ k (hk : k < a.size), g k = f a[k]) :
    (List.range a.size).map g = a.toList.map f := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  exact h n (by simpa using h1)

theorem Source.shapeOk_spec {s : Source} (h : s.shapeOk = true) {mi : Nat} (hmi : mi < s.maps.size)
    {r : Nat} (hr : r < s.rowCount (s.maps.getD mi (0, 0)).1) :
    (s.row (s.maps.getD mi (0, 0)).1 r).size = s.tableWidth (s.maps.getD mi (0, 0)).1 ∧
      (s.row (s.maps.getD mi (0, 0)).2 r).size = s.tableWidth (s.maps.getD mi (0, 0)).2 := by
  unfold Source.shapeOk at h
  have := Array.all_eq_true.mp h mi hmi
  have hget : s.maps.getD mi (0, 0) = s.maps[mi] := by
    simp [Array.getD_eq_getD_getElem?, hmi]
  rw [hget] at hr ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq] at this
  exact ⟨this.1 r hr, this.2 r hr⟩

theorem cast_mod_order {G : Type} [Field G] (hord : ((Goldilocks.order : Nat) : G) = 0) (v : Nat) :
    ((v % Goldilocks.order : Nat) : G) = (v : G) := by
  conv_rhs => rw [← Nat.mod_add_div v Goldilocks.order]
  rw [Nat.cast_add, Nat.cast_mul, hord, zero_mul, add_zero]

section Eval

variable {G : Type} [Field G]

/-- **The row semantics of a lowered fixed table.** On row `r` of the fixed table of a group with
rows, the lookup of the `j`-th map `mi` of the group evaluates to the call of callable
`fnCount + mi` on the input row `src` and the output row `src` of the map, where
`src = if r < n then r else 0` and `n` is the row count of the group: the fixed table repeats row
`0` past `n`. The lowered circuit is over a field `G` of characteristic `p`, and the trace's
preprocessed cells are the fixed table's, read as naturals below `p`. -/
theorem fixedLookup_eval (s : Source) (fnCount : Nat) (hshape : s.shapeOk = true)
    (hord : ((Goldilocks.order : Nat) : G) = 0) {g : Nat × Array Nat} (hg : g ∈ s.groups)
    (hreal : s.rowCount g.1 ≠ 0) (tr : CircuitTrace G) {r : Nat}
    (hr : r < (s.rowCount g.1).nextPowerOfTwo)
    (hprep : ∀ j, tr.prepRow r j = ((s.groupTable g).cell r j : G))
    {x : Nat × Nat} (hx : x ∈ g.2.toList.zipIdx) :
    (fixedLookup (F := G) s fnCount (s.columns g.2).1.toList x).args.map (tr.evalExpr r) =
      ((callTag : Nat) : G) :: ((fnCount + x.1 : Nat) : G) ::
        ((s.row (s.maps.getD x.1 (0, 0)).1 (if r < s.rowCount g.1 then r else 0)).toList ++
          (s.row (s.maps.getD x.1 (0, 0)).2 (if r < s.rowCount g.1 then r else 0)).toList).map
            (fun n : Nat => (n : G)) := by
  set src := if r < s.rowCount g.1 then r else 0 with hsrc
  have hsrcLt : src < s.rowCount g.1 := by
    rw [hsrc]; split <;> omega
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hg hmi
  set C := (s.columns g.2).1.toList
  obtain ⟨hconsec, hCtables, hCmaps⟩ := s.columns_spec g.2
  -- every table of the group's columns has rows of its width at `src`
  have hchunk : ∀ p ∈ C, ((s.row p.1 src).map Goldilocks.ofNat).size = s.tableWidth p.1 := by
    intro p hp
    obtain ⟨mi', hmi', hp1⟩ := hCtables p hp
    obtain ⟨hlt', hrows'⟩ := s.groups_mem hg (Array.mem_toList_iff.mp hmi')
    have := s.shapeOk_spec hshape hlt' (r := src) (by rw [hrows']; exact hsrcLt)
    rw [Array.size_map]
    rcases hp1 with hp1 | hp1 <;> rw [hp1]
    · exact this.1
    · exact this.2
  obtain ⟨-, hcells⟩ := foldl_append_chunks s.tableWidth
    (fun t => (s.row t src).map Goldilocks.ofNat) C #[Goldilocks.ofNat 1] 1 _ hconsec rfl hchunk
  have hrow := s.groupTable_row g hreal hr
  -- the cells of a table of the map
  have hcell : ∀ t ∈ C.map Prod.fst, (s.row t src).size = s.tableWidth t →
      ∀ k (hk : k < (s.row t src).size),
        tr.prepRow r (colStart C t + k) = (((s.row t src)[k] : Nat) : G) := by
    intro t ht hsz k hk
    have hmem := colStart_mem ht
    have := hcells _ hmem k (by rw [← hsz]; exact hk)
    rw [hprep, Table.cell, hrow]
    simp only at this
    rw [this, Array.getElem?_map, Array.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some, Goldilocks.toNat_ofNat]
    exact cast_mod_order hord _
  have hsh := s.shapeOk_spec hshape hmiLt (r := src) (by rw [hmiRows]; exact hsrcLt)
  have hin := hCmaps x.1 (Array.mem_toList_iff.mpr hmi)
  have e1 : (List.range (s.tableWidth (s.maps.getD x.1 (0, 0)).1)).map
      (fun k => tr.evalExpr r (AirExpr.preprocessed (colStart C (s.maps.getD x.1 (0, 0)).1 + k))) =
      (s.row (s.maps.getD x.1 (0, 0)).1 src).toList.map (fun n : Nat => (n : G)) := by
    rw [← hsh.1]
    exact range_map_eq _ (fun n : Nat => (n : G)) _ (fun k hk => hcell _ hin.1 hsh.1 k hk)
  have e2 : (List.range (s.tableWidth (s.maps.getD x.1 (0, 0)).2)).map
      (fun k => tr.evalExpr r (AirExpr.preprocessed (colStart C (s.maps.getD x.1 (0, 0)).2 + k))) =
      (s.row (s.maps.getD x.1 (0, 0)).2 src).toList.map (fun n : Nat => (n : G)) := by
    rw [← hsh.2]
    exact range_map_eq _ (fun n : Nat => (n : G)) _ (fun k hk => hcell _ hin.2 hsh.2 k hk)
  simp only [fixedLookup, AirLookup.pull, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def]
  rw [e1, e2]
  simp [CircuitTrace.evalExpr, AirExpr.eval]

/-- A trace of a fixed-table circuit whose preprocessed rows are the rows of the fixed table
`t`, read as naturals below `p`. -/
def PrepRows (t : Table) (tr : CircuitTrace G) : Prop :=
  ∀ r < tr.height, r < t.height ∧ ∀ j, tr.prepRow r j = (t.cell r j : G)


/-- The call tuples the fixed tables hold are encoded map claims of `source`: for every map `mi`
and every row `src` of its input table, the call of callable `fnCount + mi` on input row `src`
and output row `src` is `encode callableId` of a map claim of `source`. -/
def Source.ClaimsCovered (s : Source) (fnCount : Nat) (source : Aiur.Circuit.System G)
    (callableId : String → Nat) : Prop :=
  ∀ mi < s.maps.size, ∀ src < s.rowCount (s.maps.getD mi (0, 0)).1,
    ((callTag : Nat) : G) :: ((fnCount + mi : Nat) : G) ::
      ((s.row (s.maps.getD mi (0, 0)).1 src).toList ++
        (s.row (s.maps.getD mi (0, 0)).2 src).toList).map (fun n : Nat => (n : G)) ∈
      source.mapClaims.map (Aiur.Tiling.Bridge.encode callableId)

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      (∀ a ∈ l1, ∀ b, R a b → S a b) → List.Forall₂ S l1 l2
  | [], [], .nil, _ => .nil
  | a :: _, b :: _, .cons h t, H =>
    .cons (H a List.mem_cons_self b h) (forall₂_imp_mem t fun a' ha' => H a' (List.mem_cons_of_mem _ ha'))

/-- **`FixedTablesValid` for the fixed tables of a bytecode program.** If the preprocessed rows
of the traces of the fixed-table circuits are the rows of `Source.fixedTables`, the tables have
the shape `Source.shapeOk` checks, and the call tuples of the maps are encoded map claims of
`source` (`Source.ClaimsCovered`), then every lookup of every lowered fixed-table circuit with
rows evaluates, on every row, to an encoded map claim of `source`. -/
theorem fixedTablesValid_ofBytecode (b : Aiur.Execution.Bytecode Nat) (logBlowup : Nat)
    (source : Aiur.Circuit.System G) (callableId : String → Nat)
    (hord : ((Goldilocks.order : Nat) : G) = 0)
    (hshape : (Source.ofBytecode b).shapeOk = true)
    (hclaims : (Source.ofBytecode b).ClaimsCovered b.functions.length source callableId)
    (trs : List (CircuitTrace G))
    (htr : List.Forall₂ PrepRows (Source.ofBytecode b).fixedTables.toList trs) :
    FixedTablesValid source callableId
      (lowerFixedTables (F := G) (fixedMapsOfBytecode b) logBlowup) trs := by
  set s := Source.ofBytecode b with hs
  unfold FixedTablesValid
  rw [lowerFixedTables_eq, groupFixedMaps_fixedMapsOfBytecode, List.map_map]
  rw [Source.fixedTables_eq, Array.toList_map] at htr
  rw [List.forall₂_map_left_iff] at htr ⊢
  refine forall₂_imp_mem htr ?_
  intro g hg tr hprep hpos r hr l hl
  have hg' : g ∈ s.groups := Array.mem_toList_iff.mp hg
  by_cases hreal : s.rowCount g.1 = 0
  · exfalso
    simp [lowerGroupCircuit, groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨-, hlk⟩ := lowerGroupCircuit_lookups (F := G) b logBlowup hg' hreal
  simp only [Function.comp_apply] at hl
  rw [hlk] at hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hrH, hcells⟩ := hprep r hr
  have hrH' : r < (s.rowCount g.1).nextPowerOfTwo := by
    have := (s.groupTable_shape g).2
    simp only [hreal, ↓reduceIte] at this
    omega
  rw [fixedLookup_eval s _ hshape hord hg' hreal tr hrH' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hg' hmi
  exact hclaims x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

end Eval

section Shape

variable {F : Type} [Field F]

/-- **The shapes of the lowered fixed tables are the shapes of the fixed tables**: circuit by
circuit, the preprocessed width and height of `lowerFixedTables` are the width and height of
`Source.fixedTables`. -/
theorem lowerFixedTables_shape (b : Aiur.Execution.Bytecode Nat) (logBlowup : Nat) :
    (lowerFixedTables (F := F) (fixedMapsOfBytecode b) logBlowup).map
        (fun c => (c.preprocessed.width, c.preprocessed.height)) =
      (Source.ofBytecode b).fixedTables.toList.map (fun t => (t.width, t.height)) := by
  rw [lowerFixedTables_eq, groupFixedMaps_fixedMapsOfBytecode, Source.fixedTables_eq,
    Array.toList_map, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro g hg
  have hg' := Array.mem_toList_iff.mp hg
  obtain ⟨hw, hh⟩ := (Source.ofBytecode b).groupTable_shape g
  simp only [Function.comp_apply, hw, hh]
  by_cases hreal : (Source.ofBytecode b).rowCount g.1 = 0
  · simp [lowerGroupCircuit, groupView, hreal, nextPow2]
  · rw [(lowerGroupCircuit_lookups (F := F) b logBlowup hg' hreal).1]
    simp [hreal]

end Shape

end Ix.Cert.MultiStark.FixedTables

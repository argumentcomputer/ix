import Aiur.Tiling.Grouped
import Aiur.Tiling.WideIxa
import Aiur.Tiling.IxaTrace
import Aiur.MultiStarkSpec

/-!
# Grouped circuits and fail-closed shared map tables from a compiled artifact

`Ixa.IGroup.lower` (used by `WideIxa.stageOf` for its group tables) lowers the
group record of the trace section. For the record `Trace.putGroup` writes
(`IGroup.ofLayout`, `putGroup_eq`) it is `Grouped.lowerGroup` of the layout.

`sharedTablesOfChecked` builds the compiler's shared fixed-map tables from
`pkg.program.bytecode` using declared layout widths from `Execution.Bytecode`
(preventing empty tables from collapsing their column widths to `0`) and failing
closed on any out-of-bounds table index, row-count mismatch, or row-width
mismatch. `sharedTablesOfChecked_agrees_lowerFixedTables` proves exact table-,
width-, height-, and lookup-level agreement with `MultiStarkSpec.lowerFixedTables`.
-/

namespace Aiur.Tiling.Grouped

open Aiur.Tiling.Ixa

variable {F : Type} [Field F] [DecidableEq F]

theorem IGroup.lower_ofLayout (g : Optimized.Grouping.Layout F) :
    (IGroup.ofLayout g).lower = lowerGroup g := by
  simp [IGroup.lower, IGroup.ofLayout, lowerGroup, List.map_map, Function.comp_def]

theorem groupAirI_ofLayout {id : String → Except String Nat} (x : Optimized.Grouping.Packed F id × Nat) :
    WideIxa.groupAirI (IGroup.ofLayout x.1.checked.layout, x.2) = groupAir x := by
  simp [WideIxa.groupAirI, groupAir, IGroup.lower_ofLayout]

/-- Declared word width of an execution table under `bc.enums`, verified against every
stored row so empty tables retain their declared type width instead of collapsing to `0`
and malformed row widths fail closed. -/
def declaredTableWidth (bc : Execution.Bytecode F) (table : Execution.Table F) :
    Except String Nat := do
  let layout ← (bc.enums.layout table.type).mapError reprStr
  unless table.rows.all fun r => r.length == layout.width do
    throw s!"table {table.name}: row width does not match declared layout width {layout.width}"
  return layout.width

/-- Fail-closed extraction of `MultiStarkSpec.FixedMapMeta` from `Execution.Bytecode F`:
rejects any out-of-bounds input/output table index, row-count mismatch between input and
output tables, or invalid table layout/row widths. Uses declared layout widths rather than
inspecting `rows.headD []` so empty tables (`rowCount = 0`) never collapse to width `0`. -/
def fixedMapsOfBytecodeChecked (bc : Execution.Bytecode F) :
    Except String (List MultiStarkSpec.FixedMapMeta) := do
  let tables := bc.tables.toArray
  bc.maps.zipIdx.mapM fun (m, k) => do
    let some inTbl := tables[m.input]?
      | throw s!"map {m.name}: input table index {m.input} out of bounds (tables = {tables.size})"
    let some outTbl := tables[m.output]?
      | throw s!"map {m.name}: output table index {m.output} out of bounds (tables = {tables.size})"
    unless inTbl.rows.length == outTbl.rows.length do
      throw s!"map {m.name}: input table {inTbl.name} ({inTbl.rows.length} rows) and output table {outTbl.name} ({outTbl.rows.length} rows) differ in length"
    let inW ← declaredTableWidth bc inTbl
    let outW ← declaredTableWidth bc outTbl
    return {
      name := m.name
      callableId := bc.functions.length + k
      inputTableName := inTbl.name
      inputTableId := m.input
      outputTableId := m.output
      inputWidth := inW
      outputWidth := outW
      rowCount := inTbl.rows.length
    }

/-- Single map column-placement step inside a shared fixed-map table group, using declared
`m.inputWidth` and `m.outputWidth` (matching `MultiStarkSpec.lowerFixedTables`). -/
def sharedTableFoldStep
    (acc : Nat × List (Nat × Nat × Nat) × List (Nat × List Nat))
    (m : MultiStarkSpec.FixedMapMeta) :
    Nat × List (Nat × Nat × Nat) × List (Nat × List Nat) :=
  let (width, cols, specs) := acc
  let (width1, cols1, inOff) :=
    match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
    | some (_, start, _) => (width, cols, start)
    | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
  let (width2, cols2, outOff) :=
    match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
    | some (_, start, _) => (width1, cols1, start)
    | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)], width1)
  let colIdxs :=
    (List.range m.inputWidth).map (inOff + ·) ++
    (List.range m.outputWidth).map (outOff + ·)
  (width2, cols2, specs ++ [(m.callableId, colIdxs)])

/-- Build the compiler's shared map tables from validated `FixedMapMeta` and `bc.tables`,
failing closed if any referenced table index is out of bounds. -/
def sharedTablesOfFixedMaps (bc : Execution.Bytecode F)
    (fixedMaps : List MultiStarkSpec.FixedMapMeta) :
    Except String (List (SharedTable F × Nat)) := do
  let tables := bc.tables.toArray
  for m in fixedMaps do
    if m.inputTableId ≥ tables.size then
      throw s!"map {m.name}: input table index {m.inputTableId} out of bounds (tables = {tables.size})"
    if m.outputTableId ≥ tables.size then
      throw s!"map {m.name}: output table index {m.outputTableId} out of bounds (tables = {tables.size})"
  return (MultiStarkSpec.groupFixedMaps fixedMaps).map fun (_, real, groupMaps) =>
    let height := MultiStarkSpec.nextPow2 real
    let (width, cols, specs) := groupMaps.foldl sharedTableFoldStep (1, [], [])
    let rowsOf := fun t => match tables[t]? with | some tbl => tbl.rows | none => []
    let matrix : Array (Array F) := (Array.range real).map fun r =>
      #[(1 : F)] ++ (cols.foldl (fun acc (t, _, _) => acc ++ ((rowsOf t)[r]?.getD []).toArray) #[])
    ({ fixedWidth := width, maps := specs, rows := height,
       fixed := fun i c => (matrix.getD (if i < real then i else 0) #[]).getD c 0 }, real)

/-- Fail-closed compiler map tables (`circuits.rs` `fixed_tables`) of a decoded
package: maps grouped by input-table height (first-occurrence order), height
the next power of two (`0` stays `0`), fixed column `0` the constant `1`, then
one block of columns per distinct input or output table in first-use order using
declared layout widths (so empty tables never collapse to width `0`); padding
rows repeat row `0`. Fails closed on any out-of-bounds table index, row-count
mismatch, or layout mismatch. -/
def sharedTablesOfChecked (pkg : Package F) : Except String (List (SharedTable F × Nat)) := do
  let fixedMaps ← fixedMapsOfBytecodeChecked pkg.program.bytecode
  sharedTablesOfFixedMaps pkg.program.bytecode fixedMaps

/-- Compatibility projection of `sharedTablesOfChecked` for callers expecting a plain
list: preserves declared empty-table widths and yields `[]` if `sharedTablesOfChecked`
rejects a malformed package. New callers should use `sharedTablesOfChecked`. -/
def sharedTablesOf (pkg : Package F) : List (SharedTable F × Nat) :=
  (sharedTablesOfChecked pkg).toOption.getD []

omit [DecidableEq F] in
theorem sharedTablesOf_eq_of_checked {pkg : Package F} {ts : List (SharedTable F × Nat)}
    (h : sharedTablesOfChecked pkg = .ok ts) : sharedTablesOf pkg = ts := by
  simp [sharedTablesOf, h, Except.toOption]

/-! ## Fail-Closed Negative Control & Agreement with `MultiStarkSpec.lowerFixedTables` -/

private theorem except_bind_ok_gixa {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem mapM_forall₂_gixa {ε α β : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact .nil
  | cons x rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨y, hy, hrest⟩ := except_bind_ok_gixa h
      obtain ⟨ys', hys', hret⟩ := except_bind_ok_gixa hrest
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      exact .cons hy (ih hys')

private theorem forall₂_exists_gixa {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | @cons x y _ _ hxy _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨y, List.mem_cons_self, hxy⟩
      · obtain ⟨b, hb, hrb⟩ := ih ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

omit [Field F] [DecidableEq F] in
/-- Negative control: `fixedMapsOfBytecodeChecked` (and hence `sharedTablesOfChecked`) fails
closed whenever any map references an out-of-bounds input or output table index. -/
theorem fixedMapsOfBytecodeChecked_oob_error {bc : Execution.Bytecode F}
    {m : Execution.Map} (hm : m ∈ bc.maps)
    (hoob : bc.tables.length ≤ m.input ∨ bc.tables.length ≤ m.output) :
    (fixedMapsOfBytecodeChecked bc).isOk = false := by
  cases h : fixedMapsOfBytecodeChecked bc with
  | error _ => rfl
  | ok fms =>
      exfalso
      unfold fixedMapsOfBytecodeChecked at h
      have hfor := mapM_forall₂_gixa h
      obtain ⟨i, hi, hmEq⟩ := List.mem_iff_getElem.mp hm
      have hmemZip : (m, i) ∈ bc.maps.zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hi], ?_⟩
        simp [hmEq]
      obtain ⟨fm, _, hstep⟩ := forall₂_exists_gixa hfor hmemZip
      dsimp only at hstep
      cases hin : bc.tables.toArray[m.input]? with
      | none => simp [hin] at hstep
      | some inTbl =>
          cases hout : bc.tables.toArray[m.output]? with
          | none => simp [hin, hout] at hstep
          | some outTbl =>
              have hinLt : m.input < bc.tables.length := by
                have := Array.getElem?_eq_some_iff.mp hin
                simpa using this.1
              have houtLt : m.output < bc.tables.length := by
                have := Array.getElem?_eq_some_iff.mp hout
                simpa using this.1
              omega

omit [DecidableEq F] in
theorem sharedTablesOfChecked_oob_error {pkg : Package F}
    {m : Execution.Map} (hm : m ∈ pkg.program.bytecode.maps)
    (hoob : pkg.program.bytecode.tables.length ≤ m.input ∨
            pkg.program.bytecode.tables.length ≤ m.output) :
    (sharedTablesOfChecked pkg).isOk = false := by
  unfold sharedTablesOfChecked
  cases hf : fixedMapsOfBytecodeChecked pkg.program.bytecode with
  | error _ => rfl
  | ok fms =>
      have hbad := fixedMapsOfBytecodeChecked_oob_error hm hoob
      rw [hf] at hbad
      cases hbad

private def lowerFixedFoldStep (height : Nat)
    (acc : Nat × List (Nat × Nat × Nat) × List (MultiStarkSpec.AirLookup F) × List (MultiStarkSpec.AirExpr F))
    (entry : MultiStarkSpec.FixedMapMeta × Nat) :
    Nat × List (Nat × Nat × Nat) × List (MultiStarkSpec.AirLookup F) × List (MultiStarkSpec.AirExpr F) :=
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
  let prefixArgs : List (MultiStarkSpec.AirExpr F) :=
    [.const (MultiStarkSpec.callTag : F), .const (m.callableId : F)]
  let (args, constraints') :=
    if height == 0 then
      (prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
        constraints ++ [.main colIdx])
    else
      let inArgs := (List.range m.inputWidth).map fun k => MultiStarkSpec.AirExpr.preprocessed (inOff + k)
      let outArgs := (List.range m.outputWidth).map fun k => MultiStarkSpec.AirExpr.preprocessed (outOff + k)
      (prefixArgs ++ inArgs ++ outArgs, constraints)
  (width2, cols2, lookups ++ [MultiStarkSpec.AirLookup.pull (.main colIdx) args], constraints')

private theorem forall₂_append_gixa {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

omit [DecidableEq F] in
private theorem sharedTableFold_agrees_lowerFixedFold (height : Nat) :
    ∀ (groupMaps : List MultiStarkSpec.FixedMapMeta)
      (width : Nat) (cols : List (Nat × Nat × Nat))
      (specs : List (Nat × List Nat))
      (lookups : List (MultiStarkSpec.AirLookup F))
      (constraints : List (MultiStarkSpec.AirExpr F)),
      lookups.length = specs.length →
      (height = 0 → List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length) specs lookups) →
      (0 < height → lookups = specs.zipIdx.map fun ((cid, colIdxs), colIdx) =>
        MultiStarkSpec.AirLookup.pull (.main colIdx)
          ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
            colIdxs.map MultiStarkSpec.AirExpr.preprocessed)) →
      let sh := groupMaps.foldl sharedTableFoldStep (width, cols, specs)
      let lo := (groupMaps.zipIdx specs.length).foldl (lowerFixedFoldStep (F := F) height)
        (width, cols, lookups, constraints)
      sh.1 = lo.1 ∧
      sh.2.1 = lo.2.1 ∧
      sh.2.2.length = specs.length + groupMaps.length ∧
      lo.2.2.1.length = sh.2.2.length ∧
      (height = 0 →
        List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length) sh.2.2 lo.2.2.1) ∧
      (0 < height →
        lo.2.2.1 = sh.2.2.zipIdx.map fun ((cid, colIdxs), colIdx) =>
          MultiStarkSpec.AirLookup.pull (.main colIdx)
            ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
              colIdxs.map MultiStarkSpec.AirExpr.preprocessed))
  | [], width, cols, specs, lookups, constraints, hlen, hz, hpos =>
      ⟨rfl, rfl, by simp, hlen, hz, hpos⟩
  | m :: rest, width, cols, specs, lookups, constraints, hlen, hz, hpos => by
      simp only [List.zipIdx_cons, List.foldl_cons]
      set p1 :=
        match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
        | some (_, start, _) => (width, cols, start)
        | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
      set p2 :=
        match p1.2.1.find? (fun (tid, _, _) => tid == m.outputTableId) with
        | some (_, start, _) => (p1.1, p1.2.1, start)
        | none => (p1.1 + m.outputWidth, p1.2.1 ++ [(m.outputTableId, p1.1, m.outputWidth)], p1.1)
      set colIdxs :=
        (List.range m.inputWidth).map (p1.2.2 + ·) ++
        (List.range m.outputWidth).map (p2.2.2 + ·)
      set prefixArgs : List (MultiStarkSpec.AirExpr F) :=
        [.const (MultiStarkSpec.callTag : F), .const (m.callableId : F)]
      set newArgs : List (MultiStarkSpec.AirExpr F) :=
        if height == 0 then
          prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F))
        else
          prefixArgs ++
            (List.range m.inputWidth).map (fun k => MultiStarkSpec.AirExpr.preprocessed (p1.2.2 + k)) ++
            (List.range m.outputWidth).map (fun k => MultiStarkSpec.AirExpr.preprocessed (p2.2.2 + k))
      set newLk : MultiStarkSpec.AirLookup F := MultiStarkSpec.AirLookup.pull (.main specs.length) newArgs
      set newCons : List (MultiStarkSpec.AirExpr F) :=
        if height == 0 then constraints ++ [.main specs.length] else constraints
      have hshStep : sharedTableFoldStep (width, cols, specs) m =
          (p2.1, p2.2.1, specs ++ [(m.callableId, colIdxs)]) := rfl
      have hloStep :
          lowerFixedFoldStep (F := F) height (width, cols, lookups, constraints) (m, specs.length) =
            (p2.1, p2.2.1, lookups ++ [newLk], newCons) := by
        unfold lowerFixedFoldStep
        dsimp only [newLk, newArgs, newCons, prefixArgs]
        split_ifs <;> rfl
      rw [hshStep, hloStep]
      have hlen' : (lookups ++ [newLk]).length = (specs ++ [(m.callableId, colIdxs)]).length := by
        simp [hlen]
      have hz' : height = 0 →
          List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length)
            (specs ++ [(m.callableId, colIdxs)]) (lookups ++ [newLk]) := by
        intro h0
        refine forall₂_append_gixa (hz h0) (List.Forall₂.cons ?_ List.Forall₂.nil)
        simp [h0, newLk, newArgs, prefixArgs, MultiStarkSpec.AirLookup.pull, colIdxs]; omega
      have hpos' : 0 < height →
          lookups ++ [newLk] =
          (specs ++ [(m.callableId, colIdxs)]).zipIdx.map fun ((cid, cIdxs), colIdx) =>
            MultiStarkSpec.AirLookup.pull (.main colIdx)
              ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
                cIdxs.map MultiStarkSpec.AirExpr.preprocessed) := by
        intro hp
        have hne : (height == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
        simp only [hpos hp, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
          List.map_append, List.map_cons, List.map_nil]
        congr 2
        simp only [newLk, newArgs, prefixArgs, hne, Bool.false_eq_true, ↓reduceIte,
          MultiStarkSpec.AirLookup.pull, colIdxs, List.map_append, List.map_map,
          List.append_assoc]
        rfl
      have hspecsLen : (specs ++ [(m.callableId, colIdxs)]).length = specs.length + 1 := by simp
      have ih := sharedTableFold_agrees_lowerFixedFold height rest p2.1 p2.2.1
        (specs ++ [(m.callableId, colIdxs)]) (lookups ++ [newLk]) newCons hlen' hz' hpos'
      rw [hspecsLen] at ih
      refine ⟨ih.1, ih.2.1, ?_, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2⟩
      rw [ih.2.2.1]
      simp [Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem nextPow2_pos_of_pos {n : Nat} (hn : 0 < n) : 0 < MultiStarkSpec.nextPow2 n := by
  unfold MultiStarkSpec.nextPow2
  split_ifs
  · omega
  · omega
  · exact Nat.two_pow_pos _

omit [DecidableEq F] in
/-- **Agreement between `sharedTablesOfFixedMaps` and `MultiStarkSpec.lowerFixedTables`:**
Every shared table `(T, real)` produced by `sharedTablesOfFixedMaps` matches the corresponding
circuit `c` of `MultiStarkSpec.lowerFixedTables` in:
- padded height `T.rows = nextPow2 real`;
- map/main-column count `T.maps.length = c.mainWidth = c.lookups.length`;
- for empty tables (`real = 0`): `T.rows = 0`, `c.preprocessed = {}`, and every map spec retains
  its exact declared column width (`lk.args.length = 2 + sp.2.length`, never collapsing to `0`);
- for non-empty tables (`0 < real`): `T.rows = c.preprocessed.height`,
  `T.fixedWidth = c.preprocessed.width`, and `c.lookups` agrees term-for-term with `T.maps`! -/
theorem sharedTablesOfFixedMaps_agrees_lowerFixedTables
    {bc : Execution.Bytecode F} {fixedMaps : List MultiStarkSpec.FixedMapMeta}
    {ts : List (SharedTable F × Nat)} (logBlowup : Nat)
    (h : sharedTablesOfFixedMaps bc fixedMaps = .ok ts) :
    List.Forall₂ (fun (tr : SharedTable F × Nat) (c : MultiStarkSpec.CircuitInput F) =>
      let T := tr.1
      let real := tr.2
      T.rows = MultiStarkSpec.nextPow2 real ∧
      T.maps.length = c.mainWidth ∧
      c.lookups.length = T.maps.length ∧
      (real = 0 →
        T.rows = 0 ∧ c.preprocessed = {} ∧
        List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length) T.maps c.lookups) ∧
      (0 < real →
        T.rows = c.preprocessed.height ∧
        T.fixedWidth = c.preprocessed.width ∧
        c.lookups = T.maps.zipIdx.map fun ((cid, colIdxs), colIdx) =>
          MultiStarkSpec.AirLookup.pull (.main colIdx)
            ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
              colIdxs.map MultiStarkSpec.AirExpr.preprocessed)))
      ts (MultiStarkSpec.lowerFixedTables (F := F) fixedMaps logBlowup) := by
  unfold sharedTablesOfFixedMaps at h
  obtain ⟨_, _, hret⟩ := except_bind_ok_gixa h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  unfold MultiStarkSpec.lowerFixedTables
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun g _ => ?_
  rcases g with ⟨inputName, real, groupMaps⟩
  dsimp only
  have hfold := sharedTableFold_agrees_lowerFixedFold (F := F) (MultiStarkSpec.nextPow2 real)
    groupMaps 1 [] [] [] [] rfl (fun _ => .nil) (fun _ => rfl)
  simp only [List.length_nil, Nat.zero_add] at hfold
  change
    MultiStarkSpec.nextPow2 real = MultiStarkSpec.nextPow2 real ∧
    (groupMaps.foldl sharedTableFoldStep (1, [], [])).2.2.length = groupMaps.length ∧
    ((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
      (1, [], [], [])).2.2.1.length =
      (groupMaps.foldl sharedTableFoldStep (1, [], [])).2.2.length ∧
    (real = 0 →
      MultiStarkSpec.nextPow2 real = 0 ∧
      (if (MultiStarkSpec.nextPow2 real == 0) = true then ({} : MultiStarkSpec.PreprocessedShape)
       else ⟨((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
         (1, [], [], [])).1, MultiStarkSpec.nextPow2 real⟩) = {} ∧
      List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length)
        (groupMaps.foldl sharedTableFoldStep (1, [], [])).2.2
        ((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
          (1, [], [], [])).2.2.1) ∧
    (0 < real →
      MultiStarkSpec.nextPow2 real =
        (if (MultiStarkSpec.nextPow2 real == 0) = true then ({} : MultiStarkSpec.PreprocessedShape)
         else ⟨((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
           (1, [], [], [])).1, MultiStarkSpec.nextPow2 real⟩).height ∧
      (groupMaps.foldl sharedTableFoldStep (1, [], [])).1 =
        (if (MultiStarkSpec.nextPow2 real == 0) = true then ({} : MultiStarkSpec.PreprocessedShape)
         else ⟨((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
           (1, [], [], [])).1, MultiStarkSpec.nextPow2 real⟩).width ∧
      ((groupMaps.zipIdx 0).foldl (lowerFixedFoldStep (F := F) (MultiStarkSpec.nextPow2 real))
        (1, [], [], [])).2.2.1 =
        (groupMaps.foldl sharedTableFoldStep (1, [], [])).2.2.zipIdx.map fun ((cid, colIdxs), colIdx) =>
          MultiStarkSpec.AirLookup.pull (.main colIdx)
            ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
              colIdxs.map MultiStarkSpec.AirExpr.preprocessed))
  refine ⟨rfl, hfold.2.2.1, hfold.2.2.2.1, ?_, ?_⟩
  · intro h0
    have hnp0 : MultiStarkSpec.nextPow2 real = 0 := by simp [h0, MultiStarkSpec.nextPow2]
    refine ⟨hnp0, by simp [hnp0], hfold.2.2.2.2.1 hnp0⟩
  · intro hpos
    have hnpPos : 0 < MultiStarkSpec.nextPow2 real := nextPow2_pos_of_pos hpos
    have hne : (MultiStarkSpec.nextPow2 real == 0) = false := beq_false_of_ne (Nat.ne_of_gt hnpPos)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, true_and]
    exact ⟨hfold.1, hfold.2.2.2.2.2 hnpPos⟩

omit [DecidableEq F] in
/-- **Package-Level Agreement between `sharedTablesOfChecked` / `sharedTablesOf` and
`MultiStarkSpec.lowerFixedTables`:**
Whenever `fixedMapsOfBytecodeChecked pkg.program.bytecode = .ok fixedMaps` and
`sharedTablesOfChecked pkg = .ok ts`, `sharedTablesOf pkg = ts` and `ts` agrees identically
with `MultiStarkSpec.lowerFixedTables fixedMaps logBlowup` (including non-collapsing declared
widths on empty tables). -/
theorem sharedTablesOfChecked_agrees_lowerFixedTables
    {pkg : Package F} {fixedMaps : List MultiStarkSpec.FixedMapMeta}
    {ts : List (SharedTable F × Nat)} (logBlowup : Nat)
    (hfm : fixedMapsOfBytecodeChecked pkg.program.bytecode = .ok fixedMaps)
    (h : sharedTablesOfChecked pkg = .ok ts) :
    sharedTablesOf pkg = ts ∧
    List.Forall₂ (fun (tr : SharedTable F × Nat) (c : MultiStarkSpec.CircuitInput F) =>
      let T := tr.1
      let real := tr.2
      T.rows = MultiStarkSpec.nextPow2 real ∧
      T.maps.length = c.mainWidth ∧
      c.lookups.length = T.maps.length ∧
      (real = 0 →
        T.rows = 0 ∧ c.preprocessed = {} ∧
        List.Forall₂ (fun sp lk => lk.args.length = 2 + sp.2.length) T.maps c.lookups) ∧
      (0 < real →
        T.rows = c.preprocessed.height ∧
        T.fixedWidth = c.preprocessed.width ∧
        c.lookups = T.maps.zipIdx.map fun ((cid, colIdxs), colIdx) =>
          MultiStarkSpec.AirLookup.pull (.main colIdx)
            ([.const (MultiStarkSpec.callTag : F), .const (cid : F)] ++
              colIdxs.map MultiStarkSpec.AirExpr.preprocessed)))
      ts (MultiStarkSpec.lowerFixedTables (F := F) fixedMaps logBlowup) := by
  have hsh : sharedTablesOfFixedMaps pkg.program.bytecode fixedMaps = .ok ts := by
    unfold sharedTablesOfChecked at h
    rw [hfm] at h
    exact h
  exact ⟨sharedTablesOf_eq_of_checked h,
    sharedTablesOfFixedMaps_agrees_lowerFixedTables logBlowup hsh⟩

/-- info: 'Aiur.Tiling.Grouped.sharedTablesOfChecked_oob_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharedTablesOfChecked_oob_error

/-- info: 'Aiur.Tiling.Grouped.sharedTablesOfFixedMaps_agrees_lowerFixedTables' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharedTablesOfFixedMaps_agrees_lowerFixedTables

/-- info: 'Aiur.Tiling.Grouped.sharedTablesOfChecked_agrees_lowerFixedTables' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharedTablesOfChecked_agrees_lowerFixedTables

end Aiur.Tiling.Grouped

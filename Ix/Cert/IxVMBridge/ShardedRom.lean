import Ix.Cert.IxVMBridge.Sharded

set_option autoImplicit false

/-! # ROM validity of a sharded lowered system

The sharded form of `Aiur.MultiStarkBridge.extractWidthROM_valid_segmented_zmod`: a lowered
system satisfied over several shards (`LoweredSystemSatisfiedSharded`) with the segmented
`MEMSEG` preamble `memsegPreambleLedger romWidths ivlsOf` reads off a valid `WidthROM`.

The proof is per trace. At a `MEMSEG` key `trimZeros [memsegTag, w, x]` every function trace
and every fixed-table trace contributes nothing, the root claim contributes nothing, a ROM
trace of a width other than `w` contributes nothing, and a ROM trace of width `w` contributes
`count x - count (x - 1)` over its entries. Summing over the traces of width `w` gives the same
identity for the concatenation of their entries (`romEntriesAt`), and the counting argument
`memseg_balance_implies_unique_zmod` applies to that list unchanged.

## Main statements

* `LoweredSystemSatisfiedSharded.split`: the function, fixed-table and ROM slices of a sharded
  system, and the ledger split into the three slices.
* `Aiur.MultiStarkBridge.LoweredSystemSatisfied.sharded`: one trace per circuit is the
  sharded form with one shard.
* `romSlice_memseg_trim_apply`: the trimmed ROM ledger at a `MEMSEG` key, as a count over
  `romEntriesAt`.
* `extractWidthROMSharded_valid_segmented_zmod`: the extracted ROM is `Valid`.
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (checkChipEnables encode)
open Aiur.Tiling.Grouped (allChips circuitNames)

section Split

variable {F : Type} [Field F] [DecidableEq F]

/-- Split a sharded system into its function, fixed-table and ROM slices: the AIR holds on
every trace of every slice, the ledger of the whole system is the sum of the ledgers of the
three slices, and the lookup budget of the function slice is at most that of the system. -/
theorem LoweredSystemSatisfiedSharded.split {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (List (CircuitTrace F))}
    (hsat : LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger traces) :
    let fnCs := (lowerPlanFunctionsOrdered callableId plan).map (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map
      (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := fnShardsOf callableId plan traces
    let tblTrs := tblShardsOf callableId plan fixedMaps logBlowup traces
    let romTrs := romShardsOf callableId plan fixedMaps logBlowup traces
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) fnCs fnTrs ∧
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) tblCs tblTrs ∧
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) romCs romTrs ∧
    (List.zipWith shardedLedger
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
          romLayout)
        traces).sum =
      (List.zipWith shardedLedger fnCs fnTrs).sum +
      (List.zipWith shardedLedger tblCs tblTrs).sum +
      (List.zipWith shardedLedger romCs romTrs).sum ∧
    shardedBudget fnCs fnTrs ≤
      shardedBudget
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
          romLayout)
        traces := by
  dsimp only
  set fnIn := lowerPlanFunctionsOrdered callableId plan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set romIn := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  set cr := compileRetune (F := F) logBlowup extDegree
  have hfull :
      lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
          romLayout =
        (fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr := by
    rw [lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree
      romLayout, List.map_append, List.map_append]
  have hair := hsat.airOk
  rw [hfull] at hair
  obtain ⟨hFT, hRom⟩ := forall₂_append_left_split hair
  obtain ⟨hFn, hTbl⟩ := forall₂_append_left_split hFT
  have hlenFn : (fnIn.map cr).length = fnIn.length := List.length_map _
  have hlenTbl : (tblIn.map cr).length = tblIn.length := List.length_map _
  have hlenFT : (fnIn.map cr ++ tblIn.map cr).length = fnIn.length + tblIn.length := by
    simp [hlenFn, hlenTbl]
  have hfnEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).take (fnIn.map cr).length =
      fnShardsOf callableId plan traces := by
    unfold fnShardsOf
    rw [List.take_take, hlenFT, hlenFn, Nat.min_eq_left (Nat.le_add_right _ _)]
  have htblEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).drop (fnIn.map cr).length =
      tblShardsOf callableId plan fixedMaps logBlowup traces := by
    unfold tblShardsOf
    rw [List.drop_take, hlenFT, hlenFn, Nat.add_sub_cancel_left]
  have hromEq : traces.drop (fnIn.map cr ++ tblIn.map cr).length =
      romShardsOf callableId plan fixedMaps logBlowup traces := by
    unfold romShardsOf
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
  · rw [hfull, zipWith_append_left_split shardedLedger hlenAll,
      zipWith_append_left_split shardedLedger hlenFT', hfnEq, htblEq, hromEq,
      List.sum_append, List.sum_append]
  · unfold shardedBudget
    rw [hfull, zipWith_append_left_split _ hlenAll, zipWith_append_left_split _ hlenFT',
      hfnEq, htblEq, hromEq, List.sum_append, List.sum_append]
    omega

/-- A system satisfied with one trace per circuit is satisfied over one shard. -/
theorem _root_.Aiur.MultiStarkBridge.LoweredSystemSatisfied.sharded {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (CircuitTrace F)}
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger traces) :
    LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger (traces.map ([·])) where
  airOk := by
    rw [List.forall₂_map_right_iff]
    refine hsat.airOk.imp fun c tr h tr' htr' => ?_
    rw [List.mem_singleton] at htr'
    exact htr' ▸ h
  fixedValid := by
    have hv := hsat.fixedValid
    unfold FixedTablesValid tblTracesOf at hv
    unfold FixedTablesValidSharded tblShardsOf
    rw [← List.map_drop, ← List.map_take, List.forall₂_map_right_iff]
    refine hv.imp fun inp tr h tr' htr' => ?_
    rw [List.mem_singleton] at htr'
    exact htr' ▸ h
  enablesOk := hsat.enablesOk
  boundaryOk := hsat.boundaryOk
  logupBalanced := by
    have heq : ∀ (cs : List (CompiledCircuit F)),
        List.zipWith shardedLedger cs (traces.map ([·])) = List.zipWith circuitLedger cs traces := by
      intro cs
      rw [List.zipWith_map_right]
      simp [shardedLedger]
    rw [heq]
    exact hsat.logupBalanced

end Split

section Ledger

variable {F : Type} [Field F] [DecidableEq F]

/-- The trimmed ledger of a sum, read at `k`, is the sum of the trimmed ledgers read at `k`. -/
theorem mapDomain_trim_list_sum_apply (ls : List (Ledger F)) (k : List F) :
    Finsupp.mapDomain trimZeros ls.sum k =
      (ls.map fun L => Finsupp.mapDomain trimZeros L k).sum := by
  induction ls with
  | nil => simp
  | cons a as ih => simp [Finsupp.mapDomain_add, ih]

/-- The trimmed ledger of a circuit over several traces, read at `k`, is the sum over the
traces. -/
theorem shardedLedger_trim_apply (c : CompiledCircuit F) (trs : List (CircuitTrace F))
    (k : List F) :
    Finsupp.mapDomain trimZeros (shardedLedger c trs) k =
      (trs.map fun tr => Finsupp.mapDomain trimZeros (circuitLedger c tr) k).sum := by
  rw [shardedLedger, mapDomain_trim_list_sum_apply, List.map_map]
  rfl

/-- If every trace of every circuit of `as.map f` has a zero trimmed ledger at `k`, so has
their sharded sum. -/
theorem trim_zipWith_shardedLedger_eq_zero {α : Type} (f : α → CompiledCircuit F)
    {R : α → List (CircuitTrace F) → Prop} (k : List F)
    {as : List α} {trss : List (List (CircuitTrace F))} (h : List.Forall₂ R as trss)
    (hz : ∀ a ∈ as, ∀ trs, R a trs → ∀ tr ∈ trs,
      Finsupp.mapDomain trimZeros (circuitLedger (f a) tr) k = 0) :
    Finsupp.mapDomain trimZeros (List.zipWith shardedLedger (as.map f) trss).sum k = 0 := by
  induction h with
  | nil => simp
  | @cons a trs as trss hR _ ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Finsupp.mapDomain_add,
        Finsupp.add_apply]
      rw [ih (fun b hb => hz b (List.mem_cons_of_mem _ hb)), add_zero, shardedLedger_trim_apply]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp hv
      exact hz a List.mem_cons_self trs hR tr htr

private theorem forall₂_and {α β : Type} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ S l₁ l₂) :
    List.Forall₂ (fun a b => R a b ∧ S a b) l₁ l₂ := by
  induction h₁ with
  | nil => exact .nil
  | cons hr _ ih =>
      obtain ⟨hs, ht⟩ := List.forall₂_cons.mp h₂
      exact .cons ⟨hr, hs⟩ (ih ht)

/-- Every function trace has a zero trimmed ledger at every `MEMSEG` key. -/
theorem fnTrace_memseg_zero {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id) (logBlowup extDegree : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerPlanFunctionsOrdered callableId plan)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr)
    {k : List F} (hk : k.head? = some (memsegTag : F)) :
    Finsupp.mapDomain trimZeros (circuitLedger (compileRetune logBlowup extDegree inp) tr) k =
      0 := by
  obtain ⟨rows, _, hholds, hled, _⟩ :=
    FnRow.extract_fnRows callableId plan logBlowup extDegree [inp] [tr]
      (by simpa using hinp) (List.Forall₂.cons hsat List.Forall₂.nil)
  have hled' : (rows.map (FnRow.ledger callableId)).sum =
      circuitLedger (compileRetune logBlowup extDegree inp) tr := by
    simpa using hled
  rw [← hled', mapDomain_trim_list_sum_apply, List.map_map]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
  exact FnRow.trim_ledger_memseg_zero small htags callableId idOk (hholds row hrow) hk

/-- Every nonzero entry of the ledger of one trace of a fixed table lies in the encoded map
claims. -/
theorem fixedTableTrace_ledger_support {source : Circuit.System F} (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (logBlowup extDegree : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerFixedTables (F := F) fixedMaps logBlowup)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr)
    (hval : 0 < inp.preprocessed.height →
      ∀ r < tr.height, ∀ l ∈ inp.lookups,
        l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId)) :
    ∀ t, circuitLedger (compileRetune logBlowup extDegree inp) tr t ≠ 0 →
      t ∈ source.mapClaims.map (encode callableId) := by
  intro t hhead
  by_cases hempty : inp.preprocessed.height = 0
  · have hz := lowerFixedTables_empty_ledger_zero fixedMaps logBlowup extDegree hinp hempty tr
      hsat
    rw [hz] at hhead
    exact absurd rfl hhead
  · have hpos : 0 < inp.preprocessed.height := Nat.pos_of_ne_zero hempty
    rw [circuitLedger_retune_compile_eq] at hhead
    simp only [Aiur.Tiling.System.ledger_list_sum, List.map_map] at hhead
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hhead
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Aiur.Tiling.System.ledger_list_sum, List.map_map] at hne
    obtain ⟨v', hv', hne'⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv'
    simp only [Function.comp_apply, airLookupLedger, Finsupp.single_apply] at hne'
    split at hne'
    · rename_i heq
      subst heq
      exact hval hpos r (List.mem_range.mp hr) l hl
    · exact absurd rfl hne'

/-- Every fixed-table trace has a zero trimmed ledger at every `MEMSEG` key. -/
theorem fixedTableTrace_memseg_zero {bound : Nat} (small : SmallCast F bound)
    (htags : 16 < bound) {source : Circuit.System F} (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (logBlowup extDegree : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerFixedTables (F := F) fixedMaps logBlowup)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr)
    (hval : 0 < inp.preprocessed.height →
      ∀ r < tr.height, ∀ l ∈ inp.lookups,
        l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId))
    (w x : F) :
    Finsupp.mapDomain trimZeros (circuitLedger (compileRetune logBlowup extDegree inp) tr)
      (trimZeros [(memsegTag : F), w, x]) = 0 := by
  have hmemNe0 : (memsegTag : F) ≠ 0 := by
    intro h; have := small memsegTag htags h; simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : F) ≠ (memsegTag : F) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) htags h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  by_contra hne
  obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
  obtain ⟨mc, _, rfl⟩ := List.mem_map.mp
    (fixedTableTrace_ledger_support callableId fixedMaps logBlowup extDegree hinp tr hsat hval
      u hu)
  have hh := trimZeros_head (t := [(memsegTag : F), w, x]) eu.symm (by simp) hmemNe0
  simp [encode] at hh
  exact hcallNeMem hh

end Ledger

section Rom

variable {F : Type} [Field F] [DecidableEq F]

/-- The entries of width `w` read off the ROM traces: the entries of every trace of every ROM
circuit of width `w`, in order. When `ws` is duplicate-free this is the block of the unique
circuit of width `w`. -/
def romEntriesAt (w : Nat) (layout : RomLayout) (ws : List Nat)
    (romTraces : List (List (CircuitTrace F))) : List (F × List F) :=
  (List.zipWith (fun w' trs => if w' = w then trs.flatMap (extractRomEntries w' layout) else [])
    ws romTraces).flatten

theorem romEntriesAt_cons (w : Nat) (layout : RomLayout) (w' : Nat) (ws : List Nat)
    (trs : List (CircuitTrace F)) (trss : List (List (CircuitTrace F))) :
    romEntriesAt w layout (w' :: ws) (trs :: trss) =
      (if w' = w then trs.flatMap (extractRomEntries w' layout) else []) ++
        romEntriesAt w layout ws trss := by
  simp [romEntriesAt]

theorem romEntriesAt_eq_nil_of_not_mem {w : Nat} (layout : RomLayout) :
    ∀ {ws : List Nat} (trss : List (List (CircuitTrace F))), w ∉ ws →
      romEntriesAt w layout ws trss = []
  | [], trss, _ => by simp [romEntriesAt]
  | _ :: _, [], _ => by simp [romEntriesAt]
  | w' :: ws, trs :: trss, hw => by
      have hne : w' ≠ w := fun h => hw (h ▸ List.mem_cons_self)
      rw [romEntriesAt_cons]
      simp only [hne, ↓reduceIte, List.nil_append]
      exact romEntriesAt_eq_nil_of_not_mem layout trss (fun h => hw (List.mem_cons_of_mem _ h))

/-- Every entry of width `w` has a payload of length `w`. -/
theorem romEntriesAt_payload_length {w : Nat} (layout : RomLayout) :
    ∀ {ws : List Nat} {trss : List (List (CircuitTrace F))} {e : F × List F},
      e ∈ romEntriesAt w layout ws trss → e.2.length = w
  | [], trss, e, he => by simp [romEntriesAt] at he
  | _ :: _, [], e, he => by simp [romEntriesAt] at he
  | w' :: ws, trs :: trss, e, he => by
      rw [romEntriesAt_cons, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he with hw
        · subst hw
          obtain ⟨tr, _, htr⟩ := List.mem_flatMap.mp he
          exact klaneRomEntries_payload_length _ _ tr htr
        · cases he
      · exact romEntriesAt_payload_length layout he

/-- Every entry of the sharded ROM is an entry of some width of `ws`. -/
theorem mem_romEntriesAt_of_mem (layout : RomLayout) :
    ∀ {ws : List Nat} {trss : List (List (CircuitTrace F))} {e : F × List F},
      e ∈ (extractWidthROMSharded ws layout trss).entries →
        ∃ w ∈ ws, e ∈ romEntriesAt w layout ws trss
  | [], trss, e, he => by simp [extractWidthROMSharded] at he
  | _ :: _, [], e, he => by simp [extractWidthROMSharded] at he
  | w' :: ws, trs :: trss, e, he => by
      simp only [extractWidthROMSharded, List.zipWith_cons_cons, List.flatten_cons,
        List.mem_append] at he
      rcases he with he | he
      · refine ⟨w', List.mem_cons_self, ?_⟩
        rw [romEntriesAt_cons]
        simp only [↓reduceIte]
        exact List.mem_append_left _ he
      · obtain ⟨w, hw, hmem⟩ := mem_romEntriesAt_of_mem layout (ws := ws) (trss := trss)
          (by simpa [extractWidthROMSharded] using he)
        refine ⟨w, List.mem_cons_of_mem _ hw, ?_⟩
        rw [romEntriesAt_cons]
        exact List.mem_append_right _ hmem

/-- For duplicate-free widths, a bound on the entries of each ROM circuit bounds the entries of
each width. -/
theorem romEntriesAt_length_lt {n : Nat} (layout : RomLayout) {w : Nat} :
    ∀ {ws : List Nat} {trss : List (List (CircuitTrace F))}, ws.Nodup →
      List.Forall₂ (fun w trs => (trs.flatMap (extractRomEntries w layout)).length + 1 < n)
        ws trss →
      w ∈ ws → (romEntriesAt w layout ws trss).length + 1 < n
  | [], _, _, _, hw => by cases hw
  | _ :: _, [], _, h, _ => by cases h
  | w' :: ws, trs :: trss, hnd, h, hw => by
      obtain ⟨hR, hT⟩ := List.forall₂_cons.mp h
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      rw [romEntriesAt_cons]
      by_cases hw' : w' = w
      · subst hw'
        simp only [↓reduceIte]
        rw [romEntriesAt_eq_nil_of_not_mem layout trss hnot, List.append_nil]
        exact hR
      · simp only [hw', ↓reduceIte, List.nil_append]
        exact romEntriesAt_length_lt layout hnd' hT
          ((List.mem_cons.mp hw).resolve_left (fun h => hw' h.symm))

private theorem count_flatMap_sub (f : CircuitTrace F → List (F × List F)) (x y : F) :
    ∀ trs : List (CircuitTrace F),
      (trs.map fun tr => ((((f tr).filter fun e => decide (e.1 = x)).length : F) -
        (((f tr).filter fun e => decide (e.1 = y)).length : F))).sum =
      ((((trs.flatMap f).filter fun e => decide (e.1 = x)).length : F) -
        (((trs.flatMap f).filter fun e => decide (e.1 = y)).length : F))
  | [] => by simp
  | tr :: trs => by
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
        List.length_append, Nat.cast_add, count_flatMap_sub f x y trs]
      ring

/-- **The ROM slice at a `MEMSEG` key.** For segmented ROM circuits of widths `ws` with the
AIR on every trace, the trimmed ledger at `trimZeros [memsegTag, w, x]` is
`count x - count (x - 1)` over the entries of width `w`. -/
theorem romSlice_memseg_trim_apply {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (layout : RomLayout) (logBlowup extDegree : Nat) {w : Nat} (hw : w < bound) (x : F) :
    ∀ {ws : List Nat} {trss : List (List (CircuitTrace F))},
      (∀ w' ∈ ws, w' < bound) →
      List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
        (ws.map fun w' => compileRetune logBlowup extDegree
          (lowerKLaneRomCircuit w' (romLayoutLanes layout w') true)) trss →
      Finsupp.mapDomain trimZeros
          (List.zipWith shardedLedger
            (ws.map fun w' => compileRetune logBlowup extDegree
              (lowerKLaneRomCircuit w' (romLayoutLanes layout w') true)) trss).sum
          (trimZeros [(memsegTag : F), (w : F), x]) =
        ((((romEntriesAt w layout ws trss).filter fun e => decide (e.1 = x)).length : F) -
          (((romEntriesAt w layout ws trss).filter fun e => decide (e.1 = x - 1)).length : F))
  | [], trss, _, h => by
      cases h
      simp [romEntriesAt]
  | _ :: _, [], _, h => by cases h
  | w' :: ws, trs :: trss, hws, h => by
      obtain ⟨hR, hT⟩ := List.forall₂_cons.mp h
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Finsupp.mapDomain_add,
        Finsupp.add_apply]
      rw [romSlice_memseg_trim_apply small htags layout logBlowup extDegree hw x
        (fun v hv => hws v (List.mem_cons_of_mem _ hv)) hT, shardedLedger_trim_apply,
        romEntriesAt_cons]
      by_cases hw' : w' = w
      · subst hw'
        simp only [↓reduceIte]
        rw [List.map_congr_left (fun tr htr => klaneRom_memseg_trim_apply small htags w'
            (romLayoutLanes layout w') logBlowup extDegree tr (hR tr htr) x),
          count_flatMap_sub (fun tr => klaneRomEntries w' (romLayoutLanes layout w') tr),
          show (fun tr => klaneRomEntries w' (romLayoutLanes layout w') tr) =
            extractRomEntries (F := F) w' layout from rfl]
        simp only [List.filter_append, List.length_append, Nat.cast_add]
        ring
      · simp only [hw', ↓reduceIte, List.nil_append]
        rw [List.sum_eq_zero, zero_add]
        intro v hv
        obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp hv
        exact klaneRom_memseg_trim_other_width small htags hw (hws w' List.mem_cons_self) hw'
          logBlowup extDegree tr (hR tr htr) x

end Rom

/-- The number of entries of a list, counted address by address over a finite type. -/
theorem sum_filter_fst_length {α β : Type} [Fintype α] [DecidableEq α] (es : List (α × β)) :
    (∑ x : α, (es.filter fun e => decide (e.1 = x)).length) = es.length := by
  induction es with
  | nil => simp
  | cons e rest ih =>
      simp only [List.filter_cons, apply_ite List.length, List.length_cons]
      have hstep : (∑ x : α,
          (if decide (e.1 = x) = true then
            (rest.filter fun e' => decide (e'.1 = x)).length + 1
          else (rest.filter fun e' => decide (e'.1 = x)).length)) =
          (∑ x : α, (rest.filter fun e' => decide (e'.1 = x)).length) +
          (∑ x : α, if e.1 = x then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : e.1 = x <;> simp [hx]
      rw [hstep, ih]
      simp

/-- The preamble ledger at the `MEMSEG` key of a width `w ∈ romWidths` is the boundary of the
intervals of `w`. -/
theorem memsegPreambleLedger_trim_apply {p : Nat} [Fact (Nat.Prime p)]
    {romWidths : List Nat} (hnd : romWidths.Nodup) (hwLt : ∀ w ∈ romWidths, w < p)
    (ivlsOf : Nat → List (Nat × Nat)) {w : Nat} (hw : w ∈ romWidths) (x : ZMod p) :
    Finsupp.mapDomain trimZeros (memsegPreambleLedger romWidths ivlsOf)
        (trimZeros [(memsegTag : ZMod p), (w : ZMod p), x]) =
      memsegBoundaryZ p (ivlsOf w) x := by
  have small : SmallCast (ZMod p) p := smallCast_zmod p le_rfl
  have hwP : w < p := hwLt w hw
  set k := trimZeros [(memsegTag : ZMod p), (w : ZMod p), x]
  unfold memsegPreambleLedger
  rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
  simp only [Aiur.Tiling.System.ledger_list_sum, List.map_map]
  have hpair3 : ∀ (w' : Nat) (a : ZMod p),
      trimZeros [(memsegTag : ZMod p), (w' : ZMod p), a] = k ↔
        (w' : ZMod p) = (w : ZMod p) ∧ a = x := by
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
          Finsupp.single [(memsegTag : ZMod p), (w' : ZMod p), (iv.2 : ZMod p)] 1 +
          Finsupp.single [(memsegTag : ZMod p), (w' : ZMod p), (iv.1 : ZMod p)] (-1)).sum) k =
      if w' = w then memsegBoundaryZ p (ivlsOf w) x else 0 := by
    intro w' hw'
    rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
    simp only [Aiur.Tiling.System.ledger_list_sum, List.map_map, Function.comp_def,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_apply,
      hpair3]
    by_cases heqW : w' = w
    · subst heqW
      simp only [↓reduceIte, true_and]
      unfold memsegBoundaryZ
      congr 1
      apply List.map_congr_left
      intro iv _
      have h2' : ((iv.2 : ZMod p) = x) ↔ (x = (iv.2 : ZMod p)) := eq_comm
      have h1' : ((iv.1 : ZMod p) = x) ↔ (x = (iv.1 : ZMod p)) := eq_comm
      simp only [h1', h2']
      have hif : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          ((if P then (1 : ZMod p) else 0) + if Q then (-1 : ZMod p) else 0) =
          (if P then (1 : ZMod p) else 0) - (if Q then (1 : ZMod p) else 0) := by
        intro P Q _ _
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      exact hif (x = (iv.2 : ZMod p)) (x = (iv.1 : ZMod p))
    · have hcastNe : (w' : ZMod p) ≠ (w : ZMod p) := fun h =>
        heqW (small.inj (hwLt w' hw') hwP h)
      simp only [heqW, ↓reduceIte, hcastNe, false_and]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      simp
  have hpickW : ∀ (ws : List Nat) (f : Nat → ZMod p), ws.Nodup → w ∈ ws →
      (∀ w' ∈ ws, w' ≠ w → f w' = 0) → (ws.map f).sum = f w := by
    intro ws f hndW hwIn hzeroW
    induction ws with
    | nil => cases hwIn
    | cons a as ih =>
        obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndW
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hwIn with rfl | hmemAs
        · have hrest0 : (as.map f).sum = 0 :=
            List.sum_eq_zero fun v hv => by
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
              exact hzeroW b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
          rw [hrest0, add_zero]
        · rw [hzeroW a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
          exact ih hndAs hmemAs (fun b hb => hzeroW b (List.mem_cons_of_mem _ hb))
  rw [hpickW romWidths _ hnd hw (fun w' hw' hne => by
    have := hwidthEval w' hw'; simpa [hne] using this)]
  simpa using hwidthEval w hw

/-- **Segmented ROM validity over several shards (`ZMod p`).** If a lowered system is
satisfied over several shards with `segmented = true` and the boundary ledger
`memsegPreambleLedger romWidths ivlsOf`, where each `ivlsOf w` is sorted and disjoint in
`[0, p)`, the widths are distinct and below `p`, and the entries of each ROM width over all its
traces number fewer than `p - 1`, then the ROM read off the ROM traces is `Valid`. -/
theorem extractWidthROMSharded_valid_segmented_zmod {p : Nat} [Fact (Nat.Prime p)]
    (hp16 : 16 < p)
    {source : Circuit.System (ZMod p)} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hnd : romWidths.Nodup)
    (hwLt : ∀ w ∈ romWidths, w < p)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message (ZMod p))
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP p (ivlsOf w))
    (traces : List (List (CircuitTrace (ZMod p))))
    (hsat : LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hromCnt : List.Forall₂
      (fun w trs => (trs.flatMap (extractRomEntries w romLayout)).length + 1 < p)
      romWidths (romShardsOf callableId plan fixedMaps logBlowup traces)) :
    (extractWidthROMSharded romWidths romLayout
      (romShardsOf callableId plan fixedMaps logBlowup traces)).Valid := by
  have small : SmallCast (ZMod p) p := smallCast_zmod p le_rfl
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, _⟩ := hsat.split
  set fnTrs := fnShardsOf callableId plan traces
  set tblTrs := tblShardsOf callableId plan fixedMaps logBlowup traces
  set romTrs := romShardsOf callableId plan fixedMaps logBlowup traces
  have hmemNe0 : (memsegTag : ZMod p) ≠ 0 := by
    intro h; have := small memsegTag hp16 h; simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : ZMod p) ≠ (memsegTag : ZMod p) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) hp16 h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have hRomAir' : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
      (romWidths.map fun w' => compileRetune logBlowup extDegree
        (lowerKLaneRomCircuit w' (romLayoutLanes romLayout w') true)) romTrs := by
    simpa only [lowerRomCircuitsWithLayout_eq, List.map_map, Function.comp_def] using hRomAir
  have hTblBoth := forall₂_and (List.forall₂_map_left_iff.mp hTblAir) hsat.fixedValid
  -- The `MEMSEG` balance of each width over the entries of all its traces.
  have hbalW : ∀ w ∈ romWidths, ∀ x : ZMod p,
      ((((romEntriesAt w romLayout romWidths romTrs).filter
          fun e => decide (e.1 = x)).length : ZMod p) -
        (((romEntriesAt w romLayout romWidths romTrs).filter
          fun e => decide (e.1 = x - 1)).length : ZMod p)) +
        memsegBoundaryZ p (ivlsOf w) x = 0 := by
    intro w hw x
    set k := trimZeros [(memsegTag : ZMod p), (w : ZMod p), x]
    have hkHead : k.head? = some (memsegTag : ZMod p) := by
      simp [k, trimZeros, hmemNe0]
    have hbal := congrArg (fun L : Ledger (ZMod p) => L k) hsat.logupBalanced
    rw [hledSplit] at hbal
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hbal
    have hfn0 := trim_zipWith_shardedLedger_eq_zero (compileRetune logBlowup extDegree) k
      (List.forall₂_map_left_iff.mp hFnAir) (fun inp hinp trs hR tr htr =>
        fnTrace_memseg_zero small hp16 callableId idOk plan logBlowup extDegree hinp tr
          (hR tr htr) hkHead)
    have htbl0 := trim_zipWith_shardedLedger_eq_zero (compileRetune logBlowup extDegree) k
      hTblBoth (fun inp hinp trs hR tr htr =>
        fixedTableTrace_memseg_zero small hp16 callableId fixedMaps logBlowup extDegree hinp tr
          (hR.1 tr htr) (hR.2 tr htr) (w : ZMod p) x)
    have hrootNe : trimZeros (encode callableId root) ≠ k := by
      intro heq
      have hh := trimZeros_head (t := [(memsegTag : ZMod p), (w : ZMod p), x]) heq.symm
        (by simp) hmemNe0
      simp [encode] at hh
      exact hcallNeMem hh
    have hromEq : Finsupp.mapDomain trimZeros
        (List.zipWith shardedLedger
          ((lowerRomCircuitsWithLayout (F := ZMod p) romWidths true romLayout).map
            (compileRetune logBlowup extDegree)) romTrs).sum k =
        ((((romEntriesAt w romLayout romWidths romTrs).filter
            fun e => decide (e.1 = x)).length : ZMod p) -
          (((romEntriesAt w romLayout romWidths romTrs).filter
            fun e => decide (e.1 = x - 1)).length : ZMod p)) := by
      have := romSlice_memseg_trim_apply small hp16 romLayout logBlowup extDegree (hwLt w hw) x
        hwLt hRomAir'
      simpa only [lowerRomCircuitsWithLayout_eq, List.map_map, Function.comp_def] using this
    have hpreEq := memsegPreambleLedger_trim_apply hnd hwLt ivlsOf hw x
    rw [hfn0, htbl0, hromEq, hpreEq] at hbal
    simp only [Finsupp.mapDomain_single, Finsupp.single_apply, hrootNe, ↓reduceIte] at hbal
    linear_combination hbal
  -- Each address occurs at most once among the entries of each width.
  have hsingleCount : ∀ w ∈ romWidths, ∀ x : ZMod p,
      ((romEntriesAt w romLayout romWidths romTrs).filter fun e => decide (e.1 = x)).length ≤ 1 := by
    intro w hw x
    have hcnt := romEntriesAt_length_lt romLayout hnd hromCnt hw
    rw [← sum_filter_fst_length] at hcnt
    exact (memseg_balance_implies_unique_zmod (hdisj w hw) hcnt (hbalW w hw) x).2
  intro a ha b hb haddrEq hlenEq
  obtain ⟨wa, hwa, haE⟩ := mem_romEntriesAt_of_mem romLayout ha
  obtain ⟨wb, hwb, hbE⟩ := mem_romEntriesAt_of_mem romLayout hb
  have hla := romEntriesAt_payload_length romLayout haE
  have hlb := romEntriesAt_payload_length romLayout hbE
  have hwEq : wa = wb := by omega
  subst hwEq
  have hle1 := hsingleCount wa hwa a.1
  set es := romEntriesAt wa romLayout romWidths romTrs
  have haF : a ∈ es.filter fun e => decide (e.1 = a.1) :=
    List.mem_filter.mpr ⟨haE, decide_eq_true rfl⟩
  have hbF : b ∈ es.filter fun e => decide (e.1 = a.1) :=
    List.mem_filter.mpr ⟨hbE, decide_eq_true haddrEq.symm⟩
  cases hfilt : es.filter fun e => decide (e.1 = a.1) with
  | nil => rw [hfilt] at haF; cases haF
  | cons y rest =>
      rw [hfilt, List.length_cons] at hle1
      have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrestNil
      rw [hfilt, List.mem_singleton] at haF hbF
      rw [haF, hbF]

section VectorizedRom

variable {F : Type} [Field F] [DecidableEq F]

/-- Split a sharded vectorized system into its function, fixed-table, and ROM slices. -/
theorem LoweredVectorizedSystemSatisfiedSharded.split {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {vplan : Vectorize.VectorizedPlan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (List (CircuitTrace F))}
    (hsat : LoweredVectorizedSystemSatisfiedSharded callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces) :
    let fnCs := (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).map
      (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map
      (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := vecFnShardsOf callableId vplan traces
    let tblTrs := vecTblShardsOf callableId vplan fixedMaps logBlowup traces
    let romTrs := vecRomShardsOf callableId vplan fixedMaps logBlowup traces
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) fnCs fnTrs ∧
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) tblCs tblTrs ∧
    List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr) romCs romTrs ∧
    (List.zipWith shardedLedger
        (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
          segmented extDegree romLayout)
        traces).sum =
      (List.zipWith shardedLedger fnCs fnTrs).sum +
      (List.zipWith shardedLedger tblCs tblTrs).sum +
      (List.zipWith shardedLedger romCs romTrs).sum ∧
    shardedBudget fnCs fnTrs ≤
      shardedBudget
        (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
          segmented extDegree romLayout)
        traces := by
  dsimp only
  set fnIn := Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set romIn := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  set cr := compileRetune (F := F) logBlowup extDegree
  have hfull :
      Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout =
        (fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr := by
    unfold Vectorize.lowerVectorizedFullSystem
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
      vecFnShardsOf callableId vplan traces := by
    unfold vecFnShardsOf
    rw [List.take_take, hlenFT, hlenFn, Nat.min_eq_left (Nat.le_add_right _ _)]
  have htblEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).drop (fnIn.map cr).length =
      vecTblShardsOf callableId vplan fixedMaps logBlowup traces := by
    unfold vecTblShardsOf
    rw [List.drop_take, hlenFT, hlenFn, Nat.add_sub_cancel_left]
  have hromEq : traces.drop (fnIn.map cr ++ tblIn.map cr).length =
      vecRomShardsOf callableId vplan fixedMaps logBlowup traces := by
    unfold vecRomShardsOf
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
  · rw [hfull, zipWith_append_left_split shardedLedger hlenAll,
      zipWith_append_left_split shardedLedger hlenFT', hfnEq, htblEq, hromEq,
      List.sum_append, List.sum_append]
  · unfold shardedBudget
    rw [hfull, zipWith_append_left_split _ hlenAll, zipWith_append_left_split _ hlenFT',
      hfnEq, htblEq, hromEq, List.sum_append, List.sum_append]
    omega

private theorem mem_lowerVectorizedPlanFunctionsOrdered_raw {source : Circuit.System F}
    {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Vectorize.VectorizedPlan source id) :
    ∀ {inp : CircuitInput F},
      inp ∈ Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan →
      (∃ p ∈ vplan.base.groups, inp = lowerGroupLayout p.checked.layout) ∨
      (∃ c ∈ source.chips,
        inp = Vectorize.lowerVectorizedChip callableId (Activation.compile c) c.numVars
          (vplan.lanesOf c.name)) := by
  have go : ∀ (chips : List (Circuit.Chip F)) (acc : List String × List (CircuitInput F)),
      (∀ c ∈ chips, c ∈ source.chips) →
      (∀ x ∈ acc.2, (∃ p ∈ vplan.base.groups, x = lowerGroupLayout p.checked.layout) ∨
        (∃ c ∈ source.chips,
          x = Vectorize.lowerVectorizedChip callableId (Activation.compile c) c.numVars
            (vplan.lanesOf c.name))) →
      ∀ x ∈ (chips.foldl (fun (emittedGroups, out) chip =>
        match vplan.base.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
        | some p =>
            let gname := p.checked.layout.name
            if emittedGroups.contains gname then (emittedGroups, out)
            else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
        | none =>
            let k := vplan.lanesOf chip.name
            (emittedGroups,
              out ++ [Vectorize.lowerVectorizedChip callableId (Activation.compile chip) chip.numVars k]))
        acc).2,
        (∃ p ∈ vplan.base.groups, x = lowerGroupLayout p.checked.layout) ∨
        (∃ c ∈ source.chips,
          x = Vectorize.lowerVectorizedChip callableId (Activation.compile c) c.numVars
            (vplan.lanesOf c.name)) := by
    intro chips
    induction chips with
    | nil => intro acc _ hacc; exact hacc
    | cons chip rest ih =>
        intro ⟨emitted, out⟩ hchips hacc
        simp only [List.foldl_cons]
        refine ih _ (fun c hc => hchips c (List.mem_cons_of_mem _ hc)) ?_
        cases hf : vplan.base.groups.find?
            (fun p => p.checked.layout.members.any (·.name == chip.name)) with
        | some p =>
            dsimp only
            split_ifs
            · exact hacc
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hacc x hx
              · rw [List.mem_singleton] at hx
                exact Or.inl ⟨p, List.mem_of_find?_eq_some hf, hx⟩
        | none =>
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hacc x hx
            · rw [List.mem_singleton] at hx
              exact Or.inr ⟨chip, hchips chip List.mem_cons_self, hx⟩
  intro inp hinp
  exact go source.chips ([], []) (fun _ h => h) (fun _ h => nomatch h) inp hinp

omit [DecidableEq F] in
private theorem lowerVectorizedChip_lookup_head (callableId : String → Nat)
    (chip : Circuit.Chip F) (activationCol K : Nat) {l : AirLookup F}
    (hl : l ∈ (Vectorize.lowerVectorizedChip callableId chip activationCol K).lookups) :
    (∃ rest, l.args = .const (callTag : F) :: rest) ∨
    (∃ rest, l.args = .const (romTag : F) :: rest) := by
  unfold Vectorize.lowerVectorizedChip at hl
  split_ifs at hl
  · unfold lowerSingleChip at hl
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
    rcases hl with (rfl | ⟨s, _, rfl⟩) | ⟨cell, _, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hl
    rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, s, _, rfl⟩) | ⟨_, _, cell, _, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- Every function trace of a `VectorizedPlan` has a zero trimmed ledger at every `MEMSEG` key. -/
theorem vecFnTrace_memseg_zero {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : Vectorize.VectorizedPlan source id) (logBlowup extDegree : Nat)
    {inp : CircuitInput F}
    (hinp : inp ∈ Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr)
    {k : List F} (hk : k.head? = some (memsegTag : F)) :
    Finsupp.mapDomain trimZeros (circuitLedger (compileRetune logBlowup extDegree inp) tr) k =
      0 := by
  rcases mem_lowerVectorizedPlanFunctionsOrdered_raw callableId vplan hinp with
    ⟨p, hp, rfl⟩ | ⟨c, _, rfl⟩
  · unfold circuitLedger
    rw [mapDomain_trim_list_sum_apply, List.map_map]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply]
    have hrLt : r < tr.height := List.mem_range.mp hr
    have hholds : (FnRow.group (plan := vplan.base) p hp (tr.mainRow r)).Holds callableId :=
      (lowerGroupLayout_rowSatisfied_iff p.checked.layout logBlowup extDegree tr r).mp (hsat r hrLt)
    rw [lowerGroupLayout_rowLedger_eq p.checked.layout logBlowup extDegree tr r]
    exact FnRow.trim_ledger_memseg_zero small htags callableId idOk hholds hk
  · by_contra hne
    obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
    rw [circuitLedger_retune_compile_eq] at hu
    simp only [Aiur.Tiling.System.ledger_list_sum, List.map_map] at hu
    obtain ⟨v, hv, hne1⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hu
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Aiur.Tiling.System.ledger_list_sum, List.map_map] at hne1
    obtain ⟨v', hv', hne2⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne1
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv'
    simp only [Function.comp_apply, airLookupLedger, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq
      subst heq
      have hcallNe0 : (callTag : F) ≠ 0 := by
        intro h; have := small callTag (by simp [callTag]; omega) h; simp [callTag] at this
      have hromNe0 : (romTag : F) ≠ 0 := by
        intro h; have := small romTag (by simp [romTag]; omega) h; simp [romTag] at this
      have hcallNeMem : (callTag : F) ≠ (memsegTag : F) := by
        intro h
        have := small.inj (a := callTag) (b := memsegTag) (by simp [callTag]; omega) htags h
        simp [callTag, memsegTag] at this
      have hromNeMem : (romTag : F) ≠ (memsegTag : F) := by
        intro h
        have := small.inj (a := romTag) (b := memsegTag) (by simp [romTag]; omega) htags h
        simp [romTag, memsegTag] at this
      rcases lowerVectorizedChip_lookup_head callableId (Activation.compile c) c.numVars
          (vplan.lanesOf c.name) hl with ⟨rest, hargs⟩ | ⟨rest, hargs⟩
      · rw [hargs] at eu
        simp only [List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, trimZeros,
          hcallNe0, false_and, ↓reduceIte] at eu
        rw [← eu] at hk
        simp [hcallNeMem] at hk
      · rw [hargs] at eu
        simp only [List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, trimZeros,
          hromNe0, false_and, ↓reduceIte] at eu
        rw [← eu] at hk
        simp [hromNeMem] at hk
    · exact absurd rfl hne2

/-- **Segmented ROM validity over several shards for a vectorized system (`ZMod p`).** -/
theorem extractWidthROMSharded_valid_segmented_zmod_vectorized {p : Nat} [Fact (Nat.Prime p)]
    (hp16 : 16 < p)
    {source : Circuit.System (ZMod p)} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : Vectorize.VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hnd : romWidths.Nodup)
    (hwLt : ∀ w ∈ romWidths, w < p)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message (ZMod p))
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP p (ivlsOf w))
    (traces : List (List (CircuitTrace (ZMod p))))
    (hsat : LoweredVectorizedSystemSatisfiedSharded callableId vplan fixedMaps romWidths logBlowup
      true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hromCnt : List.Forall₂
      (fun w trs => (trs.flatMap (extractRomEntries w romLayout)).length + 1 < p)
      romWidths (vecRomShardsOf callableId vplan fixedMaps logBlowup traces)) :
    (extractWidthROMSharded romWidths romLayout
      (vecRomShardsOf callableId vplan fixedMaps logBlowup traces)).Valid := by
  have small : SmallCast (ZMod p) p := smallCast_zmod p le_rfl
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, _⟩ := hsat.split
  set tblTrs := vecTblShardsOf callableId vplan fixedMaps logBlowup traces
  set romTrs := vecRomShardsOf callableId vplan fixedMaps logBlowup traces
  have hmemNe0 : (memsegTag : ZMod p) ≠ 0 := by
    intro h; have := small memsegTag hp16 h; simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : ZMod p) ≠ (memsegTag : ZMod p) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) hp16 h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have hRomAir' : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
      (romWidths.map fun w' => compileRetune logBlowup extDegree
        (lowerKLaneRomCircuit w' (romLayoutLanes romLayout w') true)) romTrs := by
    simpa only [lowerRomCircuitsWithLayout_eq, List.map_map, Function.comp_def] using hRomAir
  have hTblBoth := forall₂_and (List.forall₂_map_left_iff.mp hTblAir) hsat.fixedValid
  have hbalW : ∀ w ∈ romWidths, ∀ x : ZMod p,
      ((((romEntriesAt w romLayout romWidths romTrs).filter
          fun e => decide (e.1 = x)).length : ZMod p) -
        (((romEntriesAt w romLayout romWidths romTrs).filter
          fun e => decide (e.1 = x - 1)).length : ZMod p)) +
        memsegBoundaryZ p (ivlsOf w) x = 0 := by
    intro w hw x
    set k := trimZeros [(memsegTag : ZMod p), (w : ZMod p), x]
    have hkHead : k.head? = some (memsegTag : ZMod p) := by
      simp [k, trimZeros, hmemNe0]
    have hbal := congrArg (fun L : Ledger (ZMod p) => L k) hsat.logupBalanced
    rw [hledSplit] at hbal
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hbal
    have hfn0 := trim_zipWith_shardedLedger_eq_zero (compileRetune logBlowup extDegree) k
      (List.forall₂_map_left_iff.mp hFnAir) (fun inp hinp trs hR tr htr =>
        vecFnTrace_memseg_zero small hp16 callableId idOk vplan logBlowup extDegree hinp tr
          (hR tr htr) hkHead)
    have htbl0 := trim_zipWith_shardedLedger_eq_zero (compileRetune logBlowup extDegree) k
      hTblBoth (fun inp hinp trs hR tr htr =>
        fixedTableTrace_memseg_zero small hp16 callableId fixedMaps logBlowup extDegree hinp tr
          (hR.1 tr htr) (hR.2 tr htr) (w : ZMod p) x)
    have hrootNe : trimZeros (encode callableId root) ≠ k := by
      intro heq
      have hh := trimZeros_head (t := [(memsegTag : ZMod p), (w : ZMod p), x]) heq.symm
        (by simp) hmemNe0
      simp [encode] at hh
      exact hcallNeMem hh
    have hromEq : Finsupp.mapDomain trimZeros
        (List.zipWith shardedLedger
          ((lowerRomCircuitsWithLayout (F := ZMod p) romWidths true romLayout).map
            (compileRetune logBlowup extDegree)) romTrs).sum k =
        ((((romEntriesAt w romLayout romWidths romTrs).filter
            fun e => decide (e.1 = x)).length : ZMod p) -
          (((romEntriesAt w romLayout romWidths romTrs).filter
            fun e => decide (e.1 = x - 1)).length : ZMod p)) := by
      have := romSlice_memseg_trim_apply small hp16 romLayout logBlowup extDegree (hwLt w hw) x
        hwLt hRomAir'
      simpa only [lowerRomCircuitsWithLayout_eq, List.map_map, Function.comp_def] using this
    have hpreEq := memsegPreambleLedger_trim_apply hnd hwLt ivlsOf hw x
    rw [hfn0, htbl0, hromEq, hpreEq] at hbal
    simp only [Finsupp.mapDomain_single, Finsupp.single_apply, hrootNe, ↓reduceIte] at hbal
    linear_combination hbal
  have hsingleCount : ∀ w ∈ romWidths, ∀ x : ZMod p,
      ((romEntriesAt w romLayout romWidths romTrs).filter fun e => decide (e.1 = x)).length ≤ 1 := by
    intro w hw x
    have hcnt := romEntriesAt_length_lt romLayout hnd hromCnt hw
    rw [← sum_filter_fst_length] at hcnt
    exact (memseg_balance_implies_unique_zmod (hdisj w hw) hcnt (hbalW w hw) x).2
  intro a ha b hb haddrEq hlenEq
  obtain ⟨wa, hwa, haE⟩ := mem_romEntriesAt_of_mem romLayout ha
  obtain ⟨wb, hwb, hbE⟩ := mem_romEntriesAt_of_mem romLayout hb
  have hla := romEntriesAt_payload_length romLayout haE
  have hlb := romEntriesAt_payload_length romLayout hbE
  have hwEq : wa = wb := by omega
  subst hwEq
  have hle1 := hsingleCount wa hwa a.1
  set es := romEntriesAt wa romLayout romWidths romTrs
  have haF : a ∈ es.filter fun e => decide (e.1 = a.1) :=
    List.mem_filter.mpr ⟨haE, decide_eq_true rfl⟩
  have hbF : b ∈ es.filter fun e => decide (e.1 = a.1) :=
    List.mem_filter.mpr ⟨hbE, decide_eq_true haddrEq.symm⟩
  cases hfilt : es.filter fun e => decide (e.1 = a.1) with
  | nil => rw [hfilt] at haF; cases haF
  | cons y rest =>
      rw [hfilt, List.length_cons] at hle1
      have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrestNil
      rw [hfilt, List.mem_singleton] at haF hbF
      rw [haF, hbF]

end VectorizedRom

end Ix.Cert.IxVMBridge

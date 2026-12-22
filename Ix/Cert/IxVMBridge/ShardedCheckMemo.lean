import Ix.Cert.IxVMBridge.Sharded
import Aiur.MultiStarkBridgeExt

set_option autoImplicit false

/-! # The memo check from a sharded lowered system

`Aiur.MultiStarkBridge.lowerFullSystem_satisfied_implies_checkMemo` derives
`plan.checkMemo` from a lowered system with one trace per circuit. This file proves the same
conclusion from `LoweredSystemSatisfiedSharded`, where each circuit has a list of traces.

The proof flattens every slice of the sharded system into `(circuit, trace)` pairs: a circuit
with `n` traces is repeated `n` times (`ShardFlat.inputs`), and the traces are concatenated.
The function rows, fixed-table support and ROM support statements only depend on each trace
together with its own circuit, so they hold for the flattened lists, and the flattened ledger
is the sharded ledger. ROM traces are never merged into one trace: the ROM extracted from the
flattened lists is `extractWidthROM` over the repeated widths, which is
`extractWidthROMSharded`.

## Main results

* `checkMemo_of_fnRows_balanced`: `plan.checkMemo` from function rows, a fixed-table ledger and
  a ROM ledger with the expected supports, and a balanced trimmed total ledger.
* `lowerFullSystem_satisfied_implies_checkMemo_sharded`: the sharded headline bridge.
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger SmallCast trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_inspect trimZeros_eq_iff)

/-! ## Flattening a list of shards -/

namespace ShardFlat

variable {α β γ : Type*}

/-- Each `x` of `xs` repeated once per entry of the matching list of `tss`. Zipped with
`tss.flatten`, it pairs every trace with its own circuit. -/
def inputs (xs : List α) (tss : List (List β)) : List α :=
  (List.zipWith (fun x ts => ts.map fun _ => x) xs tss).flatten

@[simp] theorem inputs_nil_left (tss : List (List β)) : inputs ([] : List α) tss = [] := by
  simp [inputs]

@[simp] theorem inputs_nil_right (xs : List α) : inputs xs ([] : List (List β)) = [] := by
  simp [inputs]

@[simp] theorem inputs_cons (x : α) (xs : List α) (ts : List β) (tss : List (List β)) :
    inputs (x :: xs) (ts :: tss) = ts.map (fun _ => x) ++ inputs xs tss := by
  simp [inputs]

theorem mem_of_mem_inputs {xs : List α} {tss : List (List β)} {a : α}
    (h : a ∈ inputs xs tss) : a ∈ xs := by
  induction xs generalizing tss with
  | nil => simp at h
  | cons x xs ih =>
      cases tss with
      | nil => simp at h
      | cons ts tss =>
          rw [inputs_cons, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)

theorem inputs_map (g : α → γ) (xs : List α) (tss : List (List β)) :
    (inputs xs tss).map g = inputs (xs.map g) tss := by
  induction xs generalizing tss with
  | nil => simp
  | cons x xs ih =>
      cases tss with
      | nil => simp
      | cons ts tss => simp [ih]

theorem zipWith_map_const (f : α → β → γ) (x : α) :
    ∀ ts : List β, List.zipWith f (ts.map fun _ => x) ts = ts.map (f x)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_const f x ts]

theorem zipWith_inputs (f : α → β → γ) (xs : List α) (tss : List (List β)) :
    List.zipWith f (inputs xs tss) tss.flatten =
      (List.zipWith (fun x ts => ts.map (f x)) xs tss).flatten := by
  induction xs generalizing tss with
  | nil => simp
  | cons x xs ih =>
      cases tss with
      | nil => simp
      | cons ts tss =>
          rw [inputs_cons, List.flatten_cons, List.zipWith_append (by simp), zipWith_map_const,
            ih]
          simp

theorem sum_zipWith_inputs [AddCommMonoid γ] (f : α → β → γ) (xs : List α)
    (tss : List (List β)) :
    (List.zipWith f (inputs xs tss) tss.flatten).sum =
      (List.zipWith (fun x ts => (ts.map (f x)).sum) xs tss).sum := by
  rw [zipWith_inputs, List.sum_flatten, List.map_zipWith]

theorem forall₂_map_const {R : α → β → Prop} (x : α) :
    ∀ {ts : List β}, (∀ t ∈ ts, R x t) → List.Forall₂ R (ts.map fun _ => x) ts
  | [], _ => List.Forall₂.nil
  | t :: _, h =>
      List.Forall₂.cons (h t List.mem_cons_self)
        (forall₂_map_const x fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

theorem forall₂_inputs {R : α → β → Prop} :
    ∀ {xs : List α} {tss : List (List β)},
      List.Forall₂ (fun x ts => ∀ t ∈ ts, R x t) xs tss →
      List.Forall₂ R (inputs xs tss) tss.flatten
  | [], [], _ => by simp
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, ts :: tss, h => by
      obtain ⟨hh, ht⟩ := List.forall₂_cons.mp h
      rw [inputs_cons, List.flatten_cons]
      exact List.rel_append (forall₂_map_const x hh) (forall₂_inputs ht)

end ShardFlat

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem totalRows_flatten (tss : List (List (CircuitTrace F))) :
    totalRows tss.flatten = shardedRows tss := by
  simp [totalRows, shardedRows, List.map_flatten, List.sum_flatten, Function.comp_def]
  rfl

theorem extractWidthROMSharded_eq_flat (romWidths : List Nat) (layout : RomLayout)
    (romTraces : List (List (CircuitTrace F))) :
    extractWidthROMSharded romWidths layout romTraces =
      extractWidthROM (ShardFlat.inputs romWidths romTraces) layout romTraces.flatten := by
  simp only [extractWidthROMSharded, extractWidthROM, ShardFlat.zipWith_inputs,
    List.flatten_flatten, List.map_zipWith, List.flatMap_def]

/-! ## Slices of a sharded system -/

/-- Split `LoweredSystemSatisfiedSharded` into its function, fixed-table and ROM slices. -/
private theorem satisfiedSharded_slices {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (List (CircuitTrace F))}
    (hsat : LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces) :
    let R := fun (c : CompiledCircuit F) (trs : List (CircuitTrace F)) =>
      ∀ tr ∈ trs, CircuitAirSatisfied c tr
    let fnCs := (lowerPlanFunctionsOrdered callableId plan).map
      (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map
      (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := fnShardsOf callableId plan traces
    let tblTrs := tblShardsOf callableId plan fixedMaps logBlowup traces
    let romTrs := romShardsOf callableId plan fixedMaps logBlowup traces
    List.Forall₂ R fnCs fnTrs ∧
    List.Forall₂ R tblCs tblTrs ∧
    List.Forall₂ R romCs romTrs ∧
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
    rw [lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout, List.map_append, List.map_append]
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

/-! ## Ledger supports over flattened slices -/

/-- Every nonzero entry of the ledger of fixed-table circuits, each paired with one trace,
lies in the encoded map claims. -/
theorem fixedTables_ledger_support_of_mem {source : Circuit.System F}
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (logBlowup extDegree : Nat) :
    ∀ (inps : List (CircuitInput F)) (trs : List (CircuitTrace F)),
      (∀ inp ∈ inps, inp ∈ lowerFixedTables (F := F) fixedMaps logBlowup) →
      List.Forall₂ CircuitAirSatisfied (inps.map (compileRetune logBlowup extDegree)) trs →
      FixedTablesValid source callableId inps trs →
      ∀ t, (List.zipWith circuitLedger (inps.map (compileRetune logBlowup extDegree))
        trs).sum t ≠ 0 →
        t ∈ source.mapClaims.map (encode callableId) := by
  intro inps trs hinps hsat' hval'
  induction inps generalizing trs with
  | nil =>
      cases trs with
      | nil => intro t ht; simp at ht
      | cons _ _ => cases hsat'
  | cons inp rest ih =>
      cases trs with
      | nil => cases hsat'
      | cons tr trs' =>
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Finsupp.add_apply]
          have ⟨hsatH, hsatT⟩ := List.forall₂_cons.mp hsat'
          have ⟨hvalH, hvalT⟩ := List.forall₂_cons.mp hval'
          intro t ht
          by_cases hhead : circuitLedger (compileRetune logBlowup extDegree inp) tr t = 0
          · rw [hhead, zero_add] at ht
            exact ih trs' (fun x hx => hinps x (List.mem_cons_of_mem _ hx)) hsatT hvalT t ht
          · by_cases hempty : inp.preprocessed.height = 0
            · have hz := lowerFixedTables_empty_ledger_zero fixedMaps logBlowup extDegree
                (hinps inp List.mem_cons_self) hempty tr hsatH
              rw [hz] at hhead
              exact absurd rfl hhead
            · have hpos : 0 < inp.preprocessed.height := Nat.pos_of_ne_zero hempty
              rw [circuitLedger_retune_compile_eq] at hhead
              simp only [Tiling.System.ledger_list_sum, List.map_map] at hhead
              obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hhead
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
              simp only [Function.comp_apply, Tiling.System.ledger_list_sum,
                List.map_map] at hne
              obtain ⟨v', hv', hne'⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv'
              simp only [Function.comp_apply, airLookupLedger, Finsupp.single_apply] at hne'
              split at hne'
              · rename_i heq
                subst heq
                exact hvalH hpos r (List.mem_range.mp hr) l hl
              · exact absurd rfl hne'

/-- Every nonzero entry of the ledger of ROM circuits of widths `ws`, each paired with one
trace, is an encoded entry of the ROM extracted from those traces or a `MEMSEG` tuple. -/
theorem romCircuits_ledger_support (segmented : Bool) (romLayout : RomLayout)
    (logBlowup extDegree : Nat) :
    ∀ (ws : List Nat) (trs : List (CircuitTrace F)),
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

/-- Every entry of the ROM extracted from ROM circuits of widths `ws` has fewer than `bound`
words when every width is below `bound`. -/
theorem extractWidthROM_entry_width {bound : Nat} (segmented : Bool) (romLayout : RomLayout)
    (logBlowup extDegree : Nat) (ws : List Nat) (trs : List (CircuitTrace F))
    (hR : List.Forall₂ CircuitAirSatisfied
      ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map
        (compileRetune logBlowup extDegree)) trs)
    (hws : ∀ w ∈ ws, w < bound) :
    ∀ e ∈ (Erasure.rawROM (extractWidthROM ws romLayout trs)).entries,
      e.2.words.length < bound := by
  intro e he
  simp only [Erasure.rawROM, extractWidthROM, List.mem_map, List.mem_flatten] at he
  obtain ⟨⟨addr, vs⟩, ⟨xs, hxs, hmem⟩, rfl⟩ := he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxs
  have hlenR : trs.length = ws.length := by
    have := hR.length_eq
    rw [lowerRomCircuitsWithLayout_eq] at this
    simp at this
    exact this.symm
  have hiLt : i < ws.length := by simp [List.length_zipWith, hlenR] at hi; exact hi
  rw [List.getElem_zipWith] at hmem
  have hlenWs : vs.length = ws[i] := klaneRomEntries_payload_length _ _ _ hmem
  simpa [Erasure.pack_words, hlenWs] using hws ws[i] (List.getElem_mem hiLt)

/-! ## The memo check from balanced function rows -/

/-- **The memo check from balanced function rows.** Let `fnRows` be function rows that hold,
with fewer than `bound - 1` pushes in total, and let `tblLed` and `romLed` be ledgers whose
nonzero entries are encoded map claims, respectively encoded entries of `rom` or `MEMSEG`
tuples. If the trimmed sum of the row ledgers, `tblLed`, `romLed`, the root claim and a
`MEMSEG`-supported boundary ledger vanishes, then weighted rows, at most one per function row,
pass `plan.checkMemo (Erasure.rawROM rom) root`. -/
theorem checkMemo_of_fnRows_balanced
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (activated : plan.WellFormedActivation) (names : (circuitNames plan).Nodup)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F))
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true)
    (rom : WidthROM F)
    (hctx : source.checkContext (Erasure.rawROM rom) root = .ok ())
    (fnRows : List (FnRow F plan))
    (hfnHolds : ∀ row ∈ fnRows, row.Holds callableId)
    (hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound)
    (tblLed romLed : Ledger F)
    (htblSupp : ∀ t, tblLed t ≠ 0 → t ∈ source.mapClaims.map (encode callableId))
    (hromSupp : ∀ t, romLed t ≠ 0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨
      t.head? = some (memsegTag : F))
    (hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound)
    (hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum + tblLed + romLed +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0) :
    ∃ wrows : List (WeightedRow F),
      wrows.length ≤ fnRows.length ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  classical
  have hshapedP : Shaped source (allChips plan) callableId root bound := Shaped.of_check hshaped
  have hbalAt : ∀ k : List F,
      (fnRows.map fun row => row.recvVal callableId k + (row.pushVals callableId k).sum).sum +
        Finsupp.mapDomain trimZeros tblLed k +
        Finsupp.mapDomain trimZeros romLed k +
        (if trimZeros (encode callableId root) = k then 1 else 0) +
        Finsupp.mapDomain trimZeros boundaryLedger k = 0 := by
    intro k
    have h := congrArg (fun L : Ledger F => L k) hbal
    simp only [Finsupp.mapDomain_add, Aiur.Tiling.Grouped.mapDomain_list_sum, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply, Tiling.System.ledger_list_sum, List.map_map,
      Function.comp_def, Finsupp.mapDomain_single, Finsupp.single_apply,
      eq_comm (a := k), FnRow.trim_ledger_apply] at h
    exact h
  have hcallNe0 : (Aiur.Tiling.Bridge.CALL : F) ≠ 0 := by simp [Aiur.Tiling.Bridge.CALL]
  have hromNe0 : (Aiur.Tiling.Bridge.ROM : F) ≠ 0 := by
    intro h; have := small Aiur.Tiling.Bridge.ROM (by simp [Aiur.Tiling.Bridge.ROM]; omega) h
    simp [Aiur.Tiling.Bridge.ROM] at this
  have hmemNe0 : (memsegTag : F) ≠ 0 := by
    intro h; have := small memsegTag htags h; simp [memsegTag] at this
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
  have hcallMem : ∀ (m : Message F) (u : List F), u.head? = some (memsegTag : F) →
      trimZeros (encode callableId m) ≠ trimZeros u := by
    intro m u hu heq
    have hh := trimZeros_head heq (by simp [encode]) hcallNe0
    rw [hu, Option.some.injEq] at hh
    exact hcallNeMem hh.symm
  have hromMem : ∀ (e : F × WireValue F) (u : List F), u.head? = some (memsegTag : F) →
      trimZeros (encodeRom e) ≠ trimZeros u := by
    intro e u hu heq
    have hh := trimZeros_head heq (by simp [encodeRom]) hromNe0
    rw [hu, Option.some.injEq] at hh
    exact hromNeMem hh.symm
  have hmemValid : ∀ row ∈ fnRows, ∀ c a, row.activeChipAssign = some (c, a) →
      ∀ m ∈ (Activation.compile c).memory, MemoryLookup.Valid (Erasure.rawROM rom) a m := by
    intro row hrow c a hact m hm henab
    set x := (m.address.denote a, m.value.map (Circuit.ArithExpr.denote a))
    set k := trimZeros (encodeRom x)
    have hbal := hbalAt k
    -- Every `recvVal` is 0 on a ROM tuple (because every receive has head `CALL ≠ ROM`)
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
      exact hromMem x u (boundaryOk u hu) heq.symm
    have hroot0 : trimZeros (encode callableId root) ≠ k := hcallRom root x
    simp only [hfnSum, htbl0, hbnd0, hroot0, ↓reduceIte, add_zero] at hbal
    have hpushNe : (fnRows.flatMap fun r' => r'.pushVals callableId k).sum ≠ 0 := by
      apply Aiur.Tiling.Bridge.zero_one_sum small
      · intro v hv
        obtain ⟨r', hr', hv'⟩ := List.mem_flatMap.mp hv
        exact FnRow.pushVals_bits callableId idOk enablesOk (hfnHolds r' hr') k v hv'
      · exact List.mem_flatMap.mpr ⟨row, hrow,
          FnRow.one_mem_pushVals_of_memory callableId idOk (hfnHolds row hrow) hact hm henab⟩
      · rw [List.length_flatMap]
        have hlenEq : (fnRows.map fun r' => (r'.pushVals callableId k).length).sum =
            (fnRows.map FnRow.pushCount).sum := by
          congr 1; apply List.map_congr_left; intro r' _; exact FnRow.pushVals_length callableId k r'
        omega
    have hromNe : Finsupp.mapDomain trimZeros romLed k ≠ 0 := by
      intro h0; rw [h0, add_zero] at hbal; exact hpushNe hbal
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
  have hprovider : ∀ {q : Message F}, ¬ source.MapClaim q →
      (q = root ∨ ∃ row ∈ fnRows, ∃ c a, row.activeChipAssign = some (c, a) ∧
        q ∈ (Activation.compile c).requirements a) →
      ∃ row ∈ fnRows, ∃ c a, row.isActive = true ∧ row.activeChipAssign = some (c, a) ∧
        (Activation.compile c).conclusion a = q := by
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
      rcases hreq with rfl | ⟨row, hrow, c, a, hact, hq⟩
      · simp [Aiur.Tiling.Bridge.channels]
      · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
        simp only [Aiur.Tiling.Bridge.channels, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_singleton]
        exact Or.inl (Or.inl (Or.inr ⟨c, hchipOfAct hact, s, hs, rfl⟩))
    have hchipShape : ∀ c ∈ allChips plan, c.name = q.channel →
        Erasure.messageShape q = Erasure.signature c := by
      intro c hc hname
      rcases hreq with rfl | ⟨row, hrow, c0, a0, hact0, hq⟩
      · exact hshapedP.rootChip c hc hname
      · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
        rw [Aiur.Tiling.Bridge.message_shape]
        exact hshapedP.calls c0 (hchipOfAct hact0) s hs c hc hname
    have hmapShape : ∀ mc ∈ source.mapClaims, mc.channel = q.channel →
        Erasure.messageShape mc = Erasure.messageShape q := by
      intro mc hmc hname
      rcases hreq with rfl | ⟨row, hrow, c0, a0, hact0, hq⟩
      · exact hshapedP.rootMaps mc hmc hname
      · obtain ⟨s, hs, rfl, _⟩ := Aiur.Tiling.Bridge.requirement_send hq
        rw [Aiur.Tiling.Bridge.message_shape]
        exact hshapedP.maps c0 (hchipOfAct hact0) s hs mc hmc hname
    have hidEq : ∀ x ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root,
        ∀ y ∈ Aiur.Tiling.Bridge.channels source (allChips plan) root,
        (callableId x : F) = (callableId y : F) → x = y := fun x hx y hy h =>
      hshapedP.ids x hx y hy (small.inj (hshapedP.idBound x hx) (hshapedP.idBound y hy) h)
    set k := trimZeros (encode callableId q)
    have hbal := hbalAt k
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
      exact hcallMem q u (boundaryOk u hu) eu.symm
    rw [htbl0, hrom0, hbnd0, add_zero, add_zero, add_zero] at hbal
    have hsplit :
        (fnRows.map fun r' => r'.recvVal callableId k + (r'.pushVals callableId k).sum).sum =
        (fnRows.map fun r' => r'.recvVal callableId k).sum +
          (fnRows.map fun r' => (r'.pushVals callableId k).sum).sum := by
      rw [← List.sum_map_add]
    rw [hsplit] at hbal
    have hySum : ((fnRows.flatMap fun r' => r'.pushVals callableId k) ++
        [if trimZeros (encode callableId root) = k then (1 : F) else 0]).sum ≠ 0 := by
      apply Aiur.Tiling.Bridge.zero_one_sum small
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨r', hr', hv'⟩ := List.mem_flatMap.mp hv
          exact FnRow.pushVals_bits callableId idOk enablesOk (hfnHolds r' hr') k v hv'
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
      rw [h0, zero_add] at hbal
      linear_combination hbal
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
    obtain ⟨c, a, hact, _, hon, _⟩ := FnRow.activeChipAssign_spec callableId (hfnHolds row hmem) hisAct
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

/-! ## The sharded headline bridge -/

/-- **Sharded row-to-memo bridge.** For a lowered system of `lowerFullSystem` whose traces,
several per circuit, satisfy `LoweredSystemSatisfiedSharded`, with `SmallCast F bound`
(`16 < bound`), a sharded lookup budget below `bound`, static `Shaped` and `checkContext`,
there are weighted rows, at most one per function-circuit row over all shards, that pass
`plan.checkMemo` against the ROM read off the ROM traces of every shard. -/
theorem lowerFullSystem_satisfied_implies_checkMemo_sharded
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (activated : plan.WellFormedActivation) (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (List (CircuitTrace F)))
    (hsat : LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hbudget : shardedBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree
        romLayout)
      traces < bound)
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true)
    (hctx : source.checkContext
      (Erasure.rawROM (extractWidthROMSharded romWidths romLayout
        (romShardsOf callableId plan fixedMaps logBlowup traces))) root = .ok ()) :
    ∃ wrows : List (WeightedRow F),
      wrows.length ≤ shardedRows (fnShardsOf callableId plan traces) ∧
      plan.checkMemo
        (Erasure.rawROM (extractWidthROMSharded romWidths romLayout
          (romShardsOf callableId plan fixedMaps logBlowup traces)))
        root wrows = .ok () := by
  classical
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, hbudFn⟩ := satisfiedSharded_slices hsat
  set fnIn := lowerPlanFunctionsOrdered callableId plan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set cr := compileRetune (F := F) logBlowup extDegree
  set fnT := fnShardsOf callableId plan traces
  set tblT := tblShardsOf callableId plan fixedMaps logBlowup traces
  set romT := romShardsOf callableId plan fixedMaps logBlowup traces
  set ws := ShardFlat.inputs romWidths romT
  rw [extractWidthROMSharded_eq_flat] at hctx ⊢
  set rom := extractWidthROM ws romLayout romT.flatten
  have hFnFlat : List.Forall₂ CircuitAirSatisfied ((ShardFlat.inputs fnIn fnT).map cr)
      fnT.flatten := by
    rw [ShardFlat.inputs_map]
    exact ShardFlat.forall₂_inputs hFnAir
  obtain ⟨fnRows, hfnLen, hfnHolds, hfnLed, hfnPush⟩ :=
    FnRow.extract_fnRows callableId plan logBlowup extDegree (ShardFlat.inputs fnIn fnT)
      fnT.flatten (fun _ h => ShardFlat.mem_of_mem_inputs h) hFnFlat
  rw [ShardFlat.inputs_map, ShardFlat.sum_zipWith_inputs] at hfnLed hfnPush
  have hromCs : ShardFlat.inputs
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT =
      (lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr := by
    rw [lowerRomCircuitsWithLayout_eq, lowerRomCircuitsWithLayout_eq, List.map_map,
      List.map_map, ← ShardFlat.inputs_map]
  have hRomFlat : List.Forall₂ CircuitAirSatisfied
      ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr) romT.flatten := by
    rw [← hromCs]
    exact ShardFlat.forall₂_inputs hRomAir
  have hromLedEq : (List.zipWith shardedLedger
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT).sum =
      (List.zipWith circuitLedger
        ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr)
        romT.flatten).sum := by
    rw [← hromCs, ShardFlat.sum_zipWith_inputs]
    rfl
  have htblLedEq : (List.zipWith shardedLedger (tblIn.map cr) tblT).sum =
      (List.zipWith circuitLedger ((ShardFlat.inputs tblIn tblT).map cr) tblT.flatten).sum := by
    rw [ShardFlat.inputs_map, ShardFlat.sum_zipWith_inputs]
    rfl
  have htblSupp : ∀ t, (List.zipWith shardedLedger (tblIn.map cr) tblT).sum t ≠ 0 →
      t ∈ source.mapClaims.map (encode callableId) := by
    rw [htblLedEq]
    refine fixedTables_ledger_support_of_mem callableId fixedMaps logBlowup extDegree _ _
      (fun _ h => ShardFlat.mem_of_mem_inputs h) ?_ ?_
    · rw [ShardFlat.inputs_map]
      exact ShardFlat.forall₂_inputs hTblAir
    · have hv : List.Forall₂ (fun (inp : CircuitInput F) (trs : List (CircuitTrace F)) =>
          ∀ tr ∈ trs, 0 < inp.preprocessed.height →
            ∀ r < tr.height, ∀ l ∈ inp.lookups,
              l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId))
          tblIn tblT := hsat.fixedValid
      exact ShardFlat.forall₂_inputs hv
  have hromSupp : ∀ t, (List.zipWith shardedLedger
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT).sum t ≠
        0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨
      t.head? = some (memsegTag : F) := by
    rw [hromLedEq]
    exact romCircuits_ledger_support segmented romLayout logBlowup extDegree ws _ hRomFlat
  have hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound :=
    extractWidthROM_entry_width segmented romLayout logBlowup extDegree ws _ hRomFlat
      (fun w hw => hromWidths w (ShardFlat.mem_of_mem_inputs hw))
  have hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound := by
    have h1 : (fnRows.map FnRow.pushCount).sum + 1 ≤ shardedBudget (fnIn.map cr) fnT := by
      unfold shardedBudget
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ hfnPush
    omega
  have hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum +
        (List.zipWith shardedLedger (tblIn.map cr) tblT).sum +
        (List.zipWith shardedLedger
          ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr)
          romT).sum +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0 := by
    have h := hsat.logupBalanced
    rw [hledSplit] at h
    rw [hfnLed]
    exact h
  obtain ⟨wrows, hlen, hmemo⟩ := checkMemo_of_fnRows_balanced callableId idOk plan activated
    names root boundaryLedger hsat.enablesOk hsat.boundaryOk small htags hmemWidth hshaped
    rom hctx fnRows hfnHolds hpushLenBound _ _ htblSupp hromSupp hromEntryWidth hbal
  refine ⟨wrows, ?_, hmemo⟩
  rw [← totalRows_flatten, ← hfnLen]
  exact hlen

/-! ## Vectorized sharded headline bridge -/

private theorem vecSatisfiedSharded_slices {source : Circuit.System F}
    {id : String → Except String Nat}
    {callableId : String → Nat} {vplan : Vectorize.VectorizedPlan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {root : Circuit.Message F} {boundaryLedger : Ledger F}
    {traces : List (List (CircuitTrace F))}
    (hsat : LoweredVectorizedSystemSatisfiedSharded callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces) :
    let R := fun (c : CompiledCircuit F) (trs : List (CircuitTrace F)) =>
      ∀ tr ∈ trs, CircuitAirSatisfied c tr
    let fnCs := (Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).map
      (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map
      (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := vecFnShardsOf callableId vplan traces
    let tblTrs := vecTblShardsOf callableId vplan fixedMaps logBlowup traces
    let romTrs := vecRomShardsOf callableId vplan fixedMaps logBlowup traces
    List.Forall₂ R fnCs fnTrs ∧
    List.Forall₂ R tblCs tblTrs ∧
    List.Forall₂ R romCs romTrs ∧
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

/-- Extract physical `VecPhysRow`s from a flattened list of `(inp, trace)` pairs belonging to
`lowerVectorizedPlanFunctionsOrdered callableId vplan`, tracking exact weighted logical row count
`∑ tr.height * vplan.lanesOf inp.name`, unpacked `FnRow` ledgers, and push-count budget. -/
private theorem extract_vecPhysRows_sharded {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (activated : vplan.base.WellFormedActivation)
    (names : (circuitNames vplan.base).Nodup) (logBlowup extDegree : Nat) :
    ∀ (inps : List (CircuitInput F)) (trs : List (CircuitTrace F)),
      (∀ inp ∈ inps, inp ∈ Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan) →
      List.Forall₂ CircuitAirSatisfied (inps.map (compileRetune logBlowup extDegree)) trs →
      ∃ physRows : List (VecPhysRow F vplan),
        let fnRows := physRows.flatMap VecPhysRow.unpack
        fnRows.length =
          (List.zipWith (fun inp tr => tr.height * vplan.lanesOf inp.name) inps trs).sum ∧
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
        extract_vecPhysRows_sharded callableId vplan hvalid activated names logBlowup extDegree
          inps trs (fun x hx => hinps x (List.mem_cons_of_mem _ hx)) hsatT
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
        | cons _ as ih => simp [Nat.succ_mul, Nat.add_comm]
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
          have hnm : (Vectorize.lowerVectorizedChip callableId (Activation.compile e.orig)
              e.orig.numVars e.lanes).name = e.orig.name := by
            unfold Vectorize.lowerVectorizedChip
            split_ifs <;> rfl
          rw [hnm, hlanesE]
          have hlenMap : ((List.range tr.height).map fun r =>
              ((List.range e.lanes).map fun j =>
                FnRow.single (plan := vplan.base) e.orig hc
                  (vecLaneAssign e.orig e.lanes (tr.mainRow r) j)).length).sum =
              tr.height * e.lanes := by
            simpa only [List.length_map, List.length_range] using
              hsumConst (List.range tr.height) e.lanes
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
              (Vectorize.lowerVectorizedChip callableId (Activation.compile e.orig)
                e.orig.numVars e.lanes).lookups.length := by
            rw [Vectorize.lowerVectorizedChip_lookups_length callableId (Activation.compile e.orig)
              e.orig.numVars (by omega)]
            have hs : (Activation.compile e.orig).sends.length = e.orig.sends.length := by
              simp [Activation.compile]
            have hm : (Activation.compile e.orig).memory.length = e.orig.memory.length := by
              simp [Activation.compile]
            rw [hs, hm]
            exact Nat.mul_le_mul_left e.lanes (by omega)
          have hmul := Nat.mul_le_mul_left tr.height hle1
          rw [hherePush]
          omega

/-- **Sharded vectorized row-to-memo bridge.** From `LoweredVectorizedSystemSatisfiedSharded`
over `Vectorize.lowerVectorizedFullSystem`, extracts weighted rows `wrows` passing
`vplan.base.checkMemo` against the sharded ROM with `wrows.length ≤ shardedWeightedRows`. -/
theorem lowerVectorizedFullSystem_satisfied_implies_checkMemo_sharded
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : Vectorize.VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation) (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (List (CircuitTrace F)))
    (hsat : LoweredVectorizedSystemSatisfiedSharded callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout root boundaryLedger traces)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hbudget : shardedBudget
      (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
        segmented extDegree romLayout)
      traces < bound)
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips vplan.base) callableId root bound = true)
    (hctx : source.checkContext
      (Erasure.rawROM (extractWidthROMSharded romWidths romLayout
        (vecRomShardsOf callableId vplan fixedMaps logBlowup traces))) root = .ok ()) :
    ∃ wrows : List (WeightedRow F),
      wrows.length ≤ shardedWeightedRows callableId vplan traces ∧
      vplan.base.checkMemo
        (Erasure.rawROM (extractWidthROMSharded romWidths romLayout
          (vecRomShardsOf callableId vplan fixedMaps logBlowup traces)))
        root wrows = .ok () := by
  classical
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, hbudFn⟩ := vecSatisfiedSharded_slices hsat
  set fnIn := Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set cr := compileRetune (F := F) logBlowup extDegree
  set fnT := vecFnShardsOf callableId vplan traces
  set tblT := vecTblShardsOf callableId vplan fixedMaps logBlowup traces
  set romT := vecRomShardsOf callableId vplan fixedMaps logBlowup traces
  set ws := ShardFlat.inputs romWidths romT
  rw [extractWidthROMSharded_eq_flat] at hctx ⊢
  set rom := extractWidthROM ws romLayout romT.flatten
  have hFnFlat : List.Forall₂ CircuitAirSatisfied ((ShardFlat.inputs fnIn fnT).map cr)
      fnT.flatten := by
    rw [ShardFlat.inputs_map]
    exact ShardFlat.forall₂_inputs hFnAir
  obtain ⟨physRows, hfnLen, hfnHolds, hfnLed, hfnPush⟩ :=
    extract_vecPhysRows_sharded callableId vplan hvalid activated names logBlowup extDegree
      (ShardFlat.inputs fnIn fnT) fnT.flatten (fun _ h => ShardFlat.mem_of_mem_inputs h) hFnFlat
  set fnRows := physRows.flatMap VecPhysRow.unpack
  rw [ShardFlat.inputs_map, ShardFlat.sum_zipWith_inputs] at hfnLed hfnPush
  rw [ShardFlat.sum_zipWith_inputs] at hfnLen
  have hromCs : ShardFlat.inputs
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT =
      (lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr := by
    rw [lowerRomCircuitsWithLayout_eq, lowerRomCircuitsWithLayout_eq, List.map_map,
      List.map_map, ← ShardFlat.inputs_map]
  have hRomFlat : List.Forall₂ CircuitAirSatisfied
      ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr) romT.flatten := by
    rw [← hromCs]
    exact ShardFlat.forall₂_inputs hRomAir
  have hromLedEq : (List.zipWith shardedLedger
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT).sum =
      (List.zipWith circuitLedger
        ((lowerRomCircuitsWithLayout (F := F) ws segmented romLayout).map cr)
        romT.flatten).sum := by
    rw [← hromCs, ShardFlat.sum_zipWith_inputs]
    rfl
  have htblLedEq : (List.zipWith shardedLedger (tblIn.map cr) tblT).sum =
      (List.zipWith circuitLedger ((ShardFlat.inputs tblIn tblT).map cr) tblT.flatten).sum := by
    rw [ShardFlat.inputs_map, ShardFlat.sum_zipWith_inputs]
    rfl
  have htblSupp : ∀ t, (List.zipWith shardedLedger (tblIn.map cr) tblT).sum t ≠ 0 →
      t ∈ source.mapClaims.map (encode callableId) := by
    rw [htblLedEq]
    refine fixedTables_ledger_support_of_mem callableId fixedMaps logBlowup extDegree _ _
      (fun _ h => ShardFlat.mem_of_mem_inputs h) ?_ ?_
    · rw [ShardFlat.inputs_map]
      exact ShardFlat.forall₂_inputs hTblAir
    · have hv : List.Forall₂ (fun (inp : CircuitInput F) (trs : List (CircuitTrace F)) =>
          ∀ tr ∈ trs, 0 < inp.preprocessed.height →
            ∀ r < tr.height, ∀ l ∈ inp.lookups,
              l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId))
          tblIn tblT := hsat.fixedValid
      exact ShardFlat.forall₂_inputs hv
  have hromSupp : ∀ t, (List.zipWith shardedLedger
      ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr) romT).sum t ≠
        0 →
      (∃ e ∈ (Erasure.rawROM rom).entries, t = encodeRom e) ∨
      t.head? = some (memsegTag : F) := by
    rw [hromLedEq]
    exact romCircuits_ledger_support segmented romLayout logBlowup extDegree ws _ hRomFlat
  have hromEntryWidth : ∀ e ∈ (Erasure.rawROM rom).entries, e.2.words.length < bound :=
    extractWidthROM_entry_width segmented romLayout logBlowup extDegree ws _ hRomFlat
      (fun w hw => hromWidths w (ShardFlat.mem_of_mem_inputs hw))
  have hpushLenBound : (fnRows.map FnRow.pushCount).sum + 1 < bound := by
    have h1 : (fnRows.map FnRow.pushCount).sum + 1 ≤ shardedBudget (fnIn.map cr) fnT := by
      unfold shardedBudget
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ hfnPush
    omega
  have hbal : Finsupp.mapDomain trimZeros
      ((fnRows.map (FnRow.ledger callableId)).sum +
        (List.zipWith shardedLedger (tblIn.map cr) tblT).sum +
        (List.zipWith shardedLedger
          ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map cr)
          romT).sum +
        Finsupp.single (encode callableId root) 1 + boundaryLedger) = 0 := by
    have h := hsat.logupBalanced
    rw [hledSplit] at h
    rw [hfnLed]
    exact h
  obtain ⟨wrows, hlen, hmemo⟩ := checkMemo_of_fnRows_balanced callableId idOk vplan.base activated
    names root boundaryLedger hsat.enablesOk hsat.boundaryOk small htags hmemWidth hshaped
    rom hctx fnRows hfnHolds hpushLenBound _ _ htblSupp hromSupp hromEntryWidth hbal
  refine ⟨wrows, ?_, hmemo⟩
  exact hlen.trans (Nat.le_of_eq hfnLen)

end Ix.Cert.IxVMBridge

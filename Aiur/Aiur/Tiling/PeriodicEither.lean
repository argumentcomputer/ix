import Aiur.Tiling.PeriodicMixed
import Aiur.Tiling.BridgeEither

/-!
# The memo checker of periodic stages, with either enable checker

`narrow_checkMemo_compact` (`PeriodicCompact.lean`) and `mixed_checkMemo`
(`PeriodicMixed.lean`) take `checkEnables bound c = true` for every single chip
of the plan. `narrow_checkMemo_compact_either` and `mixed_checkMemo_either` take
the per-chip disjunction `checkEnables bound c = true ∨ checkChipEnables c = true`
and conclude the same: the two originals are their instances at `Or.inl`.

The enables enter in two places: the rows of the narrow instances, through
`Bridge.WideEither` in place of `Bridge.Wide`, and (mixed stage only) the rows of
the wide units, through `boolean_of_lower_either` in place of
`boolean_of_lower`. Everything else is the proof of the original.
-/

namespace Aiur.Tiling.Periodic

open Aiur.Scalar.Circuit (ArithExpr Var Satisfies)

variable {F : Type} [Field F] [DecidableEq F]

open Aiur.Circuit
open Aiur.Optimized
open Bridge
open Sharded

/-- **Memo-checker soundness for periodic shards and compact tables, either enable checker:**
`narrow_checkMemo_compact` with each single chip's enables certified by `checkEnables` or by
`checkChipEnables`. -/
theorem narrow_checkMemo_compact_either {system : Circuit.System F} {cfg : Depth.Config}
    {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg system) id) (activated : plan.WellFormedActivation)
    {root : Circuit.Message F}
    -- the sharded layout
    (idOf : String → Nat) {S : Sharded F} (ok : S.check = true)
    {units : List (Chip F × Option (Unroll F))} (chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles)
    (unrolled : ∀ u ∈ units, unitOk idOf u = true)
    {wide : List (Circuit F)} {groups : List (List (List Nat))}
    (circuits : S.system.circuits = List.zipWith Circuit.mergeBy wide groups)
    (wideEq : wide = units.map (unitCircuit idOf))
    (lenG : groups.length = wide.length)
    (merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true)
    -- the compact tables
    {ν : F → Nat} {tables : List (Compact F)} (tablesOk : checkTables S ν tables = true)
    (mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
      q.tag :: q.sub :: q.payload ∈ (Depth.system cfg system).mapClaims.map (encode idOf))
    (capacity : capacityRowsU units S.system ≤ 2 ^ 39)
    {bound : Nat} (small : SmallCast F bound) (tags : 3 < bound)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound) (labels : copyKey S.labelTotal < bound)
    (shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound)
    (lookups : capacityLookupsU units S.system < bound) (ids : S.system.instances ≤ bound)
    (parts : (S.system.enumerate S.system.lookupCount).length + 1 +
      (tables.map (·.parts.length)).sum < bound)
    (shaped : Shaped.check (Depth.system cfg system) plan.singles idOf root bound = true)
    (context : (Depth.system cfg system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ())
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true)
    (enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true)
    -- the traces
    {H : Nat → Nat} {main : Nat → Nat → Nat → F} {HT : Nat → Nat} {mainT : Nat → Nat → Nat → F}
    (tall : ∀ k < S.shards.length, ((S.layout k).shadow S.width).places.length ≤ H k)
    (tallT : ∀ t T, tables[t]? = some T → T.rows ≤ HT t)
    (rows : ∀ k < S.shards.length, ∀ p < H k,
      Scalar.Circuit.Satisfies (S.circuit k).constraints (S.assign k (main k) p))
    (balanced : Finsupp.mapDomain trimZeros (S.ledger H main + compactLedger S tables HT mainT +
      S.padded2 (Part.request S.width (encode idOf root))) = 0) :
    (compactRom S tables mainT).Valid ∧
      ∃ weighted : List (WeightedRow F), weighted.length ≤ 2 ^ 39 ∧
        plan.checkMemo (Erasure.rawROM (compactRom S tables mainT)) root weighted = .ok () := by
  set rom : WidthROM F := compactRom S tables mainT
  obtain ⟨each, keysNd, _⟩ := checkTables_parts tablesOk
  obtain ⟨_, _, _, nodup, mods⟩ := check_parts ok
  have keyed := (check_parts ok).1
  have valid' := S.system.valid_of_checkKeyed keyed
  have sep : S.Separated bound :=
    ⟨small, by simpa [Sharded.system] using valid'.width.1, fun e he => ⟨codesBound e he, mods e he⟩, nodup, labels⟩
  have W4 : 4 ≤ S.width := sep.width
  have valid : rom.Valid := compactRom_valid tablesOk W4 mainT
  have context' : (Depth.system cfg system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨formed, pub, _, wf⟩ := System.checkContext_iff.mp context
    exact System.checkContext_iff.mpr ⟨formed, pub, Erasure.rawROM_valid valid, wf⟩
  have romPacked : ∀ e ∈ (Erasure.rawROM rom).entries,
      e.2.type = .tuple (List.replicate e.2.words.length .field) := by
    intro e he
    simp only [Erasure.rawROM, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    simp [Erasure.pack]
  set request := Part.request S.width (encode idOf root)
  have reqFacts : request.Request S.system (encode idOf root) := Part.Request.of_check req
  set XT := compactParts S tables mainT
  have facts : ∀ x ∈ XT, x.recv = true ∧ S.checkRequest2 x = true ∧ x.Formed S.system.width ∧
      x.RowsIn S.system.roleOf S.system.arityAt ∧
      (x.chunks = [] → S.system.arityAt (x.tag, x.sub) = some x.payload.length) ∧
      (x.chunks ≠ [] → (x.tag, x.sub) ∉ S.system.receivers) := by
    intro x hx
    obtain ⟨T, t, i, hi, hT, rfl⟩ := mem_compactParts hx
    rw [Compact.traceParts_getElem (S := S) (mainT t) hi]
    exact CPart.trace_facts ((Compact.check_parts (each T (List.mem_of_getElem? hT)).1).2.2 _
      (List.getElem_mem hi)) W4
  have tablesCheck : ∀ T ∈ tables, T.check S = true := fun T hT => (each T hT).1
  set ext := S.padded2 request + compactLedger S tables HT mainT
  have balanced' : Finsupp.mapDomain trimZeros (S.ledger H main + ext) = 0 := by
    rw [← balanced, add_assoc]
    congr 2
    exact add_comm _ _
  have extShape : ∀ t, ext t ≠ 0 → S.MsgShape t := by
    intro t h
    simp only [ext, Finsupp.add_apply] at h
    by_cases h0 : S.padded2 request t = 0
    · rw [h0, zero_add] at h
      exact compactLedger_shape tablesCheck mainT t h
    · exact padded2_shape req2 t h0
  have extParts : Finsupp.mapDomain S.proj2 ext = ((request :: XT).map Part.narrow).sum := by
    simp only [ext, Finsupp.mapDomain_add, List.map_cons, List.sum_cons]
    rw [padded2_proj sep reqFacts.arity reqFacts.rowsIn req2, compactLedger_proj sep tablesCheck tallT]
  have pw : (request :: XT).Pairwise Clash := by
    refine List.pairwise_cons.mpr ⟨fun y _ r _ => ?_, pairwise_compactParts keysNd⟩
    rw [reqFacts.send] at r
    cases r
  obtain ⟨holds, wideBalanced⟩ := S.sound ok small codesBound labels shadowBound ids (request :: XT)
    (by simp only [List.length_cons, XT, length_compactParts]; omega) tall rows extShape extParts
    (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨reqFacts.formed, reqFacts.rowsIn⟩
      · exact ⟨(facts x hx).2.2.1, (facts x hx).2.2.2.1⟩)
    (by
      intro x hx hr hc
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [reqFacts.send] at hr; cases hr
      · exact (facts x hx).2.2.2.2.2 hc)
    (unique_of_pairwise pw) balanced'
  let sys' : System F := { S.system with circuits := wide }
  have lenC : S.system.circuits.length = wide.length := by
    rw [circuits, List.length_zipWith, lenG, Nat.min_self]
  have circuitAt : ∀ f (hw : f < wide.length), S.system.circuits[f]? =
      some (wide[f].mergeBy (groups[f]'(by omega))) := by
    intro f hw
    rw [circuits, List.getElem?_zipWith, List.getElem?_eq_getElem hw,
      List.getElem?_eq_getElem (show f < groups.length by omega)]
  have ledgerEq : S.system.wideLedger (S.system.wideRow (S.mainV main)) =
      sys'.wideLedger (sys'.wideRow (S.mainV main)) := by
    simp only [System.wideLedger, sys', lenC]
    congr 1
    apply List.map_congr_left
    intro f hf
    have hw : f < wide.length := List.mem_range.mp hf
    congr 1
    apply List.map_congr_left
    intro i _
    rw [circuitAt f hw, List.getElem?_eq_getElem hw]
    simp only [Option.map_some, Option.getD_some]
    exact rowLedger_mergeBy (merged f hw (by omega)) _
  rw [ledgerEq] at wideBalanced
  have wideEq' : wide = units.map (unitCircuit idOf) ++ ([] : List (List F)).map tableCircuit := by
    simp [wideEq]
  obtain ⟨tables0, support, split⟩ := System.wideLedger_units sys' wideEq' unrolled (S.mainV main)
  have zero0 : tables0 = 0 := by
    ext t
    by_contra h
    simpa using support t h
  rw [split, zero0, add_zero] at wideBalanced
  have requestWide : request.wide = Finsupp.single (encode idOf root) 1 := by
    simp [Part.wide, reqFacts.tuple, reqFacts.weight]
  simp only [List.map_cons, List.sum_cons, requestWide] at wideBalanced
  rw [← add_assoc] at wideBalanced
  have W : WideEither plan idOf bound (Erasure.rawROM rom) root
      (instancesU idOf units S.system (S.mainV main)) (XT.map Part.wide).sum := {
    chips := fun p hp => by
      obtain ⟨f, hf, i, _, e, _⟩ := mem_instancesU hp
      rw [e]
      exact chipsIn _ (List.getElem_mem hf)
    holds := fun p hp => by
      obtain ⟨f, hf, i, hi, e, hr⟩ := mem_instancesU hp
      have hw : f < wide.length := by rw [wideEq]; simp; omega
      have lt : f < S.system.circuits.length := by rw [lenC]; exact hw
      have hw' : wide[f]? = some (unitCircuit idOf units[f]) := by
        rw [wideEq]
        simp [hf]
      have ec : (S.system.circuits[f]'lt).constraints = (unitCircuit idOf units[f]).constraints := by
        rw [Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans (circuitAt f hw)), mergeBy_constraints,
          Option.some.inj ((List.getElem?_eq_getElem hw).symm.trans hw')]
      have := holds f lt i hi
      have h' : (unitCircuit idOf units[f]).Holds (S.system.wideRow (S.mainV main) f i) := by
        unfold Circuit.Holds at this ⊢
        rw [ec] at this
        exact this
      rw [e]
      exact unit_holds h' _ hr
    small := small
    enablesOk := enablesOk
    tags := by omega
    count := by rw [lookupCount_instancesU]; exact lookups
    shaped := Shaped.of_check shaped
    romPacked := romPacked
    tableSupport := fun t ht => by
      obtain ⟨x, hx, hne⟩ := exists_of_sum_ne ht
      have tx : t = x.tuple := by
        by_contra h
        simp [Part.wide, Finsupp.single_apply, Ne.symm h] at hne
      obtain ⟨T, t', i, hi, hT, rfl⟩ := mem_compactParts hx
      have mT := List.mem_of_getElem? hT
      rcases (each T mT).2 with km | kr
      · left
        rw [tx, Compact.map_part (each T mT).1 km W4 _ hi]
        obtain ⟨mc, hmc, e⟩ := List.mem_map.mp (mapsIn T mT km _ (List.getElem_mem hi))
        exact ⟨mc, hmc, e.symm⟩
      · right
        have rp := Compact.rom_part (each T mT).1 kr W4 (mainT t') hi
        refine ⟨_, ?_, by rw [tx]; exact rp.1⟩
        apply (Erasure.mem_rawROM).mpr
        simp only [rom, compactRom, List.mem_map]
        refine ⟨_, ?_, rfl⟩
        simp only [romParts, List.mem_flatMap]
        refine ⟨(T, t'), List.mk_mem_zipIdx_iff_getElem?.mpr hT, ?_⟩
        simp only [kr, if_true]
        exact List.getElem_mem _
    balanced := wideBalanced }
  obtain ⟨weighted, length, checked⟩ := W.checkMemo activated context'
  exact ⟨valid, weighted, (length.trans (length_instancesU _ _ _ _).le).trans capacity, checked⟩

/-- **Memo-checker soundness for a mixed stage, either enable checker:** `mixed_checkMemo` with
each single chip's enables certified by `checkEnables` or by `checkChipEnables`. -/
theorem mixed_checkMemo_either {system : Circuit.System F} {cfg : Depth.Config}
    {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg system) id) (activated : plan.WellFormedActivation)
    {root : Circuit.Message F}
    -- the sharded layout
    (idOf : String → Nat) {S : Sharded F} (ok : S.check = true)
    {units : List (Chip F × Option (Unroll F))} (chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles)
    (unrolled : ∀ u ∈ units, unitOk idOf u = true)
    {wide : List (Tiling.Circuit F)} {groups : List (List (List Nat))}
    (circuits : S.system.circuits = List.zipWith Tiling.Circuit.mergeBy wide groups)
    (wideEq : wide = units.map (unitCircuit idOf))
    (lenG : groups.length = wide.length)
    (merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true)
    -- the compact tables
    {ν : F → Nat} {tables : List (Compact F)} (tablesOk : checkTables S ν tables = true)
    (mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
      q.tag :: q.sub :: q.payload ∈ (Depth.system cfg system).mapClaims.map (encode idOf))
    -- the wide units
    {wideUnits : List (WideUnit F)} (wideIn : ∀ u ∈ wideUnits, u.chip ∈ plan.singles)
    (wideOk : checkMixed S idOf ν tables wideUnits = true)
    (capacity : capacityRowsU units S.system + mixedRows wideUnits ≤ 2 ^ 39)
    {bound : Nat} (small : SmallCast F bound) (tags : 3 < bound)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound) (labels : copyKey S.labelTotal < bound)
    (shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound)
    (lookups : capacityLookupsU units S.system + mixedLookups wideUnits < bound)
    (ids : S.system.instances ≤ bound)
    (parts : (S.system.enumerate S.system.lookupCount).length + 1 +
      (tables.map (·.parts.length)).sum + mixedPartCount wideUnits < bound)
    (shaped : Shaped.check (Depth.system cfg system) plan.singles idOf root bound = true)
    (context : (Depth.system cfg system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ())
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true)
    (enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true)
    -- the traces
    {H : Nat → Nat} {main : Nat → Nat → Nat → F} {HT : Nat → Nat} {mainT : Nat → Nat → Nat → F}
    {mainW : Nat → Nat → Nat → F}
    (tall : ∀ k < S.shards.length, ((S.layout k).shadow S.width).places.length ≤ H k)
    (tallT : ∀ t T, tables[t]? = some T → T.rows ≤ HT t)
    (rows : ∀ k < S.shards.length, ∀ p < H k,
      Scalar.Circuit.Satisfies (S.circuit k).constraints (S.assign k (main k) p))
    (rowsW : ∀ (t : Nat) (u : WideUnit F), wideUnits[t]? = some u → ∀ r < u.rows,
      Scalar.Circuit.Satisfies (u.circuit idOf S.buses S.width).constraints (u.assign (mainW t) r))
    (balanced : Finsupp.mapDomain trimZeros (S.ledger H main + compactLedger S tables HT mainT +
      mixedLedger S idOf wideUnits mainW + S.padded2 (Part.request S.width (encode idOf root))) = 0) :
    (compactRom S tables mainT).Valid ∧
      ∃ weighted : List (WeightedRow F), weighted.length ≤ 2 ^ 39 ∧
        plan.checkMemo (Erasure.rawROM (compactRom S tables mainT)) root weighted = .ok () := by
  set rom : WidthROM F := compactRom S tables mainT
  obtain ⟨each, _, _⟩ := checkTables_parts tablesOk
  simp only [checkMixed, Bool.and_eq_true, List.all_eq_true] at wideOk
  obtain ⟨unitsOk, sigsOk⟩ := wideOk
  obtain ⟨_, _, _, nodup, mods⟩ := Sharded.check_parts ok
  have keyed := (Sharded.check_parts ok).1
  have valid' := S.system.valid_of_checkKeyed keyed
  have sep : S.Separated bound :=
    ⟨small, by simpa [Sharded.system] using valid'.width.1, fun e he => ⟨codesBound e he, mods e he⟩, nodup, labels⟩
  have W4 : 4 ≤ S.width := sep.width
  have valid : rom.Valid := compactRom_valid tablesOk W4 mainT
  have context' : (Depth.system cfg system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨formed, pub, _, wf⟩ := System.checkContext_iff.mp context
    exact System.checkContext_iff.mpr ⟨formed, pub, Erasure.rawROM_valid valid, wf⟩
  have romPacked : ∀ e ∈ (Erasure.rawROM rom).entries,
      e.2.type = .tuple (List.replicate e.2.words.length .field) := by
    intro e he
    simp only [Erasure.rawROM, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    simp [Erasure.pack]
  set request := Part.request S.width (encode idOf root)
  have reqFacts : request.Request S.system (encode idOf root) := Part.Request.of_check req
  set XT := compactParts S tables mainT
  set XW := mixedParts S idOf wideUnits mainW
  have facts : ∀ x ∈ XT, x.recv = true ∧ S.checkRequest2 x = true ∧ x.Formed S.system.width ∧
      x.RowsIn S.system.roleOf S.system.arityAt ∧
      (x.chunks = [] → S.system.arityAt (x.tag, x.sub) = some x.payload.length) ∧
      (x.chunks ≠ [] → (x.tag, x.sub) ∉ S.system.receivers) := by
    intro x hx
    obtain ⟨T, t, i, hi, hT, rfl⟩ := mem_compactParts hx
    rw [Compact.traceParts_getElem (S := S) (mainT t) hi]
    exact CPart.trace_facts ((Compact.check_parts (each T (List.mem_of_getElem? hT)).1).2.2 _
      (List.getElem_mem hi)) W4
  have holdsW : ∀ p ∈ mixedInsts wideUnits mainW, (Bridge.lower idOf p.1).Holds p.2 := by
    intro p hp
    obtain ⟨t, u, hu, r, hr, rfl⟩ := mem_mixedInsts hp
    exact rowsW t u hu r hr
  have factsW : ∀ x ∈ XW, S.checkRequest2 x = true ∧ x.Formed S.system.width ∧
      x.RowsIn S.system.roleOf S.system.arityAt ∧
      (x.chunks = [] → S.system.arityAt (x.tag, x.sub) = some x.payload.length) ∧
      (x.recv = true → x.chunks ≠ [] → (x.tag, x.sub) ∉ S.system.receivers) := by
    intro x hx
    obtain ⟨t, u, hu, r, hr, l, hl, rfl⟩ := mem_mixedParts hx
    have mu := List.mem_of_getElem? hu
    have b : Boolean u.chip (u.assign (mainW t) r) :=
      boolean_of_lower_either (idOf := idOf) small (enablesOk _ (wideIn u mu)) (rowsW t u hu r hr)
    exact WLook.part_facts (List.all_eq_true.mp (unitsOk u mu) l hl) W4 _ (WideUnit.looks_bool b hl)
  have tablesCheck : ∀ T ∈ tables, T.check S = true := fun T hT => (each T hT).1
  have mixedEq := mixedLedger_eq (S := S) (idOf := idOf) (units := wideUnits) unitsOk mainW
  set ext := S.padded2 request + compactLedger S tables HT mainT + mixedLedger S idOf wideUnits mainW
  have balanced' : Finsupp.mapDomain trimZeros (S.ledger H main + ext) = 0 := by
    rw [← balanced]
    congr 1
    simp only [ext]
    abel
  have extShape : ∀ t, ext t ≠ 0 → S.MsgShape t := by
    intro t h
    simp only [ext, Finsupp.add_apply] at h
    by_cases h2 : mixedLedger S idOf wideUnits mainW t = 0
    · rw [h2, add_zero] at h
      by_cases h0 : S.padded2 request t = 0
      · rw [h0, zero_add] at h
        exact compactLedger_shape tablesCheck mainT t h
      · exact padded2_shape req2 t h0
    · rw [mixedEq] at h2
      obtain ⟨x, hx, hne⟩ := exists_of_sum_ne (g := S.padded2) h2
      exact padded2_shape (factsW x hx).1 t hne
  have extParts : Finsupp.mapDomain S.proj2 ext = ((request :: (XT ++ XW)).map Part.narrow).sum := by
    simp only [ext, Finsupp.mapDomain_add, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    have hW : (XW.map fun x => Finsupp.mapDomain S.proj2 (S.padded2 x)).sum = (XW.map Part.narrow).sum :=
      congrArg List.sum (List.map_congr_left fun x hx =>
        padded2_proj sep (factsW x hx).2.2.2.1 (factsW x hx).2.2.1 (factsW x hx).1)
    rw [padded2_proj sep reqFacts.arity reqFacts.rowsIn req2, compactLedger_proj sep tablesCheck tallT,
      mixedEq, mapDomain_list_sum, hW, add_assoc]
  have pw : (request :: (XT ++ XW)).Pairwise Clash := by
    refine List.pairwise_cons.mpr ⟨fun y _ r _ => ?_, pairwise_of_recvSig ?_⟩
    · rw [reqFacts.send] at r
      cases r
    · rw [List.filterMap_append, compactParts_recvSig, mixedParts_recvSig]
      exact (fastNodup_nodup sigsOk).of_map _
  obtain ⟨holds, wideBalanced⟩ := S.sound ok small codesBound labels shadowBound ids (request :: (XT ++ XW))
    (by simp only [List.length_cons, List.length_append, XT, XW, length_compactParts, length_mixedParts]; omega)
    tall rows extShape extParts
    (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨reqFacts.formed, reqFacts.rowsIn⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(facts x hx).2.2.1, (facts x hx).2.2.2.1⟩
      · exact ⟨(factsW x hx).2.1, (factsW x hx).2.2.1⟩)
    (by
      intro x hx hr hc
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [reqFacts.send] at hr; cases hr
      rcases List.mem_append.mp hx with hx | hx
      · exact (facts x hx).2.2.2.2.2 hc
      · exact (factsW x hx).2.2.2.2 hr hc)
    (unique_of_pairwise pw) balanced'
  let sys' : System F := { S.system with circuits := wide }
  have lenC : S.system.circuits.length = wide.length := by
    rw [circuits, List.length_zipWith, lenG, Nat.min_self]
  have circuitAt : ∀ f (hw : f < wide.length), S.system.circuits[f]? =
      some (wide[f].mergeBy (groups[f]'(by omega))) := by
    intro f hw
    rw [circuits, List.getElem?_zipWith, List.getElem?_eq_getElem hw,
      List.getElem?_eq_getElem (show f < groups.length by omega)]
  have ledgerEq : S.system.wideLedger (S.system.wideRow (S.mainV main)) =
      sys'.wideLedger (sys'.wideRow (S.mainV main)) := by
    simp only [System.wideLedger, sys', lenC]
    congr 1
    apply List.map_congr_left
    intro f hf
    have hw : f < wide.length := List.mem_range.mp hf
    congr 1
    apply List.map_congr_left
    intro i _
    rw [circuitAt f hw, List.getElem?_eq_getElem hw]
    simp only [Option.map_some, Option.getD_some]
    exact rowLedger_mergeBy (merged f hw (by omega)) _
  rw [ledgerEq] at wideBalanced
  have wideEq' : wide = units.map (unitCircuit idOf) ++ ([] : List (List F)).map tableCircuit := by
    simp [wideEq]
  obtain ⟨tables0, support, split⟩ := System.wideLedger_units sys' wideEq' unrolled (S.mainV main)
  have zero0 : tables0 = 0 := by
    ext t
    by_contra h
    simpa using support t h
  rw [split, zero0, add_zero] at wideBalanced
  have requestWide : request.wide = Finsupp.single (encode idOf root) 1 := by
    simp [Part.wide, reqFacts.tuple, reqFacts.weight]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, requestWide, XW,
    mixedParts_wide] at wideBalanced
  set NI := instancesU idOf units S.system (S.mainV main)
  set WI := mixedInsts wideUnits mainW
  rw [show instancesU idOf units sys' (S.mainV main) = NI from rfl] at wideBalanced
  have W : WideEither plan idOf bound (Erasure.rawROM rom) root (NI ++ WI) (XT.map Part.wide).sum := {
    chips := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨f, hf, i, _, e, _⟩ := mem_instancesU hp
        rw [e]
        exact chipsIn _ (List.getElem_mem hf)
      · obtain ⟨t, u, hu, r, _, rfl⟩ := mem_mixedInsts hp
        exact wideIn u (List.mem_of_getElem? hu)
    holds := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨f, hf, i, hi, e, hr⟩ := mem_instancesU hp
        have hw : f < wide.length := by rw [wideEq]; simp; omega
        have lt : f < S.system.circuits.length := by rw [lenC]; exact hw
        have hw' : wide[f]? = some (unitCircuit idOf units[f]) := by
          rw [wideEq]
          simp [hf]
        have ec : (S.system.circuits[f]'lt).constraints = (unitCircuit idOf units[f]).constraints := by
          rw [Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans (circuitAt f hw)), mergeBy_constraints,
            Option.some.inj ((List.getElem?_eq_getElem hw).symm.trans hw')]
        have := holds f lt i hi
        have h' : (unitCircuit idOf units[f]).Holds (S.system.wideRow (S.mainV main) f i) := by
          unfold Tiling.Circuit.Holds at this ⊢
          rw [ec] at this
          exact this
        rw [e]
        exact unit_holds h' _ hr
      · exact holdsW p hp
    small := small
    enablesOk := enablesOk
    tags := by omega
    count := by
      have a : Bridge.lookupCount NI = capacityLookupsU units S.system :=
        lookupCount_instancesU idOf units S.system (S.mainV main)
      have b := lookups_mixedInsts wideUnits mainW
      simp only [Bridge.lookupCount, List.map_append, List.sum_append] at a ⊢
      rw [b]
      omega
    shaped := Shaped.of_check shaped
    romPacked := romPacked
    tableSupport := fun t ht => by
      obtain ⟨x, hx, hne⟩ := exists_of_sum_ne ht
      have tx : t = x.tuple := by
        by_contra h
        simp [Part.wide, Finsupp.single_apply, Ne.symm h] at hne
      obtain ⟨T, t', i, hi, hT, rfl⟩ := mem_compactParts hx
      have mT := List.mem_of_getElem? hT
      rcases (each T mT).2 with km | kr
      · left
        rw [tx, Compact.map_part (each T mT).1 km W4 _ hi]
        obtain ⟨mc, hmc, e⟩ := List.mem_map.mp (mapsIn T mT km _ (List.getElem_mem hi))
        exact ⟨mc, hmc, e.symm⟩
      · right
        have rp := Compact.rom_part (each T mT).1 kr W4 (mainT t') hi
        refine ⟨_, ?_, by rw [tx]; exact rp.1⟩
        apply (Erasure.mem_rawROM).mpr
        simp only [rom, compactRom, List.mem_map]
        refine ⟨_, ?_, rfl⟩
        simp only [romParts, List.mem_flatMap]
        refine ⟨(T, t'), List.mk_mem_zipIdx_iff_getElem?.mpr hT, ?_⟩
        simp only [kr, if_true]
        exact List.getElem_mem _
    balanced := by
      rw [List.map_append, List.sum_append]
      rw [← wideBalanced]
      abel }
  obtain ⟨weighted, length, checked⟩ := W.checkMemo activated context'
  have lenI : (NI ++ WI).length ≤ 2 ^ 39 := by
    rw [List.length_append, length_instancesU, length_mixedInsts]; exact capacity
  exact ⟨valid, weighted, length.trans lenI, checked⟩

/-- info: 'Aiur.Tiling.Periodic.narrow_checkMemo_compact_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_checkMemo_compact_either

/-- info: 'Aiur.Tiling.Periodic.mixed_checkMemo_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_checkMemo_either

end Aiur.Tiling.Periodic

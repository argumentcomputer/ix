import IxCCAiur.Compression.Refine.Aggr.FixedTablePaths
import IxCCAiur.Compression.Refine.Aggr.FixedBatchCalls

/-! # Recovering the fixed-key row charges from source observations -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedWeights

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier MultiStarkSource.Transfer
open FixedDispatch

open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
open private addRomCharges from IxCCAiur.Compression.WireBridge.FixedChildRows
open Ix.Cert.Aggr (circuitMemsegWidthFixedModel circuitCallPullsFixedModel circuitRowWeightFixedModel)

private def helpers : List String := ["StarkVerifier::rom_lanes_of", "StarkVerifier::field_max",
  "StarkVerifier::call_pull_weight", "Fields::is_zero"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::circuit_row_weights_fixed"
    FixedTable.Code.FixedIxvmKey.circuit_row_weights_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

/-- The two circuit scalars compared in the body must not wrap in the field. -/
def bounds (tbl : FlatIxvmTables) : Bool :=
  tbl.circuits.toList.all fun row => decide (row.getD 8 0 < p) && decide (row.getD 10 0 < p)

def memWidth (tbl : FlatIxvmTables) (row : Array Nat) :=
  circuitMemsegWidthFixedModel tbl (row.getD 0 0) (row.getD 5 0) (row.getD 6 0)

def romWidth (tbl : FlatIxvmTables) (row : Array Nat) :=
  fixedUnsegRomWidth tbl (row.getD 0 0) (row.getD 5 0) (row.getD 6 0)

def pullsOf (tbl : FlatIxvmTables) (row : Array Nat) :=
  circuitCallPullsFixedModel tbl (row.getD 0 0) (row.getD 5 0) (row.getD 6 0)

/-- The row-weight branch tests the MEMSEG flag against zero, whereas
the ROM width list tests it against one. Pin the flag in both cases. -/
def WidthMatches (m : Option Nat) (found w : SourceValue F) : Prop :=
  match m with
  | none => found = .field 0
  | some n => found = .field 1 ∧ w = natV n ∧ Canon n

/-- Four table-dependent helper calls remain. Each hypothesis is local
to an observed subtrace and the three columns of one circuit. -/
structure Rows (s : Source F) (tbl : FlatIxvmTables) (cs : List (Call F)) : Prop where
  key : ∀ {i : Nat} {h h' c calls}, i < tbl.circuits.size → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h c h' calls →
    ∃ row, tbl.circuits[i]? = some row ∧ row.size = 13 ∧ c = .tuple (row.toList.map natV)
  memseg : ∀ {i : Nat} {row : Array Nat} {h h' found w calls},
    tbl.circuits[i]? = some row → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::circuit_memseg_width_fixed"
      [natV (row.getD 0 0), natV (row.getD 5 0), natV (row.getD 6 0)]
      h (.tuple [found, w]) h' calls →
    WidthMatches (memWidth tbl row) found w
  pulls : ∀ {i : Nat} {row : Array Nat} {h h' v calls},
    tbl.circuits[i]? = some row → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::circuit_call_pulls_fixed"
      [natV (row.getD 0 0), natV (row.getD 5 0), natV (row.getD 6 0)] h v h' calls →
    v = natV (pullsOf tbl row) ∧ Canon (pullsOf tbl row)
  rom : ∀ {i : Nat} {row : Array Nat} {h h' found w calls},
    tbl.circuits[i]? = some row → calls ⊆ cs →
    ObsFn s.world "FixedIxvmKey::circuit_unseg_rom_width_fixed"
      [natV (row.getD 0 0), natV (row.getD 5 0), natV (row.getD 6 0)]
      h (.tuple [found, w]) h' calls →
    WidthMatches (romWidth tbl row) found w

variable {s : Source F} {tbl : FlatIxvmTables} {cs : List (Call F)}

private theorem transfer {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} (ok : check s = true) (mem : name ∈ helpers)
    (ob : ObsFn s.world name args h r t cs) : ObsFn W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

private def lanes (mw w : Nat) : Nat :=
  if mw == 1 + romLanesOf w * (w + 2) then romLanesOf w else 1

private theorem lanes_bound (mw w : Nat) : lanes mw w ≤ 8 := by
  unfold lanes
  split
  · exact romLanesOf_le w
  · decide

private theorem canon16 {x : Nat} (hx : x ≤ 16) : Canon x :=
  lt_of_le_of_lt hx (by decide)

/-- When the lane count is one, the branch test has no effect. In the
other cases the tested row width is small enough to compare as a natural. -/
private theorem laneTest (ok : check s = true)
    {mw w : Nat} {a b c d k z : SourceValue F} {h t u : Heap F} {xs ys : List (Call F)}
    (hc : Canon mw) (hw : Canon w)
    (rom : ObsFn s.world "StarkVerifier::rom_lanes_of" [natV w] h k t xs)
    (plus : evalBinOp .add (natV w) (.field 2) = .ok a)
    (mul : evalBinOp .mul k a = .ok b)
    (add : evalBinOp .add (.field 1) b = .ok c)
    (sub : evalBinOp .sub (natV mw) c = .ok d)
    (zero : ObsFn s.world "Fields::is_zero" [d] t z u ys) :
    (z = .field 1 → k = natV (lanes mw w)) ∧ (z ≠ .field 1 → lanes mw w = 1) := by
  obtain ⟨_, rfl⟩ := rom_lanes_of_refines hw (transfer ok (by decide) rom)
  by_cases one : romLanesOf w = 1
  · simp [lanes, one]
  have small : w ≤ 12 := by unfold romLanesOf at one; split_ifs at one <;> omega
  have upper := Nat.mul_le_mul (romLanesOf_le w) (show w + 2 ≤ 14 by omega)
  have hc' : Canon (1 + romLanesOf w * (w + 2)) :=
    lt_of_le_of_lt (Nat.add_le_add_left upper 1) (by decide)
  rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at plus
  obtain rfl := byte_add_natV plus
  obtain rfl := byte_mul_natV mul
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at add
  obtain rfl := byte_add_natV add
  rw [IxVM.Refinement.Ingress.binop_sub sub] at zero
  obtain ⟨rfl, _⟩ := Refine.Pcs.fields_is_zero_spec (transfer ok (by decide) zero).erase
  by_cases e : mw = 1 + romLanesOf w * (w + 2)
  · simp [lanes, e]
  · have ne : (mw : F) - ↑(1 + romLanesOf w * (w + 2)) ≠ 0 :=
      fun H => e (natCast_inj hc hc' (sub_eq_zero.mp H))
    simp only [ne, ↓reduceIte, lanes, beq_iff_eq, e, Value.field.injEq]
    simp

private theorem proj {row : Array Nat} {i : Nat} {v : SourceValue F}
    (hi : i < row.size)
    (obs : projectValue (.tuple (row.toList.map natV) : SourceValue F) i = .ok v) :
    v = natV (row.getD i 0) := by
  simp [projectValue, hi] at obs
  simpa [Array.getD_eq_getD_getElem?, hi] using obs.symm

private theorem fields {row : Array Nat} {i : Nat} (bounded : bounds tbl = true)
    (atRow : tbl.circuits[i]? = some row) : Canon (row.getD 8 0) ∧ Canon (row.getD 10 0) := by
  have hm : row ∈ tbl.circuits.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? atRow)
  simp only [bounds, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at bounded
  exact bounded row hm

private theorem baseWeight (ok : check s = true) (rows : Rows s tbl cs)
    {i : Nat} {row : Array Nat} {a b c raw v z : SourceValue F}
    {h h₁ h₂ h₃ : Heap F} {xs ys zs : List (Call F)}
    (atRow : tbl.circuits[i]? = some row) (size : row.size = 13)
    (pa : projectValue (.tuple (row.toList.map natV)) 0 = .ok a)
    (pb : projectValue (.tuple (row.toList.map natV)) 5 = .ok b)
    (pc : projectValue (.tuple (row.toList.map natV)) 6 = .ok c)
    (pulls : ObsFn s.world "FixedIxvmKey::circuit_call_pulls_fixed" [a,b,c] h raw h₁ xs)
    (weight : ObsFn s.world "StarkVerifier::call_pull_weight" [raw] h₁ v h₂ ys)
    (zero : ObsFn s.world "Fields::is_zero" [v] h₂ z h₃ zs) (nz : z = .field 0)
    (sub : xs ⊆ cs) :
    v = natV (callPullWeight (pullsOf tbl row)) ∧
      1 ≤ callPullWeight (pullsOf tbl row) ∧ callPullWeight (pullsOf tbl row) ≤ 16 := by
  rw [proj (by omega) pa, proj (by omega) pb, proj (by omega) pc] at pulls
  obtain ⟨rfl, canon⟩ := rows.pulls atRow sub pulls
  obtain ⟨_, _, le, e⟩ := call_pull_weight_nonzero_of_iz canon
    (transfer ok (by decide) weight) (transfer ok (by decide) zero) nz
  exact ⟨e, callPullWeight_pos_le le⟩

private theorem getRom (rows : Rows s tbl cs)
    {i : Nat} {row : Array Nat} {a b c found w : SourceValue F} {h t : Heap F} {xs : List (Call F)}
    (atRow : tbl.circuits[i]? = some row) (size : row.size = 13)
    (pa : projectValue (.tuple (row.toList.map natV)) 0 = .ok a)
    (pb : projectValue (.tuple (row.toList.map natV)) 5 = .ok b)
    (pc : projectValue (.tuple (row.toList.map natV)) 6 = .ok c)
    (rom : ObsFn s.world "FixedIxvmKey::circuit_unseg_rom_width_fixed" [a,b,c] h
      (.tuple [found,w]) t xs) (sub : xs ⊆ cs) : WidthMatches (romWidth tbl row) found w := by
  rw [proj (by omega) pa, proj (by omega) pb, proj (by omega) pc] at rom
  exact rows.rom atRow sub rom

private theorem segmented {i : Nat} {row : Array Nat} {w : Nat}
    (atRow : tbl.circuits[i]? = some row) (hit : memWidth tbl row = some w) :
    fixedRowWeightWithRom tbl i = some (lanes (row.getD 8 0) w) := by
  unfold memWidth at hit
  simp only [fixedRowWeightWithRom, circuitRowWeightFixedModel, fixedRomCharge, atRow, hit,
    Option.isSome_some, Bool.or_true, ↓reduceIte, Option.map_some, Nat.zero_max]
  rfl

private def extra (tbl : FlatIxvmTables) (row : Array Nat) (base : Nat) : Nat :=
  if row.getD 10 0 = 0 then
    match romWidth tbl row with
    | none => base
    | some w => max (lanes (row.getD 8 0) w) base
  else base

private theorem unsegmented {i : Nat} {row : Array Nat}
    (atRow : tbl.circuits[i]? = some row) (miss : memWidth tbl row = none)
    (live : 1 ≤ callPullWeight (pullsOf tbl row)) (le : callPullWeight (pullsOf tbl row) ≤ 16) :
    fixedRowWeightWithRom tbl i = some (extra tbl row (callPullWeight (pullsOf tbl row))) := by
  unfold memWidth at miss
  have ne : callPullWeight (pullsOf tbl row) ≠ 0 := by omega
  have hmodel : Ix.Cert.Aggr.callPullWeightModel (pullsOf tbl row) = callPullWeight (pullsOf tbl row) := by
    unfold Ix.Cert.Aggr.callPullWeightModel callPullWeight at live le ⊢
    split_ifs at live le ⊢ <;> omega
  simp only [fixedRowWeightWithRom, circuitRowWeightFixedModel, fixedRomCharge, atRow, miss,
    Option.isSome_none, Bool.or_false, hmodel]
  change (if callPullWeight (pullsOf tbl row) == 0 then none
      else some (callPullWeight (pullsOf tbl row))).map
    (fun x => max (if row.getD 10 0 != 0 then 0 else
      match romWidth tbl row with
      | none => 0
      | some w => if row.getD 8 0 == 1 + romLanesOf w * (w + 2) then romLanesOf w else 0) x) = _
  simp only [extra, beq_iff_eq, ne, ↓reduceIte, Option.map_some, bne_iff_ne]
  by_cases ph : row.getD 10 0 = 0
  · simp only [ph, ne_eq, not_true_eq_false, ↓reduceIte]
    cases romWidth tbl row with
    | none => simp
    | some w =>
      simp only [lanes, beq_iff_eq]
      split_ifs <;> simp [max_eq_right live]
  · simp only [ph, ne_eq, not_false_eq_true, ↓reduceIte, Nat.zero_max]

private theorem someWidth {m : Option Nat} {flag v : SourceValue F}
    (hm : WidthMatches m flag v) (nf : flag ≠ .field 0) :
    ∃ w, m = some w ∧ v = natV w ∧ Canon w := by
  cases m with
  | none => exact (nf hm).elim
  | some n => exact ⟨n, rfl, hm.2⟩

private theorem noWidth {m : Option Nat} {flag v : SourceValue F}
    (hm : WidthMatches m flag v) (nf : flag ≠ .field 1) : m = none := by
  cases m with
  | none => rfl
  | some n => exact (nf hm.1).elim

private theorem different : (Value.field 1 : SourceValue F) ≠ .field 0 :=
  fun e => one_ne_zero (Value.field.inj e)

private theorem seesZero {n : Nat} (hc : Canon n) : natV n = .field 0 ↔ n = 0 := by
  constructor
  · intro e
    exact natCast_inj hc SysDes.canon_zero (by simpa using Value.field.inj e)
  · rintro rfl
    simp [natV]

private theorem combined (ok : check s = true)
    {mw w b : Nat} {k v : SourceValue F} {h t : Heap F} {xs : List (Call F)}
    (hk : k = natV (lanes mw w)) (hb : b ≤ 16)
    (obs : ObsFn s.world "StarkVerifier::field_max" [k, natV b] h v t xs) :
    v = natV (max (lanes mw w) b) ∧ Canon (max (lanes mw w) b) := by
  subst k
  have le := lanes_bound mw w
  obtain ⟨_, _, _, eq⟩ := field_max_refines (canon16 (by omega)) (canon16 hb)
    (transfer ok (by decide) obs).erase
  refine ⟨?_, canon16 (by omega)⟩
  rw [eq]
  congr 1
  unfold max2Nat
  split <;> omega

/-- Each successful branch charges exactly the ROM-aware model weight.
A rejected call-pull count cannot reach a successful branch. -/
private theorem charge (ok : check s = true) (bounded : bounds tbl = true)
    (rows : Rows s tbl cs) {row : Array Nat} {i : Nat} {f w ci rem v : SourceValue F}
    {h t : Heap F} {calls : List (Call F)}
    (atRow : tbl.circuits[i]? = some row) (size : row.size = 13)
    (hm : WidthMatches (memWidth tbl row) f w)
    (seg : FixedTable.Paths.«FixedIxvmKey::circuit_row_weights_fixed».Seg_ipupijxp (s := s)
      (natV (row.getD 10 0)) (natV (row.getD 8 0)) f w (.tuple (row.toList.map natV))
      ci rem h v t calls) (sub : calls ⊆ cs) :
    ∃ n, fixedRowWeightWithRom tbl i = some n ∧ v = natV n ∧ Canon n := by
  obtain ⟨mw, ph⟩ := fields bounded atRow
  cases seg with
  | n0_n0_n1_n1 =>
    rename_i none pa pb pc pulls wt zero nz empty q0 q5 q6 find rom plus mul add diff test maxObs trace
    have miss := noWidth hm (by rw [none]; exact Ne.symm different)
    obtain ⟨rfl, live, le⟩ := baseWeight ok rows atRow size pa pb pc pulls wt zero nz
      (fun x hx => sub (by rw [trace]; simp [hx]))
    rw [unsegmented atRow miss live le]
    have seen := getRom rows atRow size q0 q5 q6 find
      (fun x hx => sub (by rw [trace]; simp [hx]))
    have hp := (seesZero ph).mp empty
    obtain ⟨n, hit, rfl, hw⟩ := someWidth seen different
    simp only [extra, hp, ↓reduceIte, hit]
    obtain ⟨yes, no⟩ := laneTest ok mw hw rom plus mul add diff test
    exact ⟨_, rfl, combined ok (yes rfl) le maxObs⟩
  | n0_n0_n1_other =>
    rename_i none pa pb pc pulls wt zero nz empty q0 q5 q6 find rom plus mul add diff test ne eq _ trace
    have miss := noWidth hm (by rw [none]; exact Ne.symm different)
    obtain ⟨rfl, live, le⟩ := baseWeight ok rows atRow size pa pb pc pulls wt zero nz
      (fun x hx => sub (by rw [trace]; simp [hx]))
    rw [unsegmented atRow miss live le]
    have seen := getRom rows atRow size q0 q5 q6 find
      (fun x hx => sub (by rw [trace]; simp [hx]))
    have hp := (seesZero ph).mp empty
    obtain ⟨n, hit, rfl, hw⟩ := someWidth seen different
    simp only [extra, hp, ↓reduceIte, hit]
    obtain ⟨yes, no⟩ := laneTest ok mw hw rom plus mul add diff test
    rw [no ne, max_eq_right live]
    exact ⟨_, rfl, eq, canon16 le⟩
  | n0_n0_other =>
    rename_i none pa pb pc pulls wt zero nz empty q0 q5 q6 find ne eq _ trace
    have miss := noWidth hm (by rw [none]; exact Ne.symm different)
    obtain ⟨rfl, live, le⟩ := baseWeight ok rows atRow size pa pb pc pulls wt zero nz
      (fun x hx => sub (by rw [trace]; simp [hx]))
    rw [unsegmented atRow miss live le]
    have seen := getRom rows atRow size q0 q5 q6 find
      (fun x hx => sub (by rw [trace]; simp [hx]))
    have hp := (seesZero ph).mp empty
    simp only [extra, hp, ↓reduceIte, noWidth seen ne]
    exact ⟨_, rfl, eq, canon16 le⟩
  | n0_other =>
    rename_i none pa pb pc pulls wt zero nz nonempty eq _ trace
    have miss := noWidth hm (by rw [none]; exact Ne.symm different)
    obtain ⟨rfl, live, le⟩ := baseWeight ok rows atRow size pa pb pc pulls wt zero nz
      (fun x hx => sub (by rw [trace]; simp [hx]))
    rw [unsegmented atRow miss live le]
    have ne := mt (seesZero ph).mpr nonempty
    simp only [extra, ne, ↓reduceIte]
    exact ⟨_, rfl, eq, canon16 le⟩
  | other_n1 =>
    rename_i fresh rom plus mul add diff test eq _ _
    obtain ⟨n, hit, rfl, hw⟩ := someWidth hm fresh
    rw [segmented atRow hit]
    obtain ⟨yes, no⟩ := laneTest ok mw hw rom plus mul add diff test
    exact ⟨_, rfl, eq.trans (yes rfl), canon16 (le_trans (lanes_bound _ _) (by decide))⟩
  | other_other =>
    rename_i fresh rom plus mul add diff test ne eq _ _
    obtain ⟨n, hit, rfl, hw⟩ := someWidth hm fresh
    rw [segmented atRow hit]
    obtain ⟨yes, no⟩ := laneTest ok mw hw rom plus mul add diff test
    rw [no ne]
    exact ⟨_, rfl, eq, canon16 (by decide)⟩

private theorem weightsFrom (ok : check s = true) (bounded : bounds tbl = true)
    (count : Canon tbl.circuits.size) (rows : Rows s tbl cs) (rem : Nat) :
    ∀ {i : Nat} {h h' : Heap F} {v : SourceValue F} {calls : List (Call F)},
      i + rem ≤ tbl.circuits.size → calls ⊆ cs →
      ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [natV i, natV rem] h v h' calls →
      ∃ ws, fixedRowWeightsFrom tbl i rem = some ws ∧ RepNatList h' (addRomCharges tbl i ws) v := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp ok).1
  induction rem with
  | zero =>
    intro i h h' v calls _ _ ob
    cases FixedTable.Paths.«FixedIxvmKey::circuit_row_weights_fixed».obs code ob with
    | n0 _ e e' _ =>
      subst v h'
      exact ⟨.nil, rfl, natL_store_nil h⟩
    | other =>
      exact ((show natV 0 ≠ .field (0 : F) by assumption) (by simp [natV])).elim
  | succ n ih =>
    intro i h h' v calls bound sub ob
    have ix : i < tbl.circuits.size := by omega
    have next : i + 1 + n ≤ tbl.circuits.size := by omega
    cases FixedTable.Paths.«FixedIxvmKey::circuit_row_weights_fixed».obs code ob with
    | n0 e =>
      exact (SysDes.natV_succ_ne_zero (lt_of_le_of_lt (by omega) count) e).elim
    | other =>
      rename_i _ k pa pb pc m pmw pph seg eq heap add sub1 recObs trace
      obtain ⟨row, atRow, size, rfl⟩ := rows.key ix (fun x hx => sub (by rw [trace]; simp [hx])) k
      rw [proj (by omega) pa, proj (by omega) pb, proj (by omega) pc] at m
      rw [proj (by omega) pmw, proj (by omega) pph] at seg
      have hm := rows.memseg atRow (fun x hx => sub (by rw [trace]; simp [hx])) m
      obtain ⟨w, weight, rfl, canon⟩ := charge ok bounded rows atRow size hm seg
        (fun x hx => sub (by rw [trace]; simp [hx]))
      unfold fixedRowWeightWithRom at weight
      obtain ⟨base, baseEq, rfl⟩ := Option.map_eq_some_iff.mp weight
      rw [natV_add_one add, SysDes.natV_sub_one sub1] at recObs
      obtain ⟨ws, tail, rep⟩ := ih next (fun x hx => sub (by rw [trace]; simp [hx])) recObs
      subst v h'
      exact ⟨.cons base ws, by simp [fixedRowWeightsFrom, baseEq, tail], natL_store_cons canon rep⟩

/-- An observed scan produces the ROM-aware list, in circuit order, with
the call-pull cap and the unsegmented maximum both applied. -/
theorem weights {h h' : Heap F} {out : SourceValue F}
    (ok : check s = true) (bounded : bounds tbl = true) (count : Canon tbl.circuits.size)
    (rows : Rows s tbl cs)
    (ob : ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed"
      [.field 0, natV tbl.circuits.size] h out h' cs) :
    ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ RepNatList h' ws out := by
  obtain ⟨base, eq, rep⟩ := weightsFrom ok bounded count rows tbl.circuits.size
    (i := 0) (h := h) (h' := h') (v := out) (by simp) (List.Subset.refl cs) (by simpa [natV] using ob)
  exact ⟨addRomCharges tbl 0 base, by simp [fixedRowWeightsWithRom, fixedRowWeights, eq], rep⟩

/-- info: 'Refine.Aggr.FixedWeights.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weights

end Refine.Aggr.FixedWeights

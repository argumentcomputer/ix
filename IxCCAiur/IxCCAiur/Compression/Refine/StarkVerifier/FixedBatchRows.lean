import CryptixProofs.CertiFRI.P3.WireRoundTrip
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBatch
import IxCCAiur.Compression.WireBridge.FixedChildRows

/-! # Source row checks with a fixed IxVM key

The fixed controller calls the shared `StarkVerifier::batch_rows` with
weights obtained from its table. The fixed row model bounds each charge
even when the controller also charges unsegmented ROM lanes. The wire
format of the key bounds the length of that list.
-/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Ix.Cert.Aggr (circuitRowWeightFixedModel callPullWeightModel)

variable {tbl : FlatIxvmTables} {k : Key} {ws : NatList}

private theorem lane_bounds (w : Nat) :
    1 ≤ Ix.Cert.MultiStark.romLanes w ∧ Ix.Cert.MultiStark.romLanes w ≤ 8 := by
  unfold Ix.Cert.MultiStark.romLanes Ix.Cert.MultiStark.AdmissionSpec.romLanes
  split
  · decide
  split <;> decide

private theorem base_bounds {i w : Nat} (ok : circuitRowWeightFixedModel tbl i = some w) :
    1 ≤ w ∧ w ≤ 16 := by
  unfold circuitRowWeightFixedModel at ok
  split at ok
  · dsimp only at ok
    split at ok
    · next width _ =>
      have hbounds := lane_bounds width
      split at ok <;> cases ok <;> omega
    · split at ok
      · contradiction
      cases ok
      unfold callPullWeightModel at *
      split_ifs at * <;> simp_all
      omega
  · contradiction

private theorem charge_bound (tbl : FlatIxvmTables) (i : Nat) :
    fixedRomCharge tbl i ≤ 8 := by
  unfold fixedRomCharge
  split
  · decide
  · dsimp only
    split
    · decide
    split
    · decide
    split
    · exact (lane_bounds _).2
    · decide

/-- Every accepted fixed charge is positive and within the lane limit.
A failing base weight cannot be hidden by the extra ROM charge. -/
theorem fixedRowWeightWithRom_bounds {i w : Nat} (ok : fixedRowWeightWithRom tbl i = some w) :
    1 ≤ w ∧ w ≤ 16 := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ok
  have h := base_bounds hv
  have hc := charge_bound tbl i
  omega

private theorem toL_eq (ws : NatList) : ws.toL = natListToList ws := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

/-- A covering table supplies a usable list, including all ROM charges. -/
theorem fixedRowWeightsWithRom_of_cover (cover : fixedWeightsCover tbl k = true) :
    ∃ weights, fixedRowWeightsWithRom tbl = some weights := by
  obtain ⟨base, hb, _⟩ := fixedWeightsCover_iff.mp cover
  unfold fixedRowWeightsWithRom
  rw [hb]
  exact ⟨_, rfl⟩

/-- Discharge both numeric bounds needed by the source row accumulator. -/
theorem fixedRowWeightsWithRom_bounds (wire : k.wireOk = true)
    (cover : fixedWeightsCover tbl k = true) (hw : fixedRowWeightsWithRom tbl = some ws) :
    (∀ w ∈ ws.toL, 1 ≤ w ∧ w ≤ 16) ∧ ws.toL.length < 2 ^ 16 := by
  rw [toL_eq, fixedRowWeightsWithRom_length cover hw]
  refine ⟨?_, (Key.wireOk_spec wire).circuits_size⟩
  intro w h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  obtain ⟨hl, hs⟩ := fixedRowWeightsWithRom_spec hw
  apply fixedRowWeightWithRom_bounds (tbl := tbl) (i := i)
  rw [← hs i (hl ▸ hi), List.getElem?_eq_getElem hi, e]

variable {H : ShardHeaderList} {wv hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}

/-- The fixed controller starts the shared row accumulator at zero. Its
arguments must represent the same table-derived charges and headers as
the mirror. The call itself is in the shared aggregate source world. -/
theorem fixed_batch_rows_refines (wire : k.wireOk = true) (cover : fixedWeightsCover tbl k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws)
    (weights : RepNatList h ws wv) (headers : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::batch_rows" [wv, hv, natV 0] h r h' cs) :
    h' = h ∧ batchRowsOk ws H 0 = 1 := by
  obtain ⟨bounds, len⟩ := fixedRowWeightsWithRom_bounds wire cover hw
  exact batch_rows_refines H (fun w hw' => (bounds w hw').2) len weights headers
    (Nat.zero_le _) ob

/-- The same source call discharges the pinned verifier's row test when
the preamble is the decoding of the checked headers. -/
theorem fixed_batch_rows_pinned {pre : Stark.BatchPreamble Goldilocks Digest}
    (wire : k.wireOk = true) (cover : fixedWeightsCover tbl k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws)
    (weights : RepNatList h ws wv) (headers : RepHeaders h H hv)
    (ob : ObsFn W "StarkVerifier::batch_rows" [wv, hv, natV 0] h r h' cs)
    (rel : LRel HeaderRel (shardHeaderListToList H) pre.headers.toList) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true :=
  batchRowsOk_of_fixed_with_rom cover hw rel
    (fixed_batch_rows_refines wire cover hw weights headers ob).2

/-- info: 'Refine.StarkVerifier.fixedRowWeightWithRom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightWithRom_bounds

/-- info: 'Refine.StarkVerifier.fixedRowWeightsWithRom_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightsWithRom_of_cover

/-- info: 'Refine.StarkVerifier.fixedRowWeightsWithRom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightsWithRom_bounds

/-- info: 'Refine.StarkVerifier.fixed_batch_rows_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_batch_rows_refines

/-- info: 'Refine.StarkVerifier.fixed_batch_rows_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_batch_rows_pinned

end Refine.StarkVerifier

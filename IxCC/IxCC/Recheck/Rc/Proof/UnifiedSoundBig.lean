import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Cfg.Rc.Proof.Array.CellsExit

/-! # Unified-heap readback at `Heap true` (`arrReturned_observeBig`, `arrReturned_viewBig`)

The big-`Nat` counterparts of `arrReturned_observe` and `arrReturned_view`: a value returned on
the counted array heap in the big-`Nat` mode (`ArrReturned` at `Own.Heap true`) reads back
through `Rt.readbackBig`, and so through `Rt.Entry.observeBig`, as its source observation. The
returned value's word is `valueWord` (an immediate or the address of an owned cell, counted leaf
cells included); the general form, which also takes static leaf cells of literals, is
`Cfg.Rc.Proof.Array.Cells.readbackBig_toFir_cells`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Obs Result)
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array

section UnifiedReadbackBig

theorem unified_live_bounds_nc {nc : Bool} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {location refs : Nat} {mode : Own.OMode} {body : Own.Body}
    (cell : H.cell? location = some (.live refs mode body)) :
    ∃ slot ∈ slots, slot.kind = .live location ∧ addresses location = some slot.address ∧
      base.toNat ≤ slot.address.toNat ∧ slot.address.toNat + 8 ≤ limit.toNat := by
  obtain ⟨rfl, slot, hsm, hsk⟩ := ready.idle.placed location refs mode body cell
  obtain ⟨_, _, _, ha, _⟩ := ready.idle.slot_live slot hsm location hsk
  have hval := ready.idle.slot_valid slot hsm
  have hpos := ready.idle.slot_bytes_pos hsm
  have hbnd := ready.idle.bounds
  exact ⟨slot, hsm, hsk, ha, hval.2.2.2.2.1, by omega⟩

/-- The live cells of a ready unified heap fit the region: their count bounds the readback fuel
`regionBytes / 8`. -/
theorem liveBefore_capacity_unified_nc {nc : Bool} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {regionBytes : Nat}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (region : limit.toNat - base.toNat ≤ regionBytes) :
    Readback.liveBefore H H.size ≤ regionBytes / 8 := by
  have hbound : ∀ location ∈ Readback.liveLocations H H.size,
      Readback.addressIndex addresses base location < regionBytes / 8 := by
    intro location member
    obtain ⟨refs, mode, body, cell⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp member).2
    obtain ⟨slot, _, _, ha, hlo, hhi⟩ := unified_live_bounds_nc ready cell
    simp only [Readback.addressIndex, ha, Option.getD_some]
    omega
  have hinj : ∀ {left right : Nat},
      left ∈ Readback.liveLocations H H.size → right ∈ Readback.liveLocations H H.size →
      left ≠ right →
      Readback.addressIndex addresses base left ≠ Readback.addressIndex addresses base right := by
    intro left right hl hr hne
    obtain ⟨rl, ml, bl, cl⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp hl).2
    obtain ⟨rr, mr, br, cr⟩ := Readback.liveAt_iff.mp (List.mem_filter.mp hr).2
    obtain ⟨sl, hsml, hskl, hal, hlol, _⟩ := unified_live_bounds_nc ready cl
    obtain ⟨sr, hsmr, hskr, har, hlor, _⟩ := unified_live_bounds_nc ready cr
    obtain ⟨il, hil, rfl⟩ := List.getElem_of_mem hsml
    obtain ⟨ir, hir, rfl⟩ := List.getElem_of_mem hsmr
    have hij : il ≠ ir := by
      intro heq; subst heq
      rw [hskl] at hskr; cases hskr; exact hne rfl
    have hdisj := ready.idle.slot_disjoint il ir slots[il] slots[ir]
      (List.getElem?_eq_getElem hil) (List.getElem?_eq_getElem hir) hij
    have hpl := ready.idle.slot_bytes_pos hsml
    have hpr := ready.idle.slot_bytes_pos hsmr
    simp only [Readback.addressIndex, hal, har, Option.getD_some]
    omega
  have distinct : ((Readback.liveLocations H H.size).map (Readback.addressIndex addresses base)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hl hr hn => hinj hl hr hn)
      (Readback.liveLocations_nodup H H.size)
  have subset : (Readback.liveLocations H H.size).map (Readback.addressIndex addresses base) ⊆
      List.range (regionBytes / 8) := by
    intro index member
    obtain ⟨location, live, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (hbound location live)
  simpa [Readback.liveBefore] using distinct.length_le_of_subset subset

/-- A cell of a heap compatible with the array route's tables under a constructor other than the
reserved array key has no scalar field. -/
theorem scannedCtors_of_arrHeapCtorOk {nc : Bool} {tables : RTables} {H : Own.Heap nc}
    (compatible : ArrHeapCtorOk tables H) : Cells.ScannedCtors H :=
  fun l refs mode body hc hne => ((compatible l refs mode body hc).nonArr_ctorOk hne).1.scanned

/-- **Big-`Nat` unified-heap readback of an `ArrReturned` value**: at `Heap true`, through
`Rt.readbackBig`, the returned word reads back as the source observation's tree view, naturals of
any size included. -/
theorem arrReturned_observeBig {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {originAddresses : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {logical : Fir.Val}
    (returned : ArrReturned P pairs lp origin originAddresses external context base limit
      regionBytes logical)
    {A : Anf.Program} {sig : Rt.Sig} {ty : Rt.FoTy} {anfValue : Anf.Val}
    {source target : Obs} (related : Fir.Proof.ArrVR A anfValue logical)
    (observed : Fir.obsV logical = some source)
    (viewed : Readback.treeView A.ctors sig ty source = some target) :
    Rt.readbackBig sig (regionBytes / 8) returned.memory ty returned.word = some target := by
  have tree := treeView_of_arrVR related observed viewed
  have small := liveBefore_capacity_unified_nc returned.state.ready returned.state.extent
  have exactValue : Own.toFir returned.heap (regionBytes / 8) returned.value = some logical :=
    Own.Proof.toFir_ext (Own.Proof.Ext.refl returned.heap) small
      (Readback.toFir_totalLive returned.state.ordered returned.den)
  rw [Cells.readbackBig_toFir_cells returned.state.ready
    (scannedCtors_of_arrHeapCtorOk returned.state.compatible) (S := fun _ _ => False)
    (fun _ _ h => h.elim) (regionBytes / 8) exactValue tree (.inl returned.represented),
    exactValue]
  exact tree.observations.2

/-- `arrReturned_observeBig` through the entry's view: the big-`Nat` observation of a returned
value is related to its source value as `arrReturned_view` relates the word-sized one. -/
theorem arrReturned_viewBig {f : Front} {root : Nat} {logical : Fir.Val}
    {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)} {program : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    (returned : ArrReturned P pairs program origin addresses external context base limit
      regionBytes logical)
    (entry : Rt.Entry) (typeEq : entry.ty = f.tys root) :
    ViewedArrFirRel f root logical
      (entry.observeBig (regionBytes / 8) [returned.word] returned.memory) := by
  intro source witness
  unfold Front.view treeViewOf Sem.viewResult Rt.Entry.observeBig
  rw [typeEq]
  dsimp only
  cases type : f.tys root with
  | none => exact .ok rfl
  | some pair =>
    obtain ⟨signature, ty⟩ := pair
    cases source with
    | none => exact .stuck
    | some source =>
      cases viewed : Readback.treeView f.anf.ctors signature ty source with
      | none => simp only [Option.bind_some, viewed, Option.map_none]; exact .stuck
      | some observed =>
        simp only [Option.bind_some, viewed, Option.map_some]
        obtain ⟨_, related, obsEq⟩ := witness.value
        exact .ok (arrReturned_observeBig returned related obsEq viewed).symm

end UnifiedReadbackBig

end IxCC.Recheck.RcReplay

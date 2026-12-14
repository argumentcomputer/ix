import IxCC.Cfg.Rc.Proof.Array.CellsSlowHeap

/-! # A fresh cell kept out of the owned heap (`IxCC.Cfg.Rc.Proof.Array.Cells`)

An allocation whose cell is not published as a location of the owned heap: the slot it takes
becomes `.reserved` (no release recycles it, no allocation hands it out), and the owned heap, its
address map and its external counts are unchanged (`ready_install_reserved`). This is how a
static leaf cell of a program literal enters the arena. Every live cell keeps its array kind
across such an allocation (`arrKinds_of_alloc_same`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes maxClass classWords_le_max)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **An allocation installed as a reserved slot.** After an `AllocStep` of class `cls` at `b`
whose writes stay in the allocator's bytes and the fresh cell, the allocator invariant holds of
the same heap, address map and external counts with the slot of `b` marked `.reserved`. -/
theorem ready_install_reserved {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap}
    {mem mem' : Memory} {external : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    {b : Word} {cls : Nat}
    (hstep : AllocStep bump lists cls b bump' lists')
    (hcls1 : 1 ≤ cls) (hclsMax : cls ≤ maxClass) (hnz : b ≠ 0)
    (halloc' : ArrayAllocator mem' context base bump' limit lists')
    (hfr : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls y)) :
    ∃ slots', ReservedKept slots slots' ∧
      (∃ s ∈ slots', s.kind = .reserved ∧ s.address = b ∧ s.cls = cls) ∧
      UnifiedAllocatorReady heap addresses mem' external context base bump' limit slots'
        lists' := by
  have hb := h.idle.bounds
  have hlive_frame : ∀ (s : Slot) (loc : Nat), s ∈ slots → s.kind = .live loc →
      (s.address.toNat + classBytes s.cls ≤ b.toNat ∨ b.toNat + classBytes cls ≤ s.address.toNat) →
      ∃ r bd, heap.cell? loc = some (.live r .dyn bd) ∧
        addresses loc = some s.address ∧
        UnifiedLiveCell (nc := nc) addresses mem' s.address r s.cls bd := by
    intro s loc hs hlk hdisjB
    obtain ⟨r, bd, hcl0, hal0, hlc0⟩ := h.idle.slot_live s hs loc hlk
    have halloc_s := h.idle.slot_allocated hs (by rw [hlk]; intro hc; cases hc)
    refine ⟨r, bd, hcl0, hal0, ?_⟩
    exact hlc0.frame hfr (fun y hy1 hy2 ht => by
      rcases ht with hal | hcb'
      · exact halloc_s.not_allocBytes h.toArrayAllocator y hy1 hy2 hal
      · unfold CellBytes at hcb'; rcases hdisjB with hd | hd <;> omega)
  rcases hstep with ⟨hhead, hother, rfl⟩ | ⟨hempty, rfl, rfl, rfl⟩
  · obtain ⟨slot, hsm, rfl, rfl, hfk⟩ :=
      h.idle.free_placed cls b (by rw [hhead]; exact List.mem_cons_self)
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
    have hidx := List.getElem?_eq_getElem hidxLt
    let slots' := setSlot slots idx slots[idx] .reserved
    have hnodup := h.idle.free_distinct slots[idx].cls
    rw [hhead] at hnodup
    have hnotTail : slots[idx].address ∉ lists' slots[idx].cls := (List.nodup_cons.mp hnodup).1
    refine ⟨slots', ReservedKept.set hidx (fun hk => by rw [hfk] at hk; cases hk) _,
      ⟨{ slots[idx] with kind := .reserved }, setSlot_mem_self hidx, rfl, rfl, rfl⟩, {
      idle := {
        balance := h.idle.balance
        fields_live := h.idle.fields_live
        bounds := h.idle.bounds
        slot_valid := fun s hs => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
          · exact h.idle.slot_valid slots[idx] hsm
          · exact h.idle.slot_valid s hso
        slot_disjoint := fun i j si sj hi hj hij => by
          have hlen : slots'.length = slots.length := by simp [slots', setSlot]
          have hilt : i < slots.length := by
            rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
          have hjlt : j < slots.length := by
            rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
          have hsi : si.address = slots[i].address ∧ si.cls = slots[i].cls := by
            have he := Option.some.inj
              ((List.getElem?_eq_getElem (by rw [hlen]; exact hilt)).symm.trans hi)
            rw [← he]; by_cases h1 : i = idx
            · subst h1; simp [slots', setSlot]
            · simp [slots', setSlot, List.getElem_set_ne (Ne.symm h1)]
          have hsj : sj.address = slots[j].address ∧ sj.cls = slots[j].cls := by
            have he := Option.some.inj
              ((List.getElem?_eq_getElem (by rw [hlen]; exact hjlt)).symm.trans hj)
            rw [← he]; by_cases h1 : j = idx
            · subst h1; simp [slots', setSlot]
            · simp [slots', setSlot, List.getElem_set_ne (Ne.symm h1)]
          rw [hsi.1, hsi.2, hsj.1, hsj.2]
          exact h.idle.slot_disjoint i j slots[i] slots[j]
            (List.getElem?_eq_getElem hilt) (List.getElem?_eq_getElem hjlt) hij
        slot_accounted := fun n hn1 hn2 => by
          obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hn2
          by_cases heq : s = slots[idx]
          · subst heq
            exact ⟨{ slots[idx] with kind := .reserved }, setSlot_mem_self hidx, h1, h2⟩
          · exact ⟨s, setSlot_mem_other hidx hso heq, h1, h2⟩
        slot_live := fun s hs loc hlk => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, hne⟩
          · cases hlk
          · exact hlive_frame s loc hso hlk (h.idle.slot_disjoint_of_ne hso hsm hne)
        placed := fun loc r m bd hcl' => by
          obtain ⟨hm, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
          have hne : s ≠ slots[idx] := fun e => by subst e; rw [hfk] at hlk; cases hlk
          exact ⟨hm, s, setSlot_mem_other hidx hso hne, hlk⟩
        slot_pending := fun s hs loc suf pred hpk => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
          · cases hpk
          · exact h.idle.slot_pending s hso loc suf pred hpk
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, _⟩
            · cases hpk
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          rcases setSlot_mem_cases h.idle hidx hs with rfl | ⟨hso, hne⟩
          · simp [hnotTail]
          · constructor
            · intro hfk'
              have hm := (h.idle.free_exact s hso).mp hfk'
              by_cases hce : s.cls = slots[idx].cls
              · rw [hce] at hm ⊢; rw [hhead] at hm
                rcases List.mem_cons.mp hm with heq | hm'
                · exact absurd heq hne
                · exact hm'
              · rw [hother s.cls hce]; exact hm
            · intro hm
              apply (h.idle.free_exact s hso).mpr
              by_cases hce : s.cls = slots[idx].cls
              · rw [hce] at hm ⊢; rw [hhead]; exact List.mem_cons_of_mem _ hm
              · rw [hother s.cls hce] at hm; exact hm
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          have haOld : a ∈ lists c := by
            by_cases hce : c = slots[idx].cls
            · subst hce; rw [hhead]; exact List.mem_cons_of_mem _ ha
            · rw [hother c hce] at ha; exact ha
          obtain ⟨s, hso, rfl, rfl, hfk'⟩ := h.idle.free_placed c a haOld
          have hne : s ≠ slots[idx] := fun e => by subst e; exact hnotTail ha
          exact ⟨s, setSlot_mem_other hidx hso hne, rfl, rfl, hfk'⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩
  · have hbb := halloc'.base_le_bump
    have hbl := halloc'.bump_le_limit
    have hlf := halloc'.limit_fit
    have hbn' : (b + UInt64.ofNat (classBytes cls)).toNat = b.toNat + classBytes cls := by
      have hcwm := classWords_le_max hclsMax
      rw [IxCC.Rt.Rc.maxCellWords_eq] at hcwm
      have : classBytes cls = 8 * IxCC.Rt.Rc.classWords cls := rfl
      exact addr_toNat (by omega)
    let newSlot : Slot := { address := b, cls := cls, kind := .reserved }
    let slots' := slots ++ [newSlot]
    refine ⟨slots', ReservedKept.append slots [newSlot],
      ⟨newSlot, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl⟩, {
      idle := {
        balance := h.idle.balance
        fields_live := h.idle.fields_live
        bounds := ⟨hbb, hbl, hlf⟩
        slot_valid := fun s hs => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · have hv := h.idle.slot_valid s hso
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, by rw [hbn']; omega⟩
          · exact ⟨hcls1, hclsMax, h.bump_aligned, hnz, hb.1, by rw [hbn']; exact Nat.le_refl _⟩
        slot_disjoint := fun i j si sj hi hj hij => by
          by_cases hi' : i < slots.length
          · rw [List.getElem?_append_left hi'] at hi
            by_cases hj' : j < slots.length
            · rw [List.getElem?_append_left hj'] at hj
              exact h.idle.slot_disjoint i j si sj hi hj hij
            · have hje : j = slots.length := by
                have hlt := (List.getElem?_eq_some_iff.mp hj).1
                simp [slots'] at hlt; omega
              subst hje; simp [slots'] at hj; subst hj
              exact Or.inl (h.idle.slot_valid si (List.mem_of_getElem? hi)).2.2.2.2.2
          · have hie : i = slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hi).1
              simp [slots'] at hlt; omega
            subst hie; simp [slots'] at hi; subst hi
            have hj' : j < slots.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hj).1
              simp [slots'] at hlt; omega
            rw [List.getElem?_append_left hj'] at hj
            exact Or.inr (h.idle.slot_valid sj (List.mem_of_getElem? hj)).2.2.2.2.2
        slot_accounted := fun n hn1 hn2 => by
          rw [hbn'] at hn2
          by_cases hlt : n < b.toNat
          · obtain ⟨s, hso, h1, h2⟩ := h.idle.slot_accounted n hn1 hlt
            exact ⟨s, List.mem_append_left _ hso, h1, h2⟩
          · exact ⟨newSlot, List.mem_append_right _ List.mem_cons_self,
              by simp only [newSlot]; omega, by simp only [newSlot]; omega⟩
        slot_live := fun s hs loc hlk => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · exact hlive_frame s loc hso hlk (Or.inl (h.idle.slot_valid s hso).2.2.2.2.2)
          · cases hlk
        placed := fun loc r m bd hcl' => by
          obtain ⟨hm, s, hso, hlk⟩ := h.idle.placed loc r m bd hcl'
          exact ⟨hm, s, List.mem_append_left _ hso, hlk⟩
        slot_pending := fun s hs loc suf pred hpk => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · exact h.idle.slot_pending s hso loc suf pred hpk
          · cases hpk
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := fun s hs loc suf pred => by
          constructor
          · intro hpk
            simp only [slots', List.mem_append, List.mem_singleton] at hs
            rcases hs with hso | rfl
            · exact (h.idle.pending_exact s hso loc suf pred).mp hpk
            · cases hpk
          · rintro ⟨_, _, _, heq, _⟩; simp at heq
        free_exact := fun s hs => by
          simp only [slots', List.mem_append, List.mem_singleton] at hs
          rcases hs with hso | rfl
          · exact h.idle.free_exact s hso
          · simp [newSlot, hempty]
        free_distinct := halloc'.free_distinct
        free_placed := fun c a ha => by
          obtain ⟨s, hso, rfl, rfl, hfk⟩ := h.idle.free_placed c a ha
          exact ⟨s, List.mem_append_left _ hso, rfl, rfl, hfk⟩
        free_chains := halloc'.free_chains
        free_heads := halloc'.free_heads
        head_writable := halloc'.head_writable
        context_lower := h.idle.context_lower
        context_fit := h.idle.context_fit
        context_before := h.idle.context_before
      }
      bump_aligned := halloc'.bump_aligned
      bump_word := halloc'.bump_word
      limit_word := halloc'.limit_word
      bump_writable := halloc'.bump_writable
      arena_access := halloc'.arena_access
    }⟩

/-- **An allocation keeps every live cell's array kind** when it publishes no location: its
writes stay in the allocator's bytes and the fresh cell, apart from every live slot. -/
theorem arrKinds_of_alloc_same {nc : Bool} {H : Own.Heap nc} {addresses : AddressMap}
    {mem mem' : Memory} {external : Nat → Nat} {context base bump bump' limit : Word}
    {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {cls : Nat} {b : Word}
    (hstep : AllocStep bump lists cls b bump' lists')
    (hpost : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls y)) :
    ArrKindsPreserved H H addresses addresses mem mem' := by
  refine memFrame_arrKindsPreserved_of_live h (fun _ _ => rfl) hpost
    (fun l refs mode body _ hc => ⟨refs, mode, body, hc⟩) ?_
  intro slot l hsm hsk _ x hx1 hx2 ht
  have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
  have h16 := h.idle.slot_bytes_pos hsm
  rcases ht with hal | hcb
  · exact halloc.not_allocBytes h.toArrayAllocator x (by omega) (by omega) hal
  · obtain ⟨hcb1, hcb2⟩ := hcb
    have hdisj : slot.address.toNat + classBytes slot.cls ≤ b.toNat ∨
        b.toNat + classBytes cls ≤ slot.address.toNat := by
      rcases hstep with ⟨hhead, _, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
      · obtain ⟨sb, hsbM, rfl, rfl, hsbFree⟩ :=
          h.idle.free_placed cls b (by rw [hhead]; exact List.mem_cons_self)
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hsm
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hsbM
        have hneIdx : i1 ≠ i2 := by intro e; subst e; rw [hsbFree] at hsk; cases hsk
        exact h.idle.slot_disjoint i1 i2 slots[i1] slots[i2]
          (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2) hneIdx
      · left; exact (h.idle.slot_valid slot hsm).2.2.2.2.2
    rcases hdisj with hd | hd <;> omega

end IxCC.Cfg.Rc.Proof.Array.Cells

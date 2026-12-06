import IxCC.Rt.Rc.Gen.Proof.RecycleFrames

namespace IxCC.Rt.Rc.Gen

variable {nc : Bool}
open IxCC.Rt.Rc.Procs
open IxCC.Rt.Proof
open Lir

theorem ReleaseInvariant.recycle_tail_frame
    {heap : Own.Heap nc} {addresses mem external current top tail context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external current (top :: tail)
      context base bump limit slots lists)
    {parent : Slot} (hp : parent ∈ slots) (ha : parent.address = top.address)
    (oldHead : Word) {frame : CursorFrame} (hm : frame ∈ tail) :
    ObjectFrame mem (recycleParent mem context (UInt64.ofNat parent.cls) parent.address oldHead)
      frame.address (cellBytesOf frame.original.ctor) := by
  obtain ⟨earlier, later, he⟩ := List.mem_iff_append.mp hm
  obtain ⟨slot, hs, had, hc, hk⟩ := h.cursors_placed (top :: earlier) frame later (by simp [he])
  have hn : top.address ∉ tail.map CursorFrame.address := by
    have hd := h.cursor_distinct
    simp only [List.map_cons, List.nodup_cons] at hd
    exact hd.1
  have hne : slot ≠ parent := by
    intro eq
    have heq : frame.address = top.address := had.symm.trans ((congrArg Slot.address eq).trans ha)
    apply hn
    exact List.mem_map.mpr ⟨frame, hm, heq⟩
  have hf := h.recycle_slot_frame hp hs hne oldHead
  simpa only [had, hc, cellBytesOf] using hf

theorem ReleaseInvariant.recycle_cursors
    {heap : Own.Heap nc} {addresses mem external current top tail context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external current (top :: tail)
      context base bump limit slots lists)
    {parent : Slot} (hp : parent ∈ slots) (ha : parent.address = top.address)
    (oldHead : Word) :
    CursorChain addresses heap
      (recycleParent mem context (UInt64.ofNat parent.cls) parent.address oldHead) tail := by
  apply h.cursors.2.2.2.frame
  intro frame hm
  exact h.recycle_tail_frame hp ha oldHead hm



end IxCC.Rt.Rc.Gen

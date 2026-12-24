import IxCC.Rt.Rc.Gen.Proof.AdvanceFrames
import IxCC.Rt.Rc.Gen.Proof.RecycleFrames
import IxCC.Rt.Rc.Gen.Proof.ResumeStep

namespace IxCC.Rt.Rc.Gen

variable {nc : Bool}
open IxCC.Rt.Rc.Procs
open IxCC.Rt.Proof
open Lir

theorem ReleaseInvariant.advance_tail_frame
    {heap : Own.Heap nc} {addresses mem external current top tail context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external current (top :: tail)
      context base bump limit slots lists)
    {parent : Slot} (hp : parent ∈ slots) (ha : parent.address = top.address)
    (remaining : Word) {frame : CursorFrame} (hm : frame ∈ tail) :
    ObjectFrame mem (resumeParent mem parent.address remaining)
      frame.address (cellBytesOf frame.original.ctor) := by
  obtain ⟨earlier, later, he⟩ := List.mem_iff_append.mp hm
  obtain ⟨slot, hs, had, hc, hk⟩ := h.cursors_placed (top :: earlier) frame later (by simp [he])
  have hn : top.address ∉ tail.map CursorFrame.address := by
    have hd := h.cursor_distinct
    simp only [List.map_cons, List.nodup_cons] at hd
    exact hd.1
  have hne : slot ≠ parent := by
    intro eq
    apply hn
    exact List.mem_map.mpr ⟨frame, hm, had.symm.trans ((congrArg Slot.address eq).trans ha)⟩
  have hf := h.advance_slot_frame hp hs hne remaining
  simpa only [had, hc, cellBytesOf] using hf

theorem ReleaseInvariant.advance_cursors
    {heap : Own.Heap nc} {addresses mem external current top tail context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external current (top :: tail)
      context base bump limit slots lists)
    {parent : Slot} (hp : parent ∈ slots) (ha : parent.address = top.address)
    (hv : top.visited < top.original.ctor.nobj) :
    CursorChain addresses heap
      (resumeParent mem parent.address (UInt64.ofNat (top.original.ctor.nobj-top.visited)))
      (advanceFrame top :: tail) := by
  refine ⟨h.cursors.1, ?_, h.cursors.2.2.1, ?_⟩
  · simpa only [ha, advanceFrame] using h.cursors.2.1.advance hv h.cursors.2.2.1
  · apply h.cursors.2.2.2.frame
    intro frame hm
    exact h.advance_tail_frame hp ha _ hm



end IxCC.Rt.Rc.Gen

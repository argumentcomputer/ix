import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamStringSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashCallerSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamBitVecSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamByteSound

/-! Assemble the 31 implementation certificates for the linked program. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Lower (funName)
open StreamElimStageB
open StructuredEntry (functionsOnly)

set_option maxHeartbeats 1200000 in
theorem guardedLinked_of_check {l : Driver.TypedLinked} (h : checkLinked l = true) :
    GuardedLinked l := by
  simp only [checkLinked, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨ids, hp, hb, hg, hc⟩ := h
  refine Or.inr ⟨911, _, _, ScalarEncoder.pins_of_check hp, hg, hb, ?_⟩
  intro lp run desc hr hf hd _
  simp only [hr, hf, hd, Bool.and_eq_true, Option.any_eq_true, and_assoc] at hc
  obtain ⟨mem, ⟨spec, hs, hh⟩, hc, hstr, hi, ht, hu, he, hcrumb, hl, hn⟩ := hc
  refine guardedImplementations_of_checkedHash (by rw [ids]; decide) hs (by rw [ids]; decide)
    hh (CodecCheck.all_of_check _ hc) ?_
  intro g hmem ha hb'
  refine ⟨?_, ?_⟩
  · simpa only [List.any_eq_true, beq_iff_eq] using List.all_eq_true.mp mem g hmem
  obtain ⟨scalar, size, last, eq, append⟩ :=
    StringCheck.of_check (checkedHash hh) TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible hstr
  have hhash := (StreamHashWords.check_components (F := Driver.F) hh).1
  simp only [CodecCheck.checkAll, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  rw [hc.2.1] at hb'
  have outside : funName g ∉ (CodecCheck.specs (functionsOnly l.firWork)).map (·.fnName) := by
    intro h
    obtain ⟨sp, hsp, heq⟩ := List.mem_map.mp h
    exact hb' sp hsp heq.symm
  rw [ids] at hmem
  simp only [pinnedIds, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (ByteCheck.of_check he)
  · exact (ha hhash).elim
  · exact (outside (List.getElem_mem (n := 0) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 1) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 2) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 3) (by simp [CodecCheck.specs]))).elim
  · exact .inl (HashCallerCheck.of_check hh hl)
  · exact .inl (HashCallerCheck.of_check hh hn)
  · exact .inl (ByteCheck.of_check hcrumb)
  · exact (outside (List.getElem_mem (n := 4) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 5) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 6) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 7) (by simp [CodecCheck.specs]))).elim
  · exact (outside (List.getElem_mem (n := 8) (by simp [CodecCheck.specs]))).elim
  · exact .inl (BitVecCheck.core774 _ ht)
  · exact .inl (BitVecCheck.core775 _ hu)
  · exact .inl (IntCheck.of_check _ hi 850 (by decide))
  · exact .inl (IntCheck.of_check _ hi 851 (by decide))
  · exact .inl size
  · exact .inl last
  · exact .inl (IntCheck.of_check _ hi 854 (by decide))
  · exact .inl (IntCheck.of_check _ hi 855 (by decide))
  · exact .inl (IntCheck.of_check _ hi 856 (by decide))
  · exact .inl (IntCheck.of_check _ hi 857 (by decide))
  · exact .inl (IntCheck.of_check _ hi 858 (by decide))
  · exact .inl (IntCheck.of_check _ hi 859 (by decide))
  · exact .inl (IntCheck.of_check _ hi 860 (by decide))
  · exact .inl (IntCheck.of_check _ hi 861 (by decide))
  · exact .inl eq
  · exact .inr ⟨rfl, scalar⟩
  · exact .inl append

end IxCC.AiurBackend.StreamBindings

/-- info: 'IxCC.AiurBackend.StreamBindings.guardedLinked_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.StreamBindings.guardedLinked_of_check

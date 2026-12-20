import IxVM_A_Refinement.Ordinary.PrefixMatch

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)

set_option autoImplicit false
set_option maxHeartbeats 3600000

private theorem orderedList :
    ∀ (inds : List Ixon.Inductive) (xs : List Ixon.MutConst),
      (∀ (i : Nat) (ind : Ixon.Inductive), inds[i]? = some ind →
        ∃ r, xs[i]? = some (.recr r) ∧ recShape r = indShape ind) →
      (classShapesAt xs).take inds.length = inds.map indShape
  | [], _, _ => rfl
  | i :: _, [], every => by
    obtain ⟨_, mem, _⟩ := every 0 i rfl
    cases mem
  | i :: inds, x :: xs, every => by
    obtain ⟨r, mem, eq⟩ := every 0 i rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at mem
    subst x
    have rest := orderedList inds xs (fun j ind slot => every (j + 1) ind (by simpa using slot))
    change (recShape r :: classShapesAt xs).take (inds.length + 1) = indShape i :: inds.map indShape
    rw [List.take_succ_cons, eq, rest]

theorem Aligned.originals {calls : List (Call F)} {b : ByteAddr} {block flat off : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms rs : Array Ixon.MutConst} {inds : List Ixon.Inductive}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (members : ms.toList = inds.map .indc)
    (only : ∀ m ∈ rs.toList, ∃ r, m = .recr r)
    (alignment : Aligned calls b block flat off rs) :
    (classShapesAt rs.toList).take ms.size = inds.map indShape ∧
    ∃ entries endHeap, OriginalPrefix calls b endHeap ms.size entries ∧
      Generated calls b block flat off entries endHeap ∧ entries.length = rs.size := by
  obtain ⟨entries, endHeap, generated, count, selected⟩ := alignment
  have primary : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind := by
    intro m hit
    rw [members] at hit
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hit
    exact ⟨i, rfl⟩
  have ordered := Generated.prefix unique hashed key read shape small primary generated
  refine ⟨?_, entries, endHeap, ordered, generated, count⟩
  obtain ⟨front, aux, split, sizeFront, anchors, _⟩ := ordered
  have size : ms.size = inds.length := by
    have len := congrArg List.length members
    simpa only [Array.length_toList, List.length_map] using len
  rw [size]
  apply orderedList
  intro i ind atI
  have lt := (List.getElem?_eq_some_iff.mp atI).1
  have phys : ms[i]? = some (.indc ind) := by
    rw [← Array.getElem?_toList, members, List.getElem?_map, atI]
    rfl
  have early : i < front.length := by omega
  have entry := List.getElem?_eq_getElem early
  have inAll : entries[i]? = some front[i] := by
    rw [split, List.getElem?_append_left early]
    exact entry
  have inRange : i < rs.size := by rw [← count, split, List.length_append]; omega
  obtain ⟨r, eq⟩ := only rs[i] (Array.mem_toList_iff.mpr (Array.getElem_mem inRange))
  have slot := Array.getElem?_eq_getElem inRange
  rw [eq] at slot
  obtain ⟨_, same, target⟩ := selected i r slot
  have exactItem := Option.some.inj (same.symm.trans inAll)
  subst exactItem
  exact ⟨r, by rwa [Array.getElem?_toList],
    originalShape unique hashed key read shape small phys (anchors i _ entry) target⟩

end IxVM_A.Ordinary

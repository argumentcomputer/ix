import IxCCAiur.Compression.Refine.Core

/-! # Lists in the heap: length bound and decoding (`Refine.Rep.Lists`)

The mirror's lists are monomorphic inductives (`StarkWire.U64List`, `ShardProofList`, …); the
deployed lists are `Lists::List<T>` linked lists in the heap, related by
`Aiur.Library.List.RepList` through `toL` (the elements of a mirror list). This file supplies:

* `toL` / `ofL` for every mirror list type of the batch proof and the system key, with
  `ofL_toL`;
* `RepLinkedList.length_lt`: a represented list has fewer elements than the heap has cells (the
  cells of its nodes are pairwise distinct);
* `decList`: a total, fuel-bounded decoder of linked lists, and `decList_sound`: with fuel
  `h.length` it returns the represented list. -/

set_option autoImplicit false

namespace Refine
open StarkWire

/-- The elements of a mirror list. -/
def _root_.StarkWire.U64List3.toL : StarkWire.U64List3 → List U64ListList
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.U64List3.ofL : List U64ListList → StarkWire.U64List3
  | [] => .nil
  | x :: xs => .cons x (StarkWire.U64List3.ofL xs)

@[simp] theorem _root_.StarkWire.U64List3.ofL_toL : ∀ xs : StarkWire.U64List3, StarkWire.U64List3.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.U64List3.toL, StarkWire.U64List3.ofL, StarkWire.U64List3.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.DigestBytesList.toL : StarkWire.DigestBytesList → List DigestBytes
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.DigestBytesList.ofL : List DigestBytes → StarkWire.DigestBytesList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.DigestBytesList.ofL xs)

@[simp] theorem _root_.StarkWire.DigestBytesList.ofL_toL : ∀ xs : StarkWire.DigestBytesList, StarkWire.DigestBytesList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.DigestBytesList.toL, StarkWire.DigestBytesList.ofL, StarkWire.DigestBytesList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.MerkleCapList.toL : StarkWire.MerkleCapList → List DigestBytesList
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.MerkleCapList.ofL : List DigestBytesList → StarkWire.MerkleCapList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.MerkleCapList.ofL xs)

@[simp] theorem _root_.StarkWire.MerkleCapList.ofL_toL : ∀ xs : StarkWire.MerkleCapList, StarkWire.MerkleCapList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.MerkleCapList.toL, StarkWire.MerkleCapList.ofL, StarkWire.MerkleCapList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.ExtGlList.toL : StarkWire.ExtGlList → List ExtGl
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.ExtGlList.ofL : List ExtGl → StarkWire.ExtGlList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.ExtGlList.ofL xs)

@[simp] theorem _root_.StarkWire.ExtGlList.ofL_toL : ∀ xs : StarkWire.ExtGlList, StarkWire.ExtGlList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.ExtGlList.toL, StarkWire.ExtGlList.ofL, StarkWire.ExtGlList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.ExtGlListList.toL : StarkWire.ExtGlListList → List ExtGlList
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.ExtGlListList.ofL : List ExtGlList → StarkWire.ExtGlListList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.ExtGlListList.ofL xs)

@[simp] theorem _root_.StarkWire.ExtGlListList.ofL_toL : ∀ xs : StarkWire.ExtGlListList, StarkWire.ExtGlListList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.ExtGlListList.toL, StarkWire.ExtGlListList.ofL, StarkWire.ExtGlListList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.OpenedRound.toL : StarkWire.OpenedRound → List ExtGlListList
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.OpenedRound.ofL : List ExtGlListList → StarkWire.OpenedRound
  | [] => .nil
  | x :: xs => .cons x (StarkWire.OpenedRound.ofL xs)

@[simp] theorem _root_.StarkWire.OpenedRound.ofL_toL : ∀ xs : StarkWire.OpenedRound, StarkWire.OpenedRound.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.OpenedRound.toL, StarkWire.OpenedRound.ofL, StarkWire.OpenedRound.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.BatchMultiOpeningList.toL : StarkWire.BatchMultiOpeningList → List BatchMultiOpening
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.BatchMultiOpeningList.ofL : List BatchMultiOpening → StarkWire.BatchMultiOpeningList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.BatchMultiOpeningList.ofL xs)

@[simp] theorem _root_.StarkWire.BatchMultiOpeningList.ofL_toL : ∀ xs : StarkWire.BatchMultiOpeningList, StarkWire.BatchMultiOpeningList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.BatchMultiOpeningList.toL, StarkWire.BatchMultiOpeningList.ofL, StarkWire.BatchMultiOpeningList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.CommitPhaseMultiStepList.toL : StarkWire.CommitPhaseMultiStepList → List CommitPhaseMultiStep
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.CommitPhaseMultiStepList.ofL : List CommitPhaseMultiStep → StarkWire.CommitPhaseMultiStepList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.CommitPhaseMultiStepList.ofL xs)

@[simp] theorem _root_.StarkWire.CommitPhaseMultiStepList.ofL_toL : ∀ xs : StarkWire.CommitPhaseMultiStepList, StarkWire.CommitPhaseMultiStepList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.CommitPhaseMultiStepList.toL, StarkWire.CommitPhaseMultiStepList.ofL, StarkWire.CommitPhaseMultiStepList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.ShardProofList.toL : StarkWire.ShardProofList → List ShardProof
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.ShardProofList.ofL : List ShardProof → StarkWire.ShardProofList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.ShardProofList.ofL xs)

@[simp] theorem _root_.StarkWire.ShardProofList.ofL_toL : ∀ xs : StarkWire.ShardProofList, StarkWire.ShardProofList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.ShardProofList.toL, StarkWire.ShardProofList.ofL, StarkWire.ShardProofList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.ShardHeaderList.toL : StarkWire.ShardHeaderList → List ShardHeader
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.ShardHeaderList.ofL : List ShardHeader → StarkWire.ShardHeaderList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.ShardHeaderList.ofL xs)

@[simp] theorem _root_.StarkWire.ShardHeaderList.ofL_toL : ∀ xs : StarkWire.ShardHeaderList, StarkWire.ShardHeaderList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.ShardHeaderList.toL, StarkWire.ShardHeaderList.ofL, StarkWire.ShardHeaderList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.BatchMessageList.toL : StarkWire.BatchMessageList → List BatchMessage
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.BatchMessageList.ofL : List BatchMessage → StarkWire.BatchMessageList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.BatchMessageList.ofL xs)

@[simp] theorem _root_.StarkWire.BatchMessageList.ofL_toL : ∀ xs : StarkWire.BatchMessageList, StarkWire.BatchMessageList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.BatchMessageList.toL, StarkWire.BatchMessageList.ofL, StarkWire.BatchMessageList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.SysNodeList.toL : StarkWire.SysNodeList → List SysNode
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.SysNodeList.ofL : List SysNode → StarkWire.SysNodeList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.SysNodeList.ofL xs)

@[simp] theorem _root_.StarkWire.SysNodeList.ofL_toL : ∀ xs : StarkWire.SysNodeList, StarkWire.SysNodeList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.SysNodeList.toL, StarkWire.SysNodeList.ofL, StarkWire.SysNodeList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.SysLookupList.toL : StarkWire.SysLookupList → List SysLookup
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.SysLookupList.ofL : List SysLookup → StarkWire.SysLookupList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.SysLookupList.ofL xs)

@[simp] theorem _root_.StarkWire.SysLookupList.ofL_toL : ∀ xs : StarkWire.SysLookupList, StarkWire.SysLookupList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.SysLookupList.toL, StarkWire.SysLookupList.ofL, StarkWire.SysLookupList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.SysCircuitList.toL : StarkWire.SysCircuitList → List SysCircuit
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.SysCircuitList.ofL : List SysCircuit → StarkWire.SysCircuitList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.SysCircuitList.ofL xs)

@[simp] theorem _root_.StarkWire.SysCircuitList.ofL_toL : ∀ xs : StarkWire.SysCircuitList, StarkWire.SysCircuitList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.SysCircuitList.toL, StarkWire.SysCircuitList.ofL, StarkWire.SysCircuitList.ofL_toL xs]

/-- The elements of a mirror list. -/
def _root_.StarkWire.OptIdxList.toL : StarkWire.OptIdxList → List OptIdx
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror list of some elements. -/
def _root_.StarkWire.OptIdxList.ofL : List OptIdx → StarkWire.OptIdxList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.OptIdxList.ofL xs)

@[simp] theorem _root_.StarkWire.OptIdxList.ofL_toL : ∀ xs : StarkWire.OptIdxList, StarkWire.OptIdxList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.OptIdxList.toL, StarkWire.OptIdxList.ofL, StarkWire.OptIdxList.ofL_toL xs]

/-- The mirror list of some elements. -/
def _root_.StarkWire.U64List.ofL : List U64Bytes → StarkWire.U64List
  | [] => .nil
  | x :: xs => .cons x (StarkWire.U64List.ofL xs)

@[simp] theorem _root_.StarkWire.U64List.ofL_toL : ∀ xs : StarkWire.U64List, StarkWire.U64List.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.U64List.toL, StarkWire.U64List.ofL, StarkWire.U64List.ofL_toL xs]

/-- The mirror list of some elements. -/
def _root_.StarkWire.U64ListList.ofL : List U64List → StarkWire.U64ListList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.U64ListList.ofL xs)

@[simp] theorem _root_.StarkWire.U64ListList.ofL_toL : ∀ xs : StarkWire.U64ListList, StarkWire.U64ListList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.U64ListList.toL, StarkWire.U64ListList.ofL, StarkWire.U64ListList.ofL_toL xs]

/-- The mirror list of some elements. -/
def _root_.StarkWire.NatList.ofL : List Nat → StarkWire.NatList
  | [] => .nil
  | x :: xs => .cons x (StarkWire.NatList.ofL xs)

@[simp] theorem _root_.StarkWire.NatList.ofL_toL : ∀ xs : StarkWire.NatList, StarkWire.NatList.ofL xs.toL = xs
  | .nil => rfl
  | .cons x xs => by simp only [StarkWire.NatList.toL, StarkWire.NatList.ofL, StarkWire.NatList.ofL_toL xs]

/-! ## Linked lists in the heap -/

section
variable {F : Type}
open Aiur

/-- Two linked lists at one pointer have the same length: the nodes are read off the heap. -/
theorem RepLinkedList.length_eq {α β : Type} {e n c : String}
    {R : Heap F → α → SourceValue F → Prop} {R' : Heap F → β → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {ys : List β} {p : SourceValue F}
    (hx : RepLinkedList e n c R h xs p) (hy : RepLinkedList e n c R' h ys p) :
    xs.length = ys.length := by
  induction hx generalizing ys with
  | nil cell =>
    cases hy with
    | nil _ => rfl
    | cons cell' _ _ => rw [cell] at cell'; simp at cell'
  | cons cell _ _ ih =>
    cases hy with
    | nil cell' => rw [cell] at cell'; simp at cell'
    | cons cell' _ tl =>
      rw [cell] at cell'
      simp only [Option.some.injEq, Value.construct.injEq, List.cons.injEq, and_true,
        true_and] at cell'
      obtain ⟨-, rfl⟩ := cell'
      simp [ih tl]

/-- The node cells of a linked list: pairwise distinct heap addresses, one per node. -/
theorem RepLinkedList.addrs {α : Type} {e n c : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {xs : List α} {p : SourceValue F}
    (hx : RepLinkedList e n c R h xs p) :
    ∃ addrs : List Nat, addrs.length = xs.length + 1 ∧ addrs.Nodup ∧
      ∀ a ∈ addrs, a < h.length ∧ ∃ ys : List α, ys.length ≤ xs.length ∧
        RepLinkedList e n c R h ys (.ptr (.enum e) a) := by
  induction hx with
  | @nil addr cell =>
    refine ⟨[addr], rfl, List.nodup_singleton _, ?_⟩
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨(List.getElem?_eq_some_iff.1 cell).1, [], le_refl _, .nil cell⟩
  | @cons x xs addr headVal tailPtr cell headRep tailRep ih =>
    obtain ⟨as, hl, hnd, hall⟩ := ih
    refine ⟨addr :: as, by simp [hl], List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · intro hmem
      obtain ⟨_, ys, hle, hys⟩ := hall addr hmem
      have := RepLinkedList.length_eq (RepLinkedList.cons cell headRep tailRep) hys
      simp only [List.length_cons] at this
      omega
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨(List.getElem?_eq_some_iff.1 cell).1, x :: xs, le_refl _,
          .cons cell headRep tailRep⟩
      · obtain ⟨hlt, ys, hle, hys⟩ := hall a ha
        exact ⟨hlt, ys, by simp only [List.length_cons]; omega, hys⟩

/-- **A represented linked list is shorter than the heap**: its node cells are distinct. -/
theorem RepLinkedList.length_lt {α : Type} {e n c : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {xs : List α} {p : SourceValue F}
    (hx : RepLinkedList e n c R h xs p) : xs.length < h.length := by
  obtain ⟨as, hl, hnd, hall⟩ := RepLinkedList.addrs hx
  have sub : as ⊆ List.range h.length := fun a ha => List.mem_range.2 (hall a ha).1
  have := (hnd.subperm sub).length_le
  rw [List.length_range] at this
  omega

/-- **The decoder of a linked list** with element decoder `dec`, following at most `fuel`
cells. -/
def decList {α : Type} (dec : SourceValue F → Option α) (h : Heap F) :
    Nat → SourceValue F → Option (List α)
  | 0, _ => none
  | fuel + 1, v =>
    match v with
    | .ptr _ a =>
      match h[a]? with
      | some (.construct _ ctor args) =>
        if ctor = "Nil" then some []
        else
          match args with
          | [hd, tl] =>
            match dec hd, decList dec h fuel tl with
            | some x, some xs => some (x :: xs)
            | _, _ => none
          | _ => none
      | _ => none
    | _ => none

theorem decList_sound_fuel {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {dec : SourceValue F → Option α} {h : Heap F}
    (hdec : ∀ {x : α} {v : SourceValue F}, R h x v → dec v = some x)
    {xs : List α} {p : SourceValue F}
    (hx : Aiur.Library.List.RepList e R h xs p) :
    ∀ fuel, xs.length < fuel → decList dec h fuel p = some xs := by
  induction hx with
  | nil cell =>
    intro fuel hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [decList, cell]
  | cons cell headRep _ ih =>
    intro fuel hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    simp [decList, cell, hdec headRep, ih k (by omega)]

/-- **Decoding is sound**: with fuel `h.length`, `decList` returns the represented list. -/
theorem decList_sound {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {dec : SourceValue F → Option α} {h : Heap F}
    (hdec : ∀ {x : α} {v : SourceValue F}, R h x v → dec v = some x)
    {xs : List α} {p : SourceValue F}
    (hx : Aiur.Library.List.RepList e R h xs p) :
    decList dec h h.length p = some xs :=
  decList_sound_fuel hdec hx _ (RepLinkedList.length_lt hx)

end

end Refine

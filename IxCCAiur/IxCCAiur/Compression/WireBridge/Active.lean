import IxCCAiur.Compression.WireBridge.Key
import IxCCAiur.Compression.WireBridge.Batch

/-! # Activation bitmaps as lists (`WireBridge.Active`)

CertiFRI quantifies over the circuits a shard activates through `activeIndices active`, the set
positions of the bitmap in increasing order, paired with their rank by `zipIdx`. The mirror walks
the circuits, the bitmap and the per-active-circuit data together. `actList` and `actAll` are
the list recursions in between: `activeIndices a = actList a.toList 0`
(`activeIndices_eq`), and a check of every pair (circuit, rank) is `actAll`
(`zipIdx_all_eq_actAll`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The set positions of `bs`, offset by `i`. -/
def actList : List Bool → Nat → List Nat
  | [], _ => []
  | b :: bs, i => if b then i :: actList bs (i + 1) else actList bs (i + 1)

/-- `P ci pos` for every set position `ci` (offset by `i`) of `bs` and its rank `pos` (offset by
`p`). -/
def actAll (P : Nat → Nat → Bool) : List Bool → Nat → Nat → Bool
  | [], _, _ => true
  | b :: bs, i, p => if b then P i p && actAll P bs (i + 1) (p + 1) else actAll P bs (i + 1) p

theorem filter_range'_eq : ∀ (l : List Bool) (i : Nat) (g : Nat → Bool),
    (∀ j, j < l.length → g (i + j) = l.getD j false) →
    (List.range' i l.length).filter g = actList l i
  | [], _, _, _ => rfl
  | b :: bs, i, g, hg => by
    rw [List.length_cons, List.range'_succ, List.filter_cons]
    have h0 : g i = b := by simpa using hg 0 (by simp)
    have ih := filter_range'_eq bs (i + 1) g (fun j hj => by
      have := hg (j + 1) (by simp; omega)
      rw [show i + (j + 1) = i + 1 + j by omega] at this
      simpa using this)
    rw [h0, ih]
    cases b <;> rfl

theorem activeIndices_eq (a : Array Bool) : activeIndices a = actList a.toList 0 := by
  unfold activeIndices
  rw [List.range_eq_range', ← Array.length_toList]
  refine filter_range'_eq a.toList 0 _ (fun j hj => ?_)
  rw [Nat.zero_add, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

theorem zipIdx_all_eq_actAll (P : Nat → Nat → Bool) : ∀ (l : List Bool) (i p : Nat),
    ((actList l i).zipIdx p).all (fun x => P x.1 x.2) = actAll P l i p
  | [], _, _ => rfl
  | b :: bs, i, p => by
    cases b
    · simp only [actList, actAll, Bool.false_eq_true, ↓reduceIte]
      exact zipIdx_all_eq_actAll P bs (i + 1) p
    · simp only [actList, actAll, ↓reduceIte, List.zipIdx_cons, List.all_cons]
      rw [zipIdx_all_eq_actAll P bs (i + 1) (p + 1)]

theorem actAll_congr {P Q : Nat → Nat → Bool} : ∀ (l : List Bool) (i p : Nat),
    (∀ j p', j < l.length → P (i + j) p' = Q (i + j) p') → actAll P l i p = actAll Q l i p
  | [], _, _, _ => rfl
  | b :: bs, i, p, h => by
    have h0 : ∀ p', P i p' = Q i p' := fun p' => by simpa using h 0 p' (by simp)
    have ih := actAll_congr (P := P) (Q := Q) bs (i + 1)
    have hrest : ∀ j p', j < bs.length → P (i + 1 + j) p' = Q (i + 1 + j) p' := fun j p' hj => by
      have := h (j + 1) p' (by simp; omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    cases b
    · simp only [actAll, Bool.false_eq_true, ↓reduceIte]; exact ih p hrest
    · simp only [actAll, ↓reduceIte, h0, ih (p + 1) hrest]

/-- The bits of a mirror bitmap: `BitRel` elementwise. -/
theorem bitRel_list_eq : ∀ {ns : List Nat} {bs : List Bool}, LRel BitRel ns bs →
    ns = bs.map (fun b => if b then 1 else 0)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [List.map_cons, h.1, bitRel_list_eq h.2]

/-- The element at `i` and the suffix after it, from the suffix at `i`. -/
theorem drop_eq_cons {α : Type} : ∀ {l : List α} {i : Nat} {x : α} {rest : List α} (d : α),
    l.drop i = x :: rest → l.getD i d = x ∧ l.drop (i + 1) = rest
  | [], i, _, _, _, h => by simp at h
  | y :: ys, 0, x, rest, _, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ :: ys, i + 1, x, rest, d, h => by
    simp only [List.drop_succ_cons] at h
    simpa using drop_eq_cons (l := ys) d h

theorem drop_eq_nil_le {α : Type} {l : List α} {i : Nat} (h : l.drop i = []) : l.length ≤ i := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  omega

theorem natListToList_length : ∀ l : NatList, (natListToList l).length = natListLen l
  | .nil => rfl
  | .cons _ rest => by
    simp only [natListToList, List.length_cons, natListLen, natListToList_length rest]; omega

theorem extGlListToList_length : ∀ l : ExtGlList, (extGlListToList l).length = extGlListLen l
  | .nil => rfl
  | .cons _ rest => by
    simp only [extGlListToList, List.length_cons, extGlListLen, extGlListToList_length rest]
    omega

theorem sysCircuitListToList_length :
    ∀ l : SysCircuitList, (sysCircuitListToList l).length = sysCircuitListLen l
  | .nil => rfl
  | .cons _ rest => by
    simp only [sysCircuitListToList, List.length_cons, sysCircuitListLen,
      sysCircuitListToList_length rest]
    omega

/-- A row of extension elements has the length of the array it is related to. -/
theorem extListRel_len {x : ExtGlList} {a : Array GoldilocksExt3} (h : ExtListRel x a) :
    extGlListLen x = a.size := by
  rw [← extGlListToList_length, h.length_eq, Array.length_toList]

/-- The preprocessed indices of a checked key have one entry per circuit. -/
theorem indices_size_of_check {k : Key} (h : k.check = true) :
    k.preprocessedIndices.size = k.circuits.size := by
  have ht : k.trailerOk = true := by
    simp only [Key.check, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · exact absurd h (by decide)
    · simp only [Bool.and_eq_true] at h
      exact h.2
  simp only [Key.trailerOk] at ht
  split at ht
  · exact absurd ht (by decide)
  · rename_i hsz; simpa using hsz

theorem decodeKey_check {b : ByteArray} {k : Key} (h : decodeKey b = some k) : k.check = true := by
  unfold decodeKey at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- The system of a key: its circuits and its indices. -/
theorem buildSystem_fields {k : Key} {n : Nat} {sys : System Goldilocks Digest}
    (h : k.buildSystem n = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
      sys.preprocessedIndices = k.preprocessedIndices := by
  unfold Key.buildSystem at h
  split at h
  · cases h
  · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl⟩

theorem toPinnedSystem_fields {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
      sys.preprocessedIndices = k.preprocessedIndices := by
  unfold Key.toPinnedSystem at h
  split at h
  · exact buildSystem_fields h
  · cases h

/-- Circuit `ci` of a key's system is the key's circuit `ci`. -/
theorem circuits_getD_map {k : Key} {ci : Nat} (hci : ci < k.circuits.size) :
    (k.circuits.map KeyCircuit.toCircuit).getD ci default = (k.circuits.getD ci default).toCircuit := by
  simp [Array.getD_eq_getD_getElem?, hci]

end WireBridge

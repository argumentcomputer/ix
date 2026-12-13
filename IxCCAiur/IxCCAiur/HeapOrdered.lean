import Aiur.Memory

/-! # Address-ordered heap values

`HeapOrdered h bound v`: every pointer of `v` reachable without crossing another pointer is
below `bound` and stored in `h`, and the stored value is itself ordered below that pointer's
address. This is the pointer discipline of `InlineFuseProof.ValOk` without types. Values built
by `store`, which appends at `h.length` after the stored value's own pointers exist, satisfy it
at `bound = h.length`, and it survives further stores (`HeapOrdered.mono`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.HeapOrdered

open Aiur

variable {F : Type}

def HeapOrdered (h : Heap F) (bound : Nat) : SourceValue F → Prop
  | .ptr _ addr => ∃ (_ : addr < bound) (w : SourceValue F), h[addr]? = some w ∧ HeapOrdered h addr w
  | .tuple vs => ∀ v ∈ vs, HeapOrdered h bound v
  | .construct _ _ vs => ∀ v ∈ vs, HeapOrdered h bound v
  | .field _ => True
termination_by v => (bound, sizeOf v)
decreasing_by
  all_goals simp_wf
  · left; assumption
  · right
    have h1 := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega
  · right
    have h1 := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega

/-- Ordering survives appending to the heap. -/
theorem HeapOrdered.mono {h h' : Heap F} (hpre : h <+: h') :
    ∀ (bound : Nat) (v : SourceValue F), HeapOrdered h bound v → HeapOrdered h' bound v
  | bound, .ptr t addr, hv => by
    unfold HeapOrdered at hv ⊢
    obtain ⟨hlt, w, hw, hrec⟩ := hv
    have hlen : addr < h.length := (List.getElem?_eq_some_iff.mp hw).1
    refine ⟨hlt, w, ?_, HeapOrdered.mono hpre addr w hrec⟩
    obtain ⟨t, rfl⟩ := hpre
    rw [List.getElem?_append_left hlen]
    exact hw
  | bound, .tuple vs, hv => by
    unfold HeapOrdered at hv ⊢
    intro v hm
    exact HeapOrdered.mono hpre bound v (hv v hm)
  | bound, .construct _ _ vs, hv => by
    unfold HeapOrdered at hv ⊢
    intro v hm
    exact HeapOrdered.mono hpre bound v (hv v hm)
  | _, .field _, _ => by unfold HeapOrdered; trivial
termination_by bound v => (bound, sizeOf v)
decreasing_by
  all_goals simp_wf
  · left; assumption
  · right
    have h1 := List.sizeOf_lt_of_mem hm
    omega
  · right
    have h1 := List.sizeOf_lt_of_mem hm
    omega

/-- Ordering weakens to any larger bound. -/
theorem HeapOrdered.le {h : Heap F} :
    ∀ {b b' : Nat} (v : SourceValue F), b ≤ b' → HeapOrdered h b v → HeapOrdered h b' v
  | b, b', .ptr t addr, hle, hv => by
    unfold HeapOrdered at hv ⊢
    obtain ⟨hlt, w, hw, hrec⟩ := hv
    exact ⟨Nat.lt_of_lt_of_le hlt hle, w, hw, hrec⟩
  | b, b', .tuple vs, hle, hv => by
    unfold HeapOrdered at hv ⊢
    intro v hm
    exact HeapOrdered.le v hle (hv v hm)
  | b, b', .construct _ _ vs, hle, hv => by
    unfold HeapOrdered at hv ⊢
    intro v hm
    exact HeapOrdered.le v hle (hv v hm)
  | _, _, .field _, _, _ => by unfold HeapOrdered; trivial

/-- Values without pointers are ordered at every bound. -/
theorem HeapOrdered.field {h : Heap F} (b : Nat) (x : F) : HeapOrdered h b (.field x) := by
  unfold HeapOrdered; trivial

/-- A stored value is ordered below its own address when it is ordered at the heap length at
the time of the store. -/
theorem HeapOrdered.ptr_snoc {h : Heap F} {w : SourceValue F} (t : Ty)
    (hw : HeapOrdered h h.length w) {b : Nat} (hb : h.length < b) :
    HeapOrdered (h ++ [w]) b (.ptr t h.length) := by
  unfold HeapOrdered
  exact ⟨hb, w, by simp, hw.mono (List.prefix_append _ _) _ _⟩

/-- Spine ordering of a cons list whose cells are `[head, .ptr _ addr]`: each tail pointer is
below its parent's bound and its cell is ordered below its own address. Heads are
unconstrained, which covers heads whose own pointer structure is not address-ordered (limb
lists produced by kernel primitives). -/
inductive SpineOrd (h : Heap F) : Nat → SourceValue F → Prop where
  | nil {b : Nat} {en c : String} : SpineOrd h b (.construct en c [])
  | cons {b : Nat} {en c : String} {hd w : SourceValue F} {t : Ty} {addr : Nat}
      (lt : addr < b) (cell : h[addr]? = some w) (rest : SpineOrd h addr w) :
      SpineOrd h b (.construct en c [hd, .ptr t addr])

theorem SpineOrd.mono {h h' : Heap F} (hpre : h <+: h') {b : Nat} {v : SourceValue F}
    (hv : SpineOrd h b v) : SpineOrd h' b v := by
  induction hv with
  | nil => exact .nil
  | cons lt cell _ ih =>
    refine .cons lt ?_ ih
    obtain ⟨t, rfl⟩ := hpre
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1]
    exact cell

theorem SpineOrd.le {h : Heap F} {b b' : Nat} {v : SourceValue F} (hle : b ≤ b')
    (hv : SpineOrd h b v) : SpineOrd h b' v := by
  cases hv with
  | nil => exact .nil
  | cons lt cell rest => exact .cons (Nat.lt_of_lt_of_le lt hle) cell rest

end IxCC.AiurBackend.HeapOrdered

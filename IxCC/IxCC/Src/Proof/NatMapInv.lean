import IxCC.Src.NatMapInv
import IxCC.Src.Proof.NatMap

/-! # `invB` decides `NatMap.Inv` -/

set_option autoImplicit false

namespace IxCC.Src.NatMap

variable {α : Type}

theorem rootFreeB_sound : ∀ {m : NatMap α}, rootFreeB m = true → RootFree m
  | .leaf, _ => trivial
  | .node v _ _, h => by
    show v = none
    simpa [rootFreeB] using h

/-- **`invB` is sound**: a trie it accepts satisfies `Inv`. -/
theorem invB_sound : ∀ {m : NatMap α}, invB m = true → Inv m
  | .leaf, _ => trivial
  | .node _ z o, h => by
    simp only [invB, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hz⟩, ho⟩ := h
    exact ⟨rootFreeB_sound hr, invB_sound hz, invB_sound ho⟩

/-- **`invNestedB` is sound**: the outer trie and every inner map `get?` returns satisfy `Inv`. -/
theorem invNestedB_sound {β : Type} {m : NatMap (NatMap β)} (h : invNestedB m = true) :
    Inv m ∧ ∀ g n, m.get? g = some n → Inv n := by
  simp only [invNestedB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨invB_sound h.1, fun g n hg => invB_sound (h.2 (g, n) (mem_toList hg))⟩

end IxCC.Src.NatMap

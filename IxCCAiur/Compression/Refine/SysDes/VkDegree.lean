import IxCCAiur.Compression.Refine.SysDes.VkWords

/-! Degree references in the canonical v6 graph serialization. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.SysDes (lessThanFields_one canon_of_lt32)

def DegreesSmall (ds : NatList) : Prop := ∀ x ∈ ds.toL, x < 2 ^ 32

theorem subNat {a b : Nat} {r : SourceValue F} (hb : b ≤ a)
    (sub : evalBinOp .sub (natV a) (natV b) = .ok r) : r = natV (a - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at sub
  rw [← sub, natV, Nat.cast_sub hb]

theorem prior {ds : NatList} {n i : Nat} {dp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hds : RepNatList h ds dp) (hd : DegreesSmall ds)
    (hn : Canon n) (hi : Canon i)
    (ob : ObsFn W "VkDigest::prior" [dp, natV n, natV i] h r h' cs) :
    h' = h ∧ vkPrior ds n i < 2 ^ 32 ∧ r = natV (vkPrior ds n i) := by
  cases MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  rename_i cmp eq subOne subChild lookup _
  obtain ⟨hlt, rfl⟩ := lessThanFields_one hi hn cmp eq
  obtain rfl := subNat (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := subNat (by omega) subChild
  have hj : Canon (n - 1 - i) := by unfold Canon at hn ⊢; omega
  change ObsFn W (Instance.mk "Lists::lookup" [.field]).symbol _ _ _ _ _ at lookup
  obtain ⟨rfl, hb, ⟨rfl, _⟩⟩ := StarkVerifier.listLookup_obs .field hj hds lookup
  rw [vkPrior, vkGet_eq_get hb]
  exact ⟨rfl, hd _ (List.getElem_mem _), rfl⟩

theorem fieldMax {a b : Nat} {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (ob : ObsFn W "StarkVerifier::field_max" [natV a, natV b] h v h' cs) :
    h' = h ∧ v = natV (max a b) := by
  obtain ⟨rfl, _, _, hv⟩ := StarkVerifier.field_max_refines (canon_of_lt32 ha) (canon_of_lt32 hb) ob.erase
  refine ⟨rfl, hv.trans ?_⟩
  congr 1
  unfold CompressWrapPure.max2Nat
  split <;> omega

end Refine.VkDigest

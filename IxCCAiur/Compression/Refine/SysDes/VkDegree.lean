import IxCCAiur.Compression.Refine.SysDes.VkLists
import IxCCAiur.Compression.Refine.SysDes.CircuitRecord

/-! Degree references in the canonical v6 graph serialization. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.SysDes (lessThanFields_one canon_of_lt32 sub_field mul_field)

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
  obtain ⟨_, _, _, _, _, _, cmp, eq, subOne, subChild, lookup, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  obtain ⟨hlt, rfl⟩ := lessThanFields_one hi hn cmp eq
  obtain rfl := subNat (a := n) (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := subNat (a := n - 1) (b := i) (by omega) subChild
  have hj : Canon (n - 1 - i) := by unfold Canon at hn ⊢; omega
  rw [show MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<Field>» =
    (Instance.mk "Lists::lookup" [.field]).symbol by decide +kernel] at lookup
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


theorem degree {nd : SysNode} {ds : NatList} {idx : Nat} {inside : Bool}
    {v dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (hd : DegreesSmall ds) (hnd : RepSysNode h nd v) (hds : RepNatList h ds dp)
    (ob : ObsFn W "VkDigest::degree" [v, dp, natV idx, .field (if inside then 1 else 0)] h r h' cs) :
    h' = h ∧ r = natV (vkNodeDegree nd ds idx) ∧ vkNodeDegree nd ds idx < 2 ^ 32 ∧
      (inside = true → vkLookupPlain nd = true) := by
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«VkDigest::degree».obs ob with
    ⟨x, htag, rfl, rfl, _⟩ |
    ⟨src, off, col, _, _, _, _, _, _, htag, hsub, zero, mul, hz, rfl, rfl, _⟩ |
    ⟨x, _, _, htag, hz, rfl, rfl, _⟩ |
    ⟨_, _, _, htag, hz, rfl, rfl, _⟩ |
    ⟨_, _, _, _, htag, hz, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, htag, hz, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, add, check, rfl, rfl, _⟩ |
    ⟨x, _, _, _, _, _, _, _, _, _, _, htag, ca, _⟩
  all_goals cases nd <;> simp [sysNodeV] at htag
  · exact ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, fun _ => rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := htag
    simp only [natV, sub_field, Except.ok.injEq] at hsub
    subst hsub
    obtain ⟨rfl, rfl⟩ := SysDes.isZero_obs zero
    refine ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, ?_⟩
    intro hin
    subst inside
    apply bne_iff_ne.mpr
    rintro rfl
    rw [hz] at mul
    simp [mul_field] at mul
  · refine ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, ?_⟩
    rintro rfl
    simp at hz
  · refine ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, ?_⟩
    rintro rfl
    simp at hz
  · refine ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, ?_⟩
    rintro rfl
    simp at hz
  · refine ⟨rfl, rfl, by simp only [vkNodeDegree]; decide, ?_⟩
    rintro rfl
    simp at hz
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb, fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb, fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := prior hds hd hn hc.2 cb
    obtain rfl := SysDes.natV_add add
    obtain ⟨rfl, hsum, _⟩ := checkedWord (by
      unfold Canon; change _ < 18446744069414584321; omega) check
    exact ⟨rfl, rfl, hsum, fun _ => rfl⟩
  · subst x
    obtain ⟨rfl, hi, rfl⟩ := prior hds hd hn hc ca
    exact ⟨rfl, rfl, hi, fun _ => rfl⟩

theorem zero_degree : ∀ (zs : NatList) {ds : NatList} {n a : Nat} {zp dp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon n → a < 2 ^ 32 → DegreesSmall ds →
    RepNatList h zs zp → RepNatList h ds dp →
    ObsFn W "VkDigest::zero_degree" [zp, dp, natV n, natV a] h r h' cs →
    h' = h ∧ vkZeroDegree zs ds n a < 2 ^ 32 ∧ r = natV (vkZeroDegree zs ds n a) := by
  intro zs
  induction zs with
  | nil =>
    intro ds n a zp dp r h h' cs hn ha hd hz hds ob
    unfold RepNatList at hz
    rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::zero_degree».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, ha, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hz ld
      cases eq
  | cons z zs ih =>
    intro ds n a zp dp r h h' cs hn ha hd hz hds ob
    unfold RepNatList at hz
    rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::zero_degree».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, cp, cm, cr, _⟩
    · have e := StarkVerifier.repList_nil_inv hz ld
      cases e
    · obtain ⟨⟨rfl, hi⟩, rest⟩ := repConsParts hz ld
      obtain ⟨rfl, hprior, rfl⟩ := prior hds hd hn hi cp
      obtain ⟨rfl, rfl⟩ := fieldMax ha hprior cm
      rw [← fieldNodeEnum_eq] at rest
      exact ih hn (max_lt ha hprior) hd rest hds cr

end Refine.VkDigest

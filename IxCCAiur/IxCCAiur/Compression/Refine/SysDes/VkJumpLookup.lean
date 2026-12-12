import IxCCAiur.Compression.Refine.SysDes.VkJumpDrop
import IxCCAiur.Compression.Refine.SysDes.CircuitRecord
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLists

/-! A bounded binary search over memoized jumps returns exactly the selected prior degree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.List (RepList)
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.SysDes (sub_field canon_of_lt32)

theorem subNat {a b : Nat} {r : SourceValue F} (hb : b ≤ a)
    (sub : evalBinOp .sub (natV a) (natV b) = .ok r) : r = natV (a - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at sub
  rw [← sub, natV, Nat.cast_sub hb]

private theorem compareNat {a b : Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ha : Canon a) (hb : Canon b)
    (ob : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h r h' cs) :
    h' = h ∧ r = .field (if a < b then 1 else 0) := by
  obtain ⟨_, _, eq, rfl⟩ := SysDes.lessThanFields_obs ob
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at eq
  exact ⟨rfl, eq⟩

private theorem terminal {xs : List Nat} {d : Nat} {p r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hd : Canon d) (hxs : RepList fieldNodeEnum RepNat h xs p)
    (ob : ObsFn W «Lists::lookup<Field>» [p, natV d] h r h' cs) :
    h' = h ∧ ∃ hlt : d < xs.length, RepNat h xs[d] r := by
  rw [show «Lists::lookup<Field>» = (Instance.mk "Lists::lookup" [.field]).symbol by decide +kernel] at ob
  exact StarkVerifier.listLookup_obs .field hd hxs ob

private theorem throughDrop {xs : List Nat} {d step : Nat} {h : Heap F} {r : SourceValue F}
    (hs : step ≤ d) (hb : d - step < (xs.drop step).length)
    (val : RepNat h (xs.drop step)[d - step] r) :
    ∃ hlt : d < xs.length, RepNat h xs[d] r := by
  rw [List.length_drop] at hb
  have hlt : d < xs.length := by omega
  refine ⟨hlt, ?_⟩
  rw [List.getElem_drop] at val
  simpa only [show step + (d - step) = d by omega] using val

private theorem stepCanon {k : Nat} (hk : k ≤ 15) : Canon (2 ^ k) := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  apply canon_of_lt32
  omega


/-- A short terminal lookup or any combination of power-of-two jumps selects
the same element of the original list and leaves the heap unchanged. -/
theorem lookup_jumps : ∀ (rounds : Nat) {xs : List Nat} {d : Nat} {p r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, rounds ≤ 12 → Canon d →
    RepList fieldNodeEnum RepNat h xs p →
    ObsFn W "VkDigest::lookup_jumps" [p, natV d, natV rounds] h r h' cs →
    h' = h ∧ ∃ hlt : d < xs.length, RepNat h xs[d] r := by
  intro rounds
  induction rounds with
  | zero =>
    intro xs d p r h h' cs _ hd hxs ob
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::lookup_jumps».obs ob with
      ⟨_, _, _, small, raw, _⟩ | ⟨_, _, _, large, _, raw, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, nonzero, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nonzero, _⟩
    · obtain ⟨rfl, _⟩ := compareNat hd (b := 16) (canon_of_lt32 (by decide)) small
      exact terminal hd hxs raw
    · obtain ⟨rfl, _⟩ := compareNat hd (b := 16) (canon_of_lt32 (by decide)) large
      exact terminal hd hxs raw
    · exact (nonzero (by simp [natV])).elim
    · exact (nonzero (by simp [natV])).elim
  | succ k ih =>
    intro xs d p r h h' cs hk hd hxs ob
    have hkField : Canon (k + 1) := by change _ < 18446744069414584321; omega
    have hlog : Canon (k + 1 + 3) := by change _ < 18446744069414584321; omega
    have hstep := stepCanon (show k + 1 + 3 ≤ 15 by omega)
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::lookup_jumps».obs ob with
      ⟨_, _, _, small, raw, _⟩ | ⟨_, _, _, _, zero, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, large, _, add, power, low, sub, rec, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, large, _, add, power, high, drop, subD, subK, rec, _⟩
    · obtain ⟨rfl, _⟩ := compareNat hd (b := 16) (canon_of_lt32 (by decide)) small
      exact terminal hd hxs raw
    · exact absurd zero (SysDes.natV_succ_ne_zero hkField)
    · obtain ⟨rfl, _⟩ := compareNat hd (b := 16) (canon_of_lt32 (by decide)) large
      obtain rfl := SysDes.natV_add (a := k + 1) (b := 3) (by simpa [natV] using add)
      obtain ⟨rfl, out⟩ := StarkVerifier.pow2_refines_b _ hlog power
      rw [StarkVerifier.pow2NatExact_eq] at out
      subst out
      obtain ⟨rfl, _⟩ := compareNat hd hstep low
      obtain rfl := SysDes.natV_sub_one sub
      exact ih (by omega) hd hxs rec
    · obtain ⟨rfl, _⟩ := compareNat hd (b := 16) (canon_of_lt32 (by decide)) large
      obtain rfl := SysDes.natV_add (a := k + 1) (b := 3) (by simpa [natV] using add)
      obtain ⟨rfl, out⟩ := StarkVerifier.pow2_refines_b _ hlog power
      rw [StarkVerifier.pow2NatExact_eq] at out
      subst out
      obtain ⟨rfl, eq⟩ := compareNat hd hstep high
      have fits : 2 ^ (k + 1 + 3) ≤ d := by
        by_contra! lt
        simp [lt] at eq
      obtain ⟨rfl, _, suffix⟩ := drop_power _ hlog hxs drop
      obtain rfl := subNat fits subD
      obtain rfl := SysDes.natV_sub_one subK
      have hrem : Canon (d - 2 ^ (k + 1 + 3)) := lt_of_le_of_lt (Nat.sub_le _ _) hd
      obtain ⟨rfl, hb, val⟩ := ih (by omega) hrem suffix rec
      exact ⟨rfl, throughDrop fits hb val⟩

end Refine.VkDigest

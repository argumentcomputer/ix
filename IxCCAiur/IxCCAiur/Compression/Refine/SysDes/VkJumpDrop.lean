import Ix.Cert.MultiStarkSource.Obs.MVkDigest
import IxCCAiur.Compression.Refine.SysDes.Claims
import IxCCAiur.Compression.Refine.Transcript.Absorb

/-! Source semantics of the power-of-two jumps used to index earlier graph-node degrees. -/

set_option autoImplicit false

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Aiur.Library.List (RepList)

/-- A successful jump at exponent `k` returns the suffix after exactly `2^k` cells.
The jump only follows existing pointers, so both sub-jumps use the same heap. -/
theorem drop_power : ∀ (k : Nat) {xs : List Nat} {dp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon k → RepList fieldNodeEnum RepNat h xs dp →
    ObsFn W "VkDigest::drop_power" [dp, natV k] h r h' cs →
    h' = h ∧ 2 ^ k ≤ xs.length ∧ RepList fieldNodeEnum RepNat h (xs.drop (2 ^ k)) r := by
  intro k
  induction k with
  | zero =>
    intro xs dp r h h' cs _ represented ob
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::drop_power».obs ob with
      ⟨_, _, _, load, rfl, rfl, _⟩ | ⟨_, _, _, _, _, nonzero, _⟩
    · rw [fieldNodeEnum_eq] at represented ⊢
      obtain ⟨x, tail, rfl, _, rest⟩ := StarkVerifier.repList_cons_inv represented load
      exact ⟨rfl, by simp, by simpa using rest⟩
    · exact (nonzero (by simp [natV])).elim
  | succ k ih =>
    intro xs dp r h h' cs canon represented ob
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::drop_power».obs ob with
      ⟨_, _, zero, _⟩ | ⟨_, _, _, _, _, _, sub, first, second, _⟩
    · exact absurd zero (SysDes.natV_succ_ne_zero canon)
    · obtain rfl := SysDes.natV_sub_one sub
      have prev : Canon k := Nat.lt_of_succ_lt canon
      obtain ⟨rfl, b1, mid⟩ := ih prev represented first
      obtain ⟨rfl, b2, tail⟩ := ih prev mid second
      simp only [List.length_drop] at b2
      rw [List.drop_drop] at tail
      rw [pow_succ, Nat.mul_two]
      exact ⟨rfl, by omega, tail⟩

end Refine.VkDigest

import IxCCAiur.Compression.Refine.StarkVerifier.BoundsList

/-! # The shard count of a batch (`Refine.StarkVerifier.BoundsShard`)

`StarkVerifier::assert_shard_count_ok(k)` asserts `k ≠ 0` and reads the canonical bytes of `k`
(`Goldilocks::gl_to_bytes`): bytes `3..7` sum to zero, byte `2` is a bit, and byte `2` is zero
unless bytes `0` and `1` are. A canonical value with these bytes is at most `2^16`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)

theorem proj_u64V (w : U64Bytes) :
    projectValue (u64V w : SourceValue F) 0 = .ok (natV w.b0) ∧
      projectValue (u64V w : SourceValue F) 1 = .ok (natV w.b1) ∧
      projectValue (u64V w : SourceValue F) 2 = .ok (natV w.b2) ∧
      projectValue (u64V w : SourceValue F) 3 = .ok (natV w.b3) ∧
      projectValue (u64V w : SourceValue F) 4 = .ok (natV w.b4) ∧
      projectValue (u64V w : SourceValue F) 5 = .ok (natV w.b5) ∧
      projectValue (u64V w : SourceValue F) 6 = .ok (natV w.b6) ∧
      projectValue (u64V w : SourceValue F) 7 = .ok (natV w.b7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A natural below the order whose field element is zero is zero. -/
theorem nat_eq_zero_of_cast {n : Nat} (hn : n < 2 ^ 32) (h : (n : F) = 0) : n = 0 :=
  natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa using h)

/-- A byte whose field element is a root of `b (b - 1)` is a bit. -/
theorem bit_of_cast {n : Nat} (hn : n < 256) (h : (n : F) * ((n : F) - 1) = 0) :
    n = 0 ∨ n = 1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact .inl (nat_eq_zero_of_cast (by omega) h0)
  · exact .inr (natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
      (by simpa using sub_eq_zero.mp h1))

/-- **`StarkVerifier::assert_shard_count_ok(k)`** returns `1` and `1 ≤ k.val ≤ 2^16`. -/
theorem assert_shard_count_ok_refines {x : F} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::assert_shard_count_ok" [.field x] h r h' cs) :
    h' = h ∧ r = .field 1 ∧ shardCountOk x.val = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eiz, hiz, egb, p3, t3, p4, t4, a4, p5, t5, a5, p6, t6, a6, p7, t7, a7, hsum, p2, t2, s2,
    m2, hm2, p0, t0, p1, t1, a01, m01, hm01, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_shard_count_ok».obs ob
  obtain ⟨rfl, rfl⟩ := fields_is_zero eiz.erase
  have hx0 : x ≠ 0 := by
    intro e
    simp [e] at hiz
  obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines egb.erase
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := proj_u64V (u64BytesOfNat x.val)
  rw [q0] at p0; rw [q1] at p1; rw [q2] at p2; rw [q3] at p3
  rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  obtain ⟨rfl, rfl⟩ := u8_to_field t3.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t4.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t5.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t6.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t7.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t0.erase
  obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
  simp only [natV] at a4 a5 a6 a7 s2 a01 m2 m01
  rw [add_field] at a4; cases a4
  rw [add_field] at a5; cases a5
  rw [add_field] at a6; cases a6
  rw [add_field] at a7; cases a7
  rw [sub_field] at s2; cases s2
  rw [mul_field] at m2; cases m2
  rw [add_field] at a01; cases a01
  rw [mul_field] at m01; cases m01
  subst hr hh
  refine ⟨rfl, rfl, ?_⟩
  have hv : x.val < 2 ^ 64 := lt_trans (ZMod.val_lt x) (by decide)
  have hv0 : x.val ≠ 0 := fun e => hx0 ((ZMod.val_eq_zero x).mp e)
  set w := u64BytesOfNat x.val with hw
  have ok := u64Ok_ofNat x.val
  rw [← hw] at ok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := ok
  have hs : w.b3 + w.b4 + w.b5 + w.b6 + w.b7 = 0 :=
    nat_eq_zero_of_cast (by omega) (by push_cast; exact Value.field.inj hsum)
  have hb2 := bit_of_cast o2 (Value.field.inj hm2)
  have h01 : w.b2 = 0 ∨ w.b0 + w.b1 = 0 := by
    have e : ((w.b2 : Nat) : F) * (((w.b0 + w.b1 : Nat)) : F) = 0 := by
      push_cast; exact Value.field.inj hm01
    rcases mul_eq_zero.mp e with e | e
    · exact .inl (nat_eq_zero_of_cast (by omega) e)
    · exact .inr (nat_eq_zero_of_cast (by omega) e)
  have hval : x.val = w.b0 + 256 * w.b1 + 65536 * w.b2 + 16777216 * w.b3 +
      4294967296 * w.b4 + 1099511627776 * w.b5 + 281474976710656 * w.b6 +
      72057594037927936 * w.b7 := by
    simp only [hw, u64BytesOfNat, StarkWire.byteOf_eq]
    omega
  have hle : x.val ≤ 65536 := by omega
  simp [shardCountOk, hv0, Nat.not_lt.mpr hle]

/-- **The shard-count leaf** (`ShardCountLeaf`). -/
theorem shardCountLeaf : ShardCountLeaf := by
  intro x r h h' cs ob _
  obtain ⟨-, -, hs⟩ := assert_shard_count_ok_refines ob
  exact ⟨ob.heap_extends, fun _ => hs⟩

end Refine.StarkVerifier

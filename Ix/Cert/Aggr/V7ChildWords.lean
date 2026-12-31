import Ix.Cert.Aggr.V7ChildRow

/-! # Decoding the channel, entry and digest limbs from v7 claim words -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Obs

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

private theorem octets_sum (x : F) :
    octet x 0 + 256 * octet x 1 + 65536 * octet x 2 + 16777216 * octet x 3 +
    4294967296 * octet x 4 + 1099511627776 * octet x 5 + 281474976710656 * octet x 6 +
    72057594037927936 * octet x 7 = x.val := by
  have hlt : x.val < 2^64 := lt_trans (ZMod.val_lt x) (by decide)
  unfold octet
  omega

private theorem octets_field (x : F) :
    (octet x 0 : F) + 256 * octet x 1 + 65536 * octet x 2 + 16777216 * octet x 3 +
    4294967296 * octet x 4 + 1099511627776 * octet x 5 + 281474976710656 * octet x 6 +
    72057594037927936 * octet x 7 = x := by
  simpa using congrArg (fun n : Nat => (n : F)) (octets_sum x)

/-- With genuine byte coordinates the circuit's single sum test pins all four high bytes. -/
private theorem lowWord (x : F)
    (high : (octet x 4 : F) + octet x 5 + octet x 6 + octet x 7 = 0) :
    (octet x 0 : F) + 256 * octet x 1 + 65536 * octet x 2 + 16777216 * octet x 3 = x ∧
      x.val < 2^32 := by
  have hz : (((octet x 4 + octet x 5 + octet x 6 + octet x 7 : Nat)) : F) = 0 := by
    simpa only [Nat.cast_add] using high
  have hlt : octet x 4 + octet x 5 + octet x 6 + octet x 7 < _root_.MultiStark.modulus := by
    unfold octet _root_.MultiStark.modulus Aiur.Library.U32.Goldilocks.modulus
    omega
  have zero := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at zero
  have hsum := octets_sum x
  have hlow : octet x 0 + 256 * octet x 1 + 65536 * octet x 2 + 16777216 * octet x 3 = x.val := by
    omega
  constructor
  · simpa using congrArg (fun n : Nat => (n : F)) hlow
  · unfold octet at hlow
    omega

private theorem toField
    (ob : ObsFn (W s) "UInt8::to_field" [v] h r h' cs) : r = v ∧ h' = h := by
  obtain ⟨rfl, rfl, _⟩ := «UInt8::to_field».obs ob
  exact ⟨rfl, rfl⟩

private theorem glVal {x : F}
    (ob : ObsFn (W s) "Goldilocks::gl_val" [wordV x] h r h' cs) :
    h' = h ∧ r = .field x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, p0, e0, p1, e1,
      m1, a1, p2, e2, m2, a2, p3, e3, m3, a3, p4, e4, m4, a4, p5, e5,
      m5, a5, p6, e6, m6, a6, p7, e7, m7, a7, -⟩ := «Goldilocks::gl_val».obs ob
  cases p0
  obtain ⟨rfl, rfl⟩ := toField e0
  cases p1
  obtain ⟨rfl, rfl⟩ := toField e1
  cases m1; cases a1
  cases p2
  obtain ⟨rfl, rfl⟩ := toField e2
  cases m2; cases a2
  cases p3
  obtain ⟨rfl, rfl⟩ := toField e3
  cases m3; cases a3
  cases p4
  obtain ⟨rfl, rfl⟩ := toField e4
  cases m4; cases a4
  cases p5
  obtain ⟨rfl, rfl⟩ := toField e5
  cases m5; cases a5
  cases p6
  obtain ⟨rfl, rfl⟩ := toField e6
  cases m6; cases a6
  cases p7
  obtain ⟨rfl, rfl⟩ := toField e7
  cases m7; cases a7
  exact ⟨rfl, congrArg Value.field (octets_field x)⟩

private theorem packLE4 {x : F}
    (ob : ObsFn (W s) "AggregationV7::aggr_pack_le4"
      [byteV x 0, byteV x 1, byteV x 2, byteV x 3] h r h' cs) :
    h' = h ∧ r = .field ((octet x 0 : F) + 256 * octet x 1 +
      65536 * octet x 2 + 16777216 * octet x 3) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      e0, e1, m1, a1, e2, m2, a2, e3, m3, a3, -⟩ := «AggregationV7::aggr_pack_le4».obs ob
  obtain ⟨rfl, rfl⟩ := toField e0
  obtain ⟨rfl, rfl⟩ := toField e1
  cases m1; cases a1
  obtain ⟨rfl, rfl⟩ := toField e2
  cases m2; cases a2
  obtain ⟨rfl, rfl⟩ := toField e3
  cases m3; cases a3
  exact ⟨rfl, rfl⟩

theorem claimField {i : Nat} (small : i ≤ 34) (rep : Row h xs v)
    (ob : ObsFn (W s) "AggregationV7::aggr_claim_field" [v, natV i] h r h' cs) :
    h' = h ∧ r = .field (xs.getD i 0) := by
  obtain ⟨_, _, _, _, lookup, value, _⟩ := «AggregationV7::aggr_claim_field».obs ob
  obtain ⟨rfl, rfl⟩ := rowLookup small rep lookup
  exact glVal value

theorem claimLimb {i : Nat} (small : i ≤ 34) (rep : Row h xs v)
    (ob : ObsFn (W s) "AggregationV7::aggr_claim_limb" [v, natV i] h r h' cs) :
    h' = h ∧ r = .field (xs.getD i 0) ∧ (xs.getD i 0).val < 2^32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, lookup, p4, e4, p5, e5,
      a5, p6, e6, a6, p7, e7, a7, hz, p0, p1, p2, p3, pack, -⟩ := «AggregationV7::aggr_claim_limb».obs ob
  obtain ⟨rfl, rfl⟩ := rowLookup small rep lookup
  cases p4
  obtain ⟨rfl, rfl⟩ := toField e4
  cases p5
  obtain ⟨rfl, rfl⟩ := toField e5
  cases a5
  cases p6
  obtain ⟨rfl, rfl⟩ := toField e6
  cases a6
  cases p7
  obtain ⟨rfl, rfl⟩ := toField e7
  cases a7
  obtain ⟨eq, lt⟩ := lowWord (xs.getD i 0) (Value.field.inj hz)
  cases p0; cases p1; cases p2; cases p3
  obtain ⟨rfl, rfl⟩ := packLE4 pack
  exact ⟨rfl, congrArg Value.field eq, lt⟩

end Ix.Cert.Aggr.V7Child

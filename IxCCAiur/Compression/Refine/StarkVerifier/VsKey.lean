import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBasic
import Ix.Cert.MultiStarkSource.Obs.Sv4Shard

/-! # The key checks of the shard verifier (`Refine.StarkVerifier.VsKey`)

`StarkVerifier::verify_shard` starts with eight `UInt32::less_than_fields` checks on the key's
parameters: `log_blowup ∈ 1 ..= 4`, `num_queries ≥ 1`, both PoW bit counts at most `32`, and the
three soundness sums (`log_blowup · num_queries + query_pow_bits ≥ 220`, the unique-decoding and
the Johnson millibits). Each argument is a small natural, so the field arithmetic is the natural
one and the checks are the natural-number inequalities `checkSecurityFloor` tests. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)

/-- The unique-decoding millibits per query the deployed verifier selects by `log_blowup`. -/
def vsUd (lb : Nat) : Nat :=
  match lb with
  | 1 => 415
  | 2 => 678
  | 3 => 830
  | _ => 912

theorem vsk_val_lit (n : Nat) [n.AtLeastTwo] (hn : n < p) : (OfNat.ofNat n : F).val = n := by
  have h : (OfNat.ofNat n : F) = (n : F) := (Nat.cast_ofNat (R := F) (n := n)).symm
  rw [h]
  exact val_natCast hn

theorem vsk_lt {a b : Nat} (hb : b < p) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : a < p) (ob : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h r h' cs)
    (e : r = .field 1) : a < b ∧ b < 2 ^ 32 ∧ h' = h := by
  obtain ⟨-, hb32, hr, hh⟩ := less_than_fields ob.erase
  rw [val_natCast ha] at hr
  rw [val_natCast hb] at hr hb32
  refine ⟨?_, hb32, hh⟩
  by_contra hn
  rw [ite_eq_right hn, e] at hr
  exact absurd (Value.field.inj hr) one_ne_zero

theorem vsk_natV_zero : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]

theorem vsk_natV_lit (n : Nat) [n.AtLeastTwo] :
    (Value.field (OfNat.ofNat n : F) : SourceValue F) = natV n := by
  simp only [natV, Value.field.injEq]
  exact (Nat.cast_ofNat (R := F) (n := n)).symm

theorem vsk_mul (a b : Nat) {x : SourceValue F} (e : evalBinOp .mul (natV a) (natV b) = .ok x) :
    x = natV (a * b) := by
  rw [mul_field] at e
  cases e
  simp [natV]

theorem vsk_add (a b : Nat) {x : SourceValue F} (e : evalBinOp .add (natV a) (natV b) = .ok x) :
    x = natV (a + b) := by
  rw [add_field] at e
  cases e
  simp [natV]

theorem vsk_sub {a b : Nat} (hab : b ≤ a) {x : SourceValue F}
    (e : evalBinOp .sub (natV a) (natV b) = .ok x) : x = natV (a - b) := by
  rw [sub_field] at e
  cases e
  simp [natV, Nat.cast_sub hab]

/-- The `log_blowup` match of `verify_shard` selects `vsUd log_blowup`, for `log_blowup ∈ 1 ..= 4`,
without touching the heap. -/
theorem vsk_seg_ud {lb : Nat} (hlb : Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (s : MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».Seg_bkcbjuvi (natV lb)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 h r h' cs) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases s with
  | n1 e hr hh hc =>
    have := arm 1 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n2 _ e hr hh hc =>
    have := arm 2 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n3 _ _ e hr hh hc =>
    have := arm 3 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n4 _ _ _ e hr hh hc =>
    have := arm 4 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩

/-- The facts the key checks of `verify_shard` establish, as natural-number inequalities. -/
structure VsKeyFacts (lb nq cp qp : Nat) : Prop where
  lb_pos : 0 < lb
  lb_lt : lb < 5
  nq_pos : 0 < nq
  nq_lt : nq < 2 ^ 32
  cp_le : cp < 33
  qp_le : qp < 33
  floor : 219 < lb * nq + qp
  ud : 79999 < vsUd lb * nq + 1000 * qp
  johnson : 127999 < (500 * lb - 45) * nq + 1000 * qp

/-- **The key checks of `StarkVerifier::verify_shard`** (the eight `UInt32::less_than_fields`
assertions and the arithmetic between them) leave the heap unchanged and establish
`VsKeyFacts`. -/
theorem vs_key_checks {lb nq cp qp : Nat} (clb : Canon lb) (cnq : Canon nq) (ccp : Canon cp)
    (cqp : Canon qp)
    {v1 v2 v3 v4 v5 v6 v7 v8 a1 s1 ud x1 y1 s2 j1 j2 j3 y2 s3 : SourceValue F}
    {h0 h1 h2 h3 h4 h5 h6 h7 h8 : Heap F} {c1 c2 c3 c4 c5 c6 c7 c8 : List (Call F)}
    (l1 : ObsFn W "UInt32::less_than_fields" [.field 0, natV lb] h0 v1 h1 c1) (e1 : v1 = .field 1)
    (l2 : ObsFn W "UInt32::less_than_fields" [natV lb, .field 5] h1 v2 h2 c2) (e2 : v2 = .field 1)
    (l3 : ObsFn W "UInt32::less_than_fields" [.field 0, natV nq] h2 v3 h3 c3) (e3 : v3 = .field 1)
    (l4 : ObsFn W "UInt32::less_than_fields" [natV cp, .field 33] h3 v4 h4 c4) (e4 : v4 = .field 1)
    (l5 : ObsFn W "UInt32::less_than_fields" [natV qp, .field 33] h4 v5 h5 c5) (e5 : v5 = .field 1)
    (m1 : evalBinOp .mul (natV lb) (natV nq) = .ok a1) (m2 : evalBinOp .add a1 (natV qp) = .ok s1)
    (l6 : ObsFn W "UInt32::less_than_fields" [.field 219, s1] h5 v6 h6 c6) (e6 : v6 = .field 1)
    (hud : ud = natV (vsUd lb))
    (m3 : evalBinOp .mul ud (natV nq) = .ok x1)
    (m4 : evalBinOp .mul (.field 1000) (natV qp) = .ok y1) (m5 : evalBinOp .add x1 y1 = .ok s2)
    (l7 : ObsFn W "UInt32::less_than_fields" [.field 79999, s2] h6 v7 h7 c7) (e7 : v7 = .field 1)
    (m6 : evalBinOp .mul (.field 500) (natV lb) = .ok j1) (m7 : evalBinOp .sub j1 (.field 45) = .ok j2)
    (m8 : evalBinOp .mul j2 (natV nq) = .ok j3)
    (m9 : evalBinOp .mul (.field 1000) (natV qp) = .ok y2) (m10 : evalBinOp .add j3 y2 = .ok s3)
    (l8 : ObsFn W "UInt32::less_than_fields" [.field 127999, s3] h7 v8 h8 c8) (e8 : v8 = .field 1) :
    h8 = h0 ∧ VsKeyFacts lb nq cp qp := by
  have hp : (2 : Nat) ^ 40 < p := by rw [p_eq]; norm_num
  rw [vsk_natV_zero] at l1 l3
  rw [show (Value.field 5 : SourceValue F) = natV 5 by simp [natV]] at l2
  rw [show (Value.field 33 : SourceValue F) = natV 33 by simp [natV]] at l4 l5
  obtain ⟨hlb0, hlb32, rfl⟩ := vsk_lt clb (by rw [p_eq]; omega) l1 e1
  obtain ⟨hlb5, -, rfl⟩ := vsk_lt (by rw [p_eq]; omega) clb l2 e2
  obtain ⟨hnq0, hnq32, rfl⟩ := vsk_lt cnq (by rw [p_eq]; omega) l3 e3
  obtain ⟨hcp, -, rfl⟩ := vsk_lt (by rw [p_eq]; omega) ccp l4 e4
  obtain ⟨hqp, -, rfl⟩ := vsk_lt (by rw [p_eq]; omega) cqp l5 e5
  have hnqb : nq * 5 < 2 ^ 35 := by omega
  -- the floor `220`
  have := vsk_mul _ _ m1
  subst this
  have := vsk_add _ _ m2
  subst this
  rw [show (Value.field 219 : SourceValue F) = natV 219 by simp [natV]] at l6
  obtain ⟨hfl, -, rfl⟩ := vsk_lt
    (show lb * nq + qp < p by rw [p_eq]; nlinarith) (by rw [p_eq]; omega) l6 e6
  -- unique decoding
  subst hud
  have hud4 : vsUd lb ≤ 912 := by unfold vsUd; split <;> omega
  have := vsk_mul _ _ m3
  subst this
  rw [show (Value.field 1000 : SourceValue F) = natV 1000 by simp [natV]] at m4 m9
  have := vsk_mul _ _ m4
  subst this
  have := vsk_add _ _ m5
  subst this
  rw [show (Value.field 79999 : SourceValue F) = natV 79999 by simp [natV]] at l7
  obtain ⟨hud, -, rfl⟩ := vsk_lt
    (show vsUd lb * nq + 1000 * qp < p by rw [p_eq]; nlinarith) (by rw [p_eq]; omega) l7 e7
  -- Johnson
  rw [show (Value.field 500 : SourceValue F) = natV 500 by simp [natV]] at m6
  have := vsk_mul _ _ m6
  subst this
  rw [show (Value.field 45 : SourceValue F) = natV 45 by simp [natV]] at m7
  have := vsk_sub (by omega) m7
  subst this
  have := vsk_mul _ _ m8
  subst this
  have := vsk_mul _ _ m9
  subst this
  have := vsk_add _ _ m10
  subst this
  rw [show (Value.field 127999 : SourceValue F) = natV 127999 by simp [natV]] at l8
  have hj : 500 * lb - 45 ≤ 2000 := by omega
  obtain ⟨hjo, -, rfl⟩ := vsk_lt
    (show (500 * lb - 45) * nq + 1000 * qp < p by rw [p_eq]; nlinarith) (by rw [p_eq]; omega) l8 e8
  exact ⟨rfl, ⟨hlb0, hlb5, hnq0, hnq32, hcp, hqp, hfl, hud, hjo⟩⟩

end Refine.StarkVerifier

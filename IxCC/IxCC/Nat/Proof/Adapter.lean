import IxCC.Nat.Proof.Basic
import IxCC.Nat.Rep

/-! # Adapter between `IxCC.Nat.Rep` and `IxCC.NatLib` (`IxCC.Nat.Proof.Adapter`)

The two representation primitives of `IxCC.Nat.Rep` against the library's own reading of a limb
array: `ofLimbs a = NatLib.toNat a` for every array, `NatLib.toNat (toLimbs n) = n`,
`NatLib.WF (toLimbs n)`, and `NatLib.WF` is `NatRep.CanonicalLimbs`.

Factored out of `IxCC.Nat.Proof.Entry` so array/RC limb proofs do not depend on `IxMP`.
-/

set_option autoImplicit false

namespace IxCC.NatEntry

open IxCC.NatLib
open IxCC.NatRep (toLimbs ofLimbs limbBase CanonicalLimbs)

/-! ## The adapter layer: limb arrays of the library and the representation primitives -/

theorem getLimb_mk_cons_zero (l : UInt64) (ls : List UInt64) :
    getLimb (Array.mk (l :: ls)) 0 = l :=
  getLimb_lt (show 0 < (Array.mk (l :: ls)).size from Nat.succ_pos ls.length)

theorem getLimb_mk_cons_succ (l : UInt64) (ls : List UInt64) (i : Nat) :
    getLimb (Array.mk (l :: ls)) (i + 1) = getLimb (Array.mk ls) i := by
  by_cases h : i < ls.length
  · have h1 : i + 1 < (Array.mk (l :: ls)).size := Nat.succ_lt_succ h
    have h2 : i < (Array.mk ls).size := h
    exact (getLimb_lt h1).trans (getLimb_lt h2).symm
  · have h1 : (Array.mk (l :: ls)).size ≤ i + 1 := Nat.succ_le_succ (Nat.le_of_not_lt h)
    have h2 : (Array.mk ls).size ≤ i := Nat.le_of_not_lt h
    exact (getLimb_ge h1).trans (getLimb_ge h2).symm

private theorem horner_step (a b p g q : Nat) :
    a + b * p + g * (q * b) = a + b * (p + g * q) := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm q b, Nat.mul_left_comm g b q]

theorem toNatPrefix_mk_cons (l : UInt64) (ls : List UInt64) : ∀ k : Nat,
    toNatPrefix (Array.mk (l :: ls)) (k + 1) =
      l.toNat + 2 ^ 64 * toNatPrefix (Array.mk ls) k
  | 0 => by
    rw [toNatPrefix_succ (Array.mk (l :: ls)) 0, toNatPrefix_zero, toNatPrefix_zero,
      getLimb_mk_cons_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  | k + 1 => by
    have hp : (2 ^ 64 : Nat) ^ (k + 1) = (2 ^ 64) ^ k * 2 ^ 64 := Nat.pow_succ (2 ^ 64) k
    rw [toNatPrefix_succ (Array.mk (l :: ls)) (k + 1), toNatPrefix_mk_cons l ls k,
      getLimb_mk_cons_succ, toNatPrefix_succ (Array.mk ls) k, hp]
    exact horner_step _ _ _ _ _

/-- The library's value of a limb array, one limb at a time from the least significant. -/
theorem toNat_mk_cons (l : UInt64) (ls : List UInt64) :
    toNat (Array.mk (l :: ls)) = l.toNat + 2 ^ 64 * toNat (Array.mk ls) :=
  toNatPrefix_mk_cons l ls ls.length

/-- **`ofLimbs` is the library's `toNat`**, on every limb array (canonical or not). -/
theorem ofLimbs_eq_toNat (a : Array UInt64) : ofLimbs a = toNat a := by
  cases a with
  | mk ls =>
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      exact (IxCC.NatRep.ofLimbs_mk_cons l ls).trans
        ((congrArg (fun t => l.toNat + 2 ^ 64 * t) ih).trans (toNat_mk_cons l ls).symm)

theorem toLimbsFuel_eq_ofNatLoop : ∀ (fuel n : Nat) (acc : Array UInt64), n ≤ fuel →
    IxCC.NatRep.toLimbsFuel fuel n acc = ofNatLoop n acc
  | 0, n, acc, h => by
    have h0 : n = 0 := by omega
    subst h0
    unfold ofNatLoop
    rfl
  | fuel + 1, n, acc, h => by
    unfold ofNatLoop
    rw [IxCC.NatRep.toLimbsFuel_succ]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, dite_eq_left h0]
    · rw [ite_eq_right h0, dite_eq_right h0]
      have hs : n / limbBase = n >>> 64 := (Nat.shiftRight_eq_div_pow n 64).symm
      exact (toLimbsFuel_eq_ofNatLoop fuel (n / limbBase) (acc.push (UInt64.ofNat n))
        (IxCC.NatRep.div_limbBase_le h0 h)).trans
        (congrArg (fun m => ofNatLoop m (acc.push (UInt64.ofNat n))) hs)

/-- **`toLimbs` is the library's `ofNat`.** -/
theorem toLimbs_eq_ofNat (n : Nat) : toLimbs n = ofNat n :=
  toLimbsFuel_eq_ofNatLoop n n #[] (Nat.le_refl n)

/-- `toLimbs` returns the library's normal form. -/
theorem wf_toLimbs (n : Nat) : WF (toLimbs n) := by
  rw [toLimbs_eq_ofNat]
  exact wf_ofNat n

/-- The library reads `toLimbs n` as `n`. -/
theorem toNat_toLimbs (n : Nat) : toNat (toLimbs n) = n := by
  rw [toLimbs_eq_ofNat]
  exact toNat_ofNat n

/-- On the library's normal form, `toLimbs` inverts `toNat`. -/
theorem toLimbs_toNat {a : Array UInt64} (ha : WF a) : toLimbs (toNat a) = a :=
  toNat_inj (wf_toLimbs _) ha (toNat_toLimbs _)

/-- `toLimbs ∘ ofLimbs` is the library's `normalize`. -/
theorem toLimbs_ofLimbs_eq_normalize (a : Array UInt64) : toLimbs (ofLimbs a) = normalize a :=
  toNat_inj (wf_toLimbs _) (wf_normalize a)
    (by rw [toNat_toLimbs, ofLimbs_eq_toNat, toNat_normalize])

/-- The library's normal form is the specification's canonical form. -/
theorem canonical_of_wf {a : Array UInt64} (ha : WF a) :
    CanonicalLimbs (a.toList.map UInt64.toNat) := by
  have h := IxCC.NatRep.canonical_toLimbs (toNat a)
  rw [toLimbs_toNat ha] at h
  exact h

/-- ... and conversely. -/
theorem wf_of_canonical {a : Array UInt64} (h : CanonicalLimbs (a.toList.map UInt64.toNat)) :
    WF a := by
  have hw := wf_toLimbs (ofLimbs a)
  rw [IxCC.NatRep.toLimbs_ofLimbs a h] at hw
  exact hw

theorem wf_iff_canonical (a : Array UInt64) :
    WF a ↔ CanonicalLimbs (a.toList.map UInt64.toNat) :=
  Iff.intro canonical_of_wf wf_of_canonical

end IxCC.NatEntry

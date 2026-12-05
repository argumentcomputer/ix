import IxMP.Nat.Lehmer
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.Cmp

/-!
# Greatest common divisor of naturals (`IxMP.Nat.Gcd`)

`gcd x y` (`Nat.gcd`), by Lehmer's method with a result check (`IxMP.Nat.Lehmer`):

* `y = 0`: `x`;
* `y` of one limb: `gcdLimb` (`x % y` by `modLimb`, then Euclid on words);
* `x < y`: `gcd y x`;
* `x` of at most one limb more than `y`: one Lehmer step. The cofactor matrix `[p, q, r, s]` from the
  leading words (`lehmerMat`, unproved) is used only when it is not the identity, `matOk` accepts it
  (`p s = q r + 1`), `p x ≥ q y` and `s y ≥ r x`; then `gcd` continues on `(p x - q y, s y - r x)`
  (in the order that makes the second one smaller than `y`), which has the same gcd
  (`IxMP.Natural.gcd_unimodular`). Otherwise, or when neither result is below `y`, one Euclid step;
* otherwise one Euclid step: `gcd y (x % y)` (`IxMP.Natural.mod`).

The recursion is measured by `y.toNat`; every recursive call is guarded by a run-time test that makes its
second argument smaller (`blt`), so the termination argument refers to no correctness theorem (rule R15:
`lt_of_blt` only); the Euclid step `gcd y (x % y)` is taken under `blt (x % y) y`, which `toNat_gcd` proves
always holds (its other branch, returning `x`, is unreachable). Proved in `IxMP.Nat.Proof.Gcd`
(`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- A natural with limbs is positive. -/
theorem toNat_pos_of_size (y : Natural) (h : ¬ y.limbs.size = 0) : 0 < y.toNat := by
  have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
  have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
  unfold toNat
  omega

theorem lt_of_blt {a b : Natural} (h : blt a b = true) : a.toNat < b.toNat := by
  rw [blt_eq] at h
  exact of_decide_eq_true h

theorem mod_lt_of_size (x y : Natural) (h : ¬ y.limbs.size = 0) : (mod x y).toNat < y.toNat := by
  rw [toNat_mod]
  exact Nat.mod_lt _ (toNat_pos_of_size y h)

/-- **`Nat.gcd x y`** (Lehmer's method, checked, with Euclid steps as the fallback). -/
def gcd (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then x
  else if h1 : y.limbs.size = 1 then gcdLimb x (y.limbs[0]'(by omega))
  else if _hlt : blt x y = true then gcd y x
  else if hs : x.limbs.size ≤ y.limbs.size + 1 then
    if hx : 2 ≤ x.limbs.size then
      let m := lehmerMat x.limbs y.limbs hx hs
      if hm : 4 ≤ m.size then
        let q := m[1]
        let r := m[2]
        let z := q ||| r
        if _hz : z = 0 then
          let e := mod x y
          if _he : blt e y = true then gcd y e else x
        else
          let p := m[0]
          let s := m[3]
          if _hd : matOk p q r s = 1 then
            let t1 := mulLimbN x p
            let u1 := mulLimbN y q
            if _hb1 : ble u1 t1 = true then
              let t2 := mulLimbN y s
              let u2 := mulLimbN x r
              if _hb2 : ble u2 t2 = true then
                let b := sub t2 u2
                if _hc : blt b y = true then
                  let a := sub t1 u1
                  gcd a b
                else
                  let a := sub t1 u1
                  if _hc' : blt a y = true then gcd b a
                  else
                    let e := mod x y
                    if _he : blt e y = true then gcd y e else x
              else
                let e := mod x y
                if _he : blt e y = true then gcd y e else x
            else
              let e := mod x y
              if _he : blt e y = true then gcd y e else x
          else
            let e := mod x y
            if _he : blt e y = true then gcd y e else x
      else
        let e := mod x y
        if _he : blt e y = true then gcd y e else x
    else
      let e := mod x y
      if _he : blt e y = true then gcd y e else x
  else
    let e := mod x y
    if _he : blt e y = true then gcd y e else x
termination_by y.toNat
decreasing_by
  all_goals
    first
    | exact lt_of_blt _hlt
    | exact lt_of_blt _hc
    | exact lt_of_blt _hc'
    | exact lt_of_blt _he

end IxMP.Natural

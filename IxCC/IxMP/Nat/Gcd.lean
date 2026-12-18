import IxMP.Nat.Lehmer
import IxMP.Nat.Bits
import IxMP.Nat.Cmp
import IxMP.Nat.Div

/-!
# Greatest common divisor of naturals (`IxMP.Nat.Gcd`)

`gcd x y` (`Nat.gcd`), by Lehmer's method with a result check (`IxMP.Nat.Lehmer`), driven by
structural recursion on `fuel` (`x.limbs.size * 128 + 2` after ordering `y ≤ x`):

* `y = 0`: `x`;
* `y` of one limb: `gcdLimb` (`x % y` by `modLimb`, then Euclid on words);
* `x` of at most one limb more than `y`: one Lehmer step. The cofactor matrix `[p, q, r, s]` from the
  leading words (`lehmerMat`, unproved) is used only when it is not the identity, `matOk` accepts it
  (`p s = q r + 1`), `p x ≥ q y` and `s y ≥ r x`; then `(a, b) = (p x - q y, s y - r x)` is ordered
  as `lo ≤ hi` and accepted when `lo = 0` or `log2 hi + log2 lo < log2 x + log2 y`. Otherwise one
  Euclid step;
* otherwise one Euclid step: `gcdFuel y (mod x y) fuel` (`IxMP.Natural.mod`).

Every recursive call strictly decreases `log2 x + log2 y`, so the initial fuel exceeds the step
count without importing proof modules. Proved in `IxMP.Nat.Proof.Gcd`
(`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- A natural with limbs is positive. -/
theorem toNat_pos_of_size (y : Natural) (h : ¬ y.limbs.size = 0) : 0 < y.toNat := by
  have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
  have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
  unfold toNat
  omega

/-- Structural helper for `gcd` expecting `y.toNat ≤ x.toNat` and
`Nat.log2 x.toNat + Nat.log2 y.toNat < fuel`. -/
def gcdFuel (x y : Natural) : Nat → Natural
  | 0 => x
  | fuel + 1 =>
    if _h0 : y.limbs.size = 0 then x
    else if h1 : y.limbs.size = 1 then gcdLimb x (y.limbs[0]'(by omega))
    else if hs : x.limbs.size ≤ y.limbs.size + 1 then
      if hx : 2 ≤ x.limbs.size then
        let m := lehmerMat x.limbs y.limbs hx hs
        if hm : 4 ≤ m.size then
          let q := m[1]
          let r := m[2]
          if (q ||| r) = 0 then gcdFuel y (mod x y) fuel
          else
            let p := m[0]
            let s := m[3]
            if matOk p q r s = 1 then
              let t1 := mulLimbN x p
              let u1 := mulLimbN y q
              if ble u1 t1 = true then
                let t2 := mulLimbN y s
                let u2 := mulLimbN x r
                if ble u2 t2 = true then
                  let a := sub t1 u1
                  let b := sub t2 u2
                  if blt a b = true then
                    if a.limbs.size = 0 then b
                    else if log2Nat b + log2Nat a < log2Nat x + log2Nat y then gcdFuel b a fuel
                    else gcdFuel y (mod x y) fuel
                  else
                    if b.limbs.size = 0 then a
                    else if log2Nat a + log2Nat b < log2Nat x + log2Nat y then gcdFuel a b fuel
                    else gcdFuel y (mod x y) fuel
                else gcdFuel y (mod x y) fuel
              else gcdFuel y (mod x y) fuel
            else gcdFuel y (mod x y) fuel
        else gcdFuel y (mod x y) fuel
      else gcdFuel y (mod x y) fuel
    else gcdFuel y (mod x y) fuel

/-- **`Nat.gcd x y`** (Lehmer's method, checked, with Euclid steps as the fallback). -/
def gcd (x y : Natural) : Natural :=
  if blt x y = true then gcdFuel y x (y.limbs.size * 128 + 2)
  else gcdFuel x y (x.limbs.size * 128 + 2)

end IxMP.Natural

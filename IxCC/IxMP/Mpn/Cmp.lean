/-!
# Comparison kernel (`IxMP.Mpn.Cmp`)

`cmpN a aOff b bOff n` compares two windows of `n` limbs from the most significant limb down and stops
at the first limb that differs. Its value is stated in `IxMP.Mpn.Proof.Cmp`:
`cmpN … = compare (natOfWindow a aOff n) (natOfWindow b bOff n)`.

Code shape as in `IxMP.Mpn.Add` (proof-indexed loads, unsigned compares on the loaded limbs, step-1
countdown so `peelAndBceFastLoops` eliminates every bounds check and header reload).
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- Compare limbs `k - 1` down to `0` of the windows `a[aOff, n)` and `b[bOff, n)`. -/
def cmpNLoop (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) : (k : Nat) → k ≤ n → Ordering
  | 0, _ => .eq
  | k + 1, hk =>
    let x := a[aOff + k]'(by omega)
    let y := b[bOff + k]'(by omega)
    if x = y then cmpNLoop a aOff b bOff n ha hb k (by omega)
    else if x < y then .lt
    else .gt

/-- **`cmpN`**: compare the windows `a[aOff, n)` and `b[bOff, n)` as numbers. -/
def cmpN (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) : Ordering :=
  cmpNLoop a aOff b bOff n ha hb n (Nat.le_refl n)

end IxMP.Mpn

import IxMP.Nat.MulFast
import IxMP.Nat.Bits

/-!
# Powers of naturals (`IxMP.Nat.Pow`)

`pow x k` (`x ^ k`, `x ^ 0 = 1`): binary powering from the least significant bit of `k`, on
`IxMP.Natural.mul` (`powLoop acc base k = acc * base ^ k`); the last squaring is skipped. The one is
`ofNat 1` (its limb built by word operations, lane M finding 10). Multiplication goes through
`Natural.mul`, so a faster product (lane A's squaring, Karatsuba) reaches `pow` through `mul`'s dispatch.
Proved in `IxMP.Nat.Proof.Pow` (`toNat_pow : (pow x k).toNat = x.toNat ^ k`).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- Structural helper for `powLoop` driven by `fuel` (`k ≤ fuel` suffices). -/
def powLoopFuel (acc base : Natural) (k : Nat) : Nat → Natural
  | 0 => acc
  | fuel + 1 =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then mul acc base else acc
      if k / 2 = 0 then acc'
      else powLoopFuel acc' (mul base base) (k / 2) fuel

/-- `acc * base ^ k`. -/
def powLoop (acc base : Natural) (k : Nat) : Natural :=
  powLoopFuel acc base k k

/-- **`x ^ k`**. -/
def pow (x : Natural) (k : Nat) : Natural := powLoop (ofNat 1) x k

instance : HPow Natural Nat Natural := ⟨pow⟩

end IxMP.Natural

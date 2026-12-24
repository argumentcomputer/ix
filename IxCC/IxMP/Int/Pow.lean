import IxMP.Int.Ops

/-!
# Powers of integers (`IxMP.Int.Pow`)

`Integer.pow x k` is Lean's `Int.pow` (`x ^ k`, `0 ^ 0 = 1`): the magnitude by binary powering on
lane A's `Natural.sqrFast` and `Natural.mulFast` (`powLoop`), negative exactly when `x` is and `k` is
odd. Proved in `IxMP.Int.Proof.Pow` (`toInt_pow`, no side condition; no cap on `k`: a huge power
stops with a heap resource failure, as any allocation that does not fit).
-/

set_option autoImplicit false

namespace IxMP.Integer

/-- `acc * b ^ k` by binary powering: multiply in `b` for an odd `k`, square `b` while bits remain
(not after the last one). -/
def powLoop (b acc : Natural) (k : Nat) : Natural :=
  if h : k = 0 then acc
  else
    let acc := if k % 2 == 1 then Natural.mulFast acc b else acc
    if k / 2 = 0 then acc else powLoop (Natural.sqrFast b) acc (k / 2)
termination_by k
decreasing_by omega

/-- **The power** `x ^ k` (Lean's `Int.pow`). -/
def pow (x : Integer) (k : Nat) : Integer :=
  mk' (x.isNeg && k % 2 == 1) (powLoop x.mag (Natural.ofNat 1) k)

end IxMP.Integer

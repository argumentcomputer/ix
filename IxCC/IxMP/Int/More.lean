import IxMP.Int.Div
import IxMP.Nat.Gcd
import IxMP.Nat.Decimal

/-!
# The rest of the `Int` table (`IxMP.Int.More`)

On `IxMP.Integer`: `sign`, the two's complement operations `not`, `shiftLeft`, `shiftRight` (Lean's
`Int.not`, `<<<`, `>>>`: the integer as an infinite two's complement bit string), `gcd`, `lcm` (naturals,
Lean's `Int.gcd`, `Int.lcm`), `toDecimalChars`/`toDecimal` (Lean's
`Int.repr`), `divExact` (Lean's `Int.divExact`: the Euclidean quotient). Proved in `IxMP.Int.Proof.More`.
Lean's `Int.toNat?` has no executable counterpart returning `Option Natural`: an `Option` holding a limb
array boxes every limb array of the program (measured, `notes/algs.md`); `toNat?_eq` states it through
`nonneg` and `toNatural` instead.

Negative integers in two's complement: `x = -(m)` with `m > 0` is `negSucc (m - 1)`, so `not x = m - 1`,
`x >>> s = -(((m - 1) >>> s) + 1)` and `x <<< s = -(m <<< s)`; the magnitudes go through lane M's
`Natural.pred`, `shiftRight`, `shiftLeft`. First-order code only.
-/

set_option autoImplicit false

namespace IxMP.Integer

/-- **The sign** `-1`, `0` or `1` (Lean's `Int.sign`). -/
def sign (x : Integer) : Integer :=
  if x.mag.limbs.size = 0 then x
  else if x.isNeg then negSucc 0 else ofNat 1

/-- **Bitwise not** in two's complement, `-x - 1` (Lean's `Int.not`). -/
def not (x : Integer) : Integer :=
  if x.isNeg then ofNatural (Natural.pred x.mag) else mk' true (succN x.mag)

/-- **Right shift** in two's complement, `⌊x / 2^s⌋` (Lean's `Int.shiftRight`). -/
def shiftRight (x : Integer) (s : Nat) : Integer :=
  if x.isNeg then mk' true (succN (Natural.shiftRight (Natural.pred x.mag) s))
  else ofNatural (Natural.shiftRight x.mag s)

/-- **Left shift**, `x * 2^s` (Lean's `Int.shiftLeft`). -/
def shiftLeft (x : Integer) (s : Nat) : Integer := mk' x.isNeg (Natural.shiftLeft x.mag s)

/-- **The greatest common divisor** of the absolute values (Lean's `Int.gcd`, a natural). -/
def gcd (x y : Integer) : Natural := Natural.gcd x.mag y.mag
/-- **The least common multiple** of the absolute values (Lean's `Int.lcm`: `|x| * |y| / gcd`). -/
def lcm (x y : Integer) : Natural := Natural.div (Natural.mulFast x.mag y.mag) (Natural.gcd x.mag y.mag)


/-- **The decimal digits**, a minus sign first for a negative integer (the characters of Lean's
`Int.repr`). -/
def toDecimalChars (x : Integer) : List Char :=
  if x.isNeg then '-' :: Natural.toDecimalChars x.mag else Natural.toDecimalChars x.mag

/-- **The decimal representation** (Lean's `Int.repr`). -/
def toDecimal (x : Integer) : String := String.ofList (toDecimalChars x)

/-- **Exact division** (Lean's `Int.divExact`, whose divisibility hypothesis is the caller's: the
Euclidean quotient). -/
def divExact (x y : Integer) : Integer := ediv x y

end IxMP.Integer

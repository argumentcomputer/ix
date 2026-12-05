import IxMP.Int.Ops
import IxMP.Nat.Div

/-!
# Integer division, the four conventions (`IxMP.Int.Div`)

`ediv`/`emod` (Euclidean; Lean's `/`, `%`), `tdiv`/`tmod` (toward zero), `fdiv`/`fmod` (floor) and
`bdiv`/`bmod` (balanced, modulus a natural) on `IxMP.Integer`, over **any** natural division `div`,
`mod : Natural → Natural → Natural` (the `…With` forms; each takes the ones it uses). Proved in `IxMP.Int.Proof.Div` for every `div`,
`mod` satisfying `IxMP.Spec.DivModOk` (`x / 0 = 0`, `x % 0 = x`), so lane M's `Natural.div`/`mod` plug in
without change: `ediv := edivWith Natural.div Natural.mod`, and the theorem by applying
`toInt_edivWith` to `div_mod_ok`.

The magnitudes are divided once (`q = |x| / |y|`, `r = |x| % |y|`) and the signs fix the result: the
Euclidean and floor quotients add one to `q` when the rounding goes away from zero and `r ≠ 0`; the
remainders take `|y| - r`. No decision of a conjunction (lane R's rule): nested `if`s.
-/

set_option autoImplicit false

namespace IxMP.Integer

section
variable (div mod : Natural → Natural → Natural)

/-- `q + 1`. -/
def succN (q : Natural) : Natural := Natural.add q (Natural.ofNat 1)

/-- **Euclidean division** `x / y` (Lean's `Int.ediv`) over `div`, `mod`. -/
def edivWith (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then y
  else
    let q := div x.mag y.mag
    if x.isNeg then
      if (mod x.mag y.mag).limbs.size = 0 then mk' (!y.isNeg) q else mk' (!y.isNeg) (succN q)
    else mk' y.isNeg q

/-- **Euclidean remainder** `x % y` (Lean's `Int.emod`), never negative for `y ≠ 0`. -/
def emodWith (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then x
  else
    let r := mod x.mag y.mag
    if x.isNeg then
      if r.limbs.size = 0 then ofNatural r else ofNatural (Natural.sub y.mag r)
    else ofNatural r

/-- **Truncating division** (Lean's `Int.tdiv`). -/
def tdivWith (x y : Integer) : Integer := mk' (x.isNeg != y.isNeg) (div x.mag y.mag)

/-- **Truncating remainder** (Lean's `Int.tmod`), the sign of the dividend. -/
def tmodWith (x y : Integer) : Integer := mk' x.isNeg (mod x.mag y.mag)

/-- **Floor division** (Lean's `Int.fdiv`). -/
def fdivWith (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then y
  else
    let q := div x.mag y.mag
    if x.isNeg == y.isNeg then ofNatural q
    else if (mod x.mag y.mag).limbs.size = 0 then mk' true q else mk' true (succN q)

/-- **Floor remainder** (Lean's `Int.fmod`), the sign of the divisor. -/
def fmodWith (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then x
  else
    let r := mod x.mag y.mag
    if x.isNeg == y.isNeg then mk' x.isNeg r
    else if r.limbs.size = 0 then ofNatural r
    else mk' y.isNeg (Natural.sub y.mag r)

/-- **Balanced remainder** `bmod x m` (Lean's `Int.bmod`, `m` a natural): the Euclidean remainder `r`
when `2r < m`, else `r - m`. -/
def bmodWith (x : Integer) (m : Natural) : Integer :=
  if m.limbs.size = 0 then x
  else
    let r := emodWith mod x (ofNatural m)
    if Natural.blt (Natural.add r.mag r.mag) m then r else mk' true (Natural.sub m r.mag)

/-- **Balanced division** `bdiv x m` (Lean's `Int.bdiv`): the Euclidean quotient, plus one when the
balanced remainder is the negative one. -/
def bdivWith (x : Integer) (m : Natural) : Integer :=
  if m.limbs.size = 0 then ofNatural m
  else
    let q := edivWith div mod x (ofNatural m)
    let r := emodWith mod x (ofNatural m)
    if Natural.blt (Natural.add r.mag r.mag) m then q else add q (ofNat 1)

end

/-! ## The divisions on lane M's `Natural.div`, `Natural.mod`

Each is the `…With` form above with lane M's functions written in, except that one long division is
enough: `ediv`, `fdiv` decide whether the division is exact by multiplying back (`q * |y| = |x|`), and `bdiv`
takes its remainder as `x - q * m` (lane S measured the second division: `fdiv`, `bdiv` at 2,000 by 1,000
limbs cost twice `ediv`). First-order code, because a
function passed as an argument reaches the compiled program as a closure, and the arrays that cross
it lose their packed kind in every operation of the program (measured: `notes/algs.md`, "Closures").
`IxMP.Int.Proof.Div` proves each equal to its `…With` form (by `rfl`; `ediv`, `fdiv` through the
exactness test `beq_mulFast_div`; `bdiv` through its value). -/

/-- **Euclidean division** `x / y` (Lean's `Int.ediv`). -/
def ediv (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then y
  else
    let q := Natural.div x.mag y.mag
    if x.isNeg then
      if Natural.beq (Natural.mulFast q y.mag) x.mag then mk' (!y.isNeg) q else mk' (!y.isNeg) (succN q)
    else mk' y.isNeg q

/-- **Euclidean remainder** `x % y` (Lean's `Int.emod`). -/
def emod (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then x
  else
    let r := Natural.mod x.mag y.mag
    if x.isNeg then
      if r.limbs.size = 0 then ofNatural r else ofNatural (Natural.sub y.mag r)
    else ofNatural r

/-- **Truncating division** (Lean's `Int.tdiv`). -/
def tdiv (x y : Integer) : Integer := mk' (x.isNeg != y.isNeg) (Natural.div x.mag y.mag)

/-- **Truncating remainder** (Lean's `Int.tmod`). -/
def tmod (x y : Integer) : Integer := mk' x.isNeg (Natural.mod x.mag y.mag)

/-- **Floor division** (Lean's `Int.fdiv`). -/
def fdiv (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then y
  else
    let q := Natural.div x.mag y.mag
    if x.isNeg == y.isNeg then ofNatural q
    else if Natural.beq (Natural.mulFast q y.mag) x.mag then mk' true q else mk' true (succN q)

/-- **Floor remainder** (Lean's `Int.fmod`). -/
def fmod (x y : Integer) : Integer :=
  if y.mag.limbs.size = 0 then x
  else
    let r := Natural.mod x.mag y.mag
    if x.isNeg == y.isNeg then mk' x.isNeg r
    else if r.limbs.size = 0 then ofNatural r
    else mk' y.isNeg (Natural.sub y.mag r)

/-- **Balanced remainder** (Lean's `Int.bmod`, the modulus a natural). -/
def bmod (x : Integer) (m : Natural) : Integer :=
  if m.limbs.size = 0 then x
  else
    let r := emod x (ofNatural m)
    if Natural.blt (Natural.add r.mag r.mag) m then r else mk' true (Natural.sub m r.mag)

/-- **Balanced division** (Lean's `Int.bdiv`). -/
def bdiv (x : Integer) (m : Natural) : Integer :=
  if m.limbs.size = 0 then ofNatural m
  else
    let q := ediv x (ofNatural m)
    let r := sub x (mul q (ofNatural m))
    if Natural.blt (Natural.add r.mag r.mag) m then q else add q (ofNat 1)

instance : Div Integer := ⟨ediv⟩
instance : Mod Integer := ⟨emod⟩

end IxMP.Integer

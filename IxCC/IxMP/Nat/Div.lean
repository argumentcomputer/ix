import IxMP.Nat.DivLimb
import IxMP.Mpn.DivN

/-!
# Division of naturals (`IxMP.Nat.Div`)

`div x y` and `mod x y`: Lean's `x / y` and `x % y` (`x / 0 = 0`, `x % 0 = x`).

* `y` of one limb: `divLimb`, `modLimb` (`IxMP.Nat.DivLimb`);
* `x` shorter than `y`: the quotient is `0` and the remainder `x`;
* otherwise `divModCore`: long division (`IxMP.Mpn.divLoop`) of `x * 2^s` by `y * 2^s`, where `s` is the
  number of leading zero bits of `y`'s top limb (so the divisor's top limb is at least `2^63`), both
  shifted by `IxMP.Mpn.lshiftPush` into fresh arrays: the numerator's array, `x.size + 1` limbs, is the
  working array, and after the loop it holds the remainder times `2^s` in its first `y.size` limbs and
  the quotient above them. The quotient is copied out (`appendFrom`); the remainder is cut to
  `y.size` limbs (`popTo`) and shifted back (`IxMP.Mpn.rshiftPush`).

Proved in `IxMP.Nat.Proof.Div` (`div_mod_ok`: `IxMP.Spec.DivModOk`, with no side condition).

**Code shape.** The divisor's normalized top limb, from which the reciprocal is computed, is built
with word operations from its two top limbs (`(t <<< s) + ((t2 >>> 1) >>> (63 - s))`), each loaded
limb read by the binding right after its load (lane M finding 8). The zero quotient is an array
built by `appendFrom` (finding 10), as in `divLimb`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `a` cut to its first `n` limbs (by `pop`; in place when `a` is not shared). -/
def popTo (a : Array UInt64) (n : Nat) : Array UInt64 :=
  if _h : n < a.size then popTo a.pop n else a
termination_by a.size
decreasing_by rw [Array.size_pop]; omega

/-- **The long division of `a` by `b`**, for `2 ≤ b.size ≤ a.size` with a non-zero top limb of `b`:
`a.size + 1` limbs, the remainder times `2^s` in `[0, b.size)` and the quotient in
`[b.size, a.size + 1)`, where `s = clz` of `b`'s top limb. -/
def divModCore (a b : Array UInt64) : Array UInt64 :=
  if h : 2 ≤ b.size then
    let t := b[b.size - 1]
    let s := IxMP.Word.clz t
    let sh := 63 - s
    let t2 := b[b.size - 2]
    let lo := (t2 >>> 1) >>> sh
    let v := (t <<< s) + lo
    Mpn.divLoop (Mpn.lshiftPush a s) (Mpn.lshiftPush b s).pop (Mpn.recip v) (a.size + 1 - b.size)
  else a

/-- The limbs of `a / b` (not normalized), for canonical `a`, `b` with `2 ≤ b.size ≤ a.size`. -/
def divLimbsN (a b : Array UInt64) : Array UInt64 :=
  appendFrom (Array.emptyWithCapacity (a.size + 1 - b.size)) (divModCore a b) b.size

/-- The limbs of `a % b` (not normalized), for canonical `a`, `b` with `2 ≤ b.size ≤ a.size`. -/
def modLimbsN (a b : Array UInt64) : Array UInt64 :=
  if h : 0 < b.size then
    let t := b[b.size - 1]
    let s := IxMP.Word.clz t
    Mpn.rshiftPush (popTo (divModCore a b) b.size) s
  else a

/-- **`x / y`** (`0` when `y = 0`). -/
def div (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if h1 : y.limbs.size = 1 then divLimb x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else ofLimbs (divLimbsN x.limbs y.limbs)

/-- **`x % y`** (`x` when `y = 0`). -/
def mod (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then x
  else if h1 : y.limbs.size = 1 then modLimb x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then x
  else ofLimbs (modLimbsN x.limbs y.limbs)

instance : Div Natural := ⟨div⟩
instance : Mod Natural := ⟨mod⟩

end IxMP.Natural

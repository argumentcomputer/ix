import IxMP.Nat.Basic
import IxMP.Mpn.Div
import IxMP.Mpn.Shift
import IxMP.Nat.Mul

/-!
# Division of a natural by a limb (`IxMP.Nat.DivLimb`)

`divLimb x d` and `modLimb x d`: Lean's `x / d` and `x % d` for a limb `d` (`x / 0 = 0`, `x % 0 = x`).
For `d ≠ 0` the divisor is normalized: `s = clz d`, the numerator `x * 2^s` (`IxMP.Mpn.lshiftPush`, one
more limb) is divided in place by `d * 2^s` (`IxMP.Mpn.divRem1N`, top bit set) into an array with one
scratch limb; the quotient is unchanged by the scaling and the remainder is shifted back.
Proved in `IxMP.Nat.Proof.DivLimb` (`divLimb_modLimb`: `IxMP.Spec.DivModOk`).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The quotient limbs of `a` by `d ≠ 0` (`a.size + 1` of them), then the remainder times `2^clz d`. -/
def divLimbCore (a : Array UInt64) (d : UInt64) : Array UInt64 :=
  let s := IxMP.Word.clz d
  let dn := d <<< s
  let sh := Mpn.lshiftPush a s
  Mpn.divRem1N (sh.push dn) sh.size dn

/-- **`x / d`** for a limb `d` (`0` when `d = 0`). -/
def divLimb (x : Natural) (d : UInt64) : Natural :=
  if d = 0 then ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else ofLimbs (divLimbCore x.limbs d).pop

/-- **`x % d`** for a limb `d` (`x` when `d = 0`). -/
def modLimb (x : Natural) (d : UInt64) : Natural :=
  if d = 0 then x
  else
    let res := divLimbCore x.limbs d
    if h : 0 < res.size then
      let s := IxMP.Word.clz d
      let r := res[res.size - 1] >>> s
      ofLimbs ((Array.emptyWithCapacity (res.size % 2 + 1)).push r)
    else x

end IxMP.Natural

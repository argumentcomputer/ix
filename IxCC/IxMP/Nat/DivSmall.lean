import IxMP.Nat.DivLimb

/-!
# Division by a limb, straight-line for one and two limbs (`IxMP.Nat.DivSmall`)

`divW x d` and `modW x d`: `x / d` and `x % d` for a limb `d ≠ 0`, as `divLimb`/`modLimb`
(`IxMP.Nat.DivLimb`), with two straight-line paths that allocate only their result:

* `x` of one limb `a`: `a / d` and `a % d` (the pinned word division);
* `x` of two limbs `x1 x0`: the top limb by the word division (`q1 = x1 / d`, `r1 = x1 % d`), then
  `r1 2^64 + x0` by the normalized `d` (`dn = d <<< s`, `s = clz d`) with its reciprocal
  (Möller–Granlund, `IxMP.Mpn.divQ`, `divR`: the step `divRem1N` takes per limb), the remainder
  shifted back.

Other sizes go to `divLimb`/`modLimb`. Proved in `IxMP.Nat.Proof.DivSmall` (`divW_modW`:
`IxMP.Spec.DivModOk` for every `d ≠ 0`).

**Code shape.** Each loaded limb is read by the binding right after its load (lane M finding 8); the
results are pushed from computed words into a fresh array (lane S's R5).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- **`x / d`** for a limb `d ≠ 0` (straight-line for one and two limbs). -/
def divW (x : Natural) (d : UInt64) : Natural :=
  if h1 : x.limbs.size = 1 then
    let a := x.limbs[0]
    let q := a / d
    ofLimbs ((Array.emptyWithCapacity 1).push q)
  else if h2 : x.limbs.size = 2 then
    let x1 := x.limbs[1]
    let q1 := x1 / d
    let r1 := x1 % d
    let s := IxMP.Word.clz d
    let dn := d <<< s
    let x0 := x.limbs[0]
    let hi := (r1 <<< s) + ((x0 >>> 1) >>> (63 - s))
    let lo := x0 <<< s
    let v := Mpn.recip dn
    let q0 := Mpn.divQ dn v hi lo
    ofLimbs (((Array.emptyWithCapacity 2).push q0).push q1)
  else divLimb x d

/-- **`x % d`** for a limb `d ≠ 0` (straight-line for one and two limbs). -/
def modW (x : Natural) (d : UInt64) : Natural :=
  if h1 : x.limbs.size = 1 then
    let a := x.limbs[0]
    let r := a % d
    ofLimbs ((Array.emptyWithCapacity 1).push r)
  else if h2 : x.limbs.size = 2 then
    let x1 := x.limbs[1]
    let r1 := x1 % d
    let s := IxMP.Word.clz d
    let dn := d <<< s
    let x0 := x.limbs[0]
    let hi := (r1 <<< s) + ((x0 >>> 1) >>> (63 - s))
    let lo := x0 <<< s
    let v := Mpn.recip dn
    let r := Mpn.divR dn v hi lo
    ofLimbs ((Array.emptyWithCapacity 1).push (r >>> s))
  else modLimb x d

end IxMP.Natural

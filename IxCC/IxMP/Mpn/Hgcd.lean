import IxMP.Word
import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Bits
import IxMP.Nat.MulFast
import IxMP.Nat.Div
import IxMP.Nat.Lehmer
import IxMP.Nat.Gcd

/-!
# Subquadratic recursive half-GCD (`IxMP.Mpn.Hgcd`)

Möller's matrix form of the recursive half-GCD (`hgcd`) above `hgcdThreshold` limbs (256 limbs),
with exact unimodular check (`hgcdMatOk`, `hgcdApply`) and checked `gcdFast`.

`hgcd` is an unproved candidate oracle; `hgcdApply` checks `det = ±1` and non-negativity of
`M⁻¹ · [x; y]`. Proved unconditionally in `IxMP.Mpn.Proof.Hgcd`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Natural

/-- Operand size (in limbs) from which `hgcd` recurses and `gcdFast` uses half-GCD. -/
def hgcdThreshold : Nat := 256

/-- A 2×2 unimodular integer matrix `[[m00, m01], [m10, m11]]` with `det = +1` when `even = true`
(`m00 * m11 = m01 * m10 + 1`) and `det = -1` when `even = false` (`m01 * m10 = m00 * m11 + 1`). -/
structure HgcdMat where
  /-- Top-left entry. -/
  m00 : Natural
  /-- Top-right entry. -/
  m01 : Natural
  /-- Bottom-left entry. -/
  m10 : Natural
  /-- Bottom-right entry. -/
  m11 : Natural
  /-- Sign of determinant: `true` for `+1`, `false` for `-1`. -/
  even : Bool

/-- Monomorphic result of `hgcdApply`. -/
structure HgcdStep where
  /-- Whether the matrix check and non-negativity checks passed. -/
  ok : Bool
  /-- First reduced value when `ok = true`. -/
  a : Natural
  /-- Second reduced value when `ok = true`. -/
  b : Natural

/-- The 2×2 identity matrix. -/
def hgcdId : HgcdMat :=
  ⟨ofNat 1, ofNat 0, ofNat 0, ofNat 1, true⟩

/-- Exact determinant check: `m00 * m11 = m01 * m10 + 1` if `even`, else
`m01 * m10 = m00 * m11 + 1`. -/
def hgcdMatOk (m : HgcdMat) : Bool :=
  let ad := mulFast m.m00 m.m11
  let bc := mulFast m.m01 m.m10
  if m.even then Natural.beq ad (Natural.add bc (ofNat 1))
  else Natural.beq bc (Natural.add ad (ofNat 1))

/-- Apply `M⁻¹` to `[x; y]` after checking `hgcdMatOk m` (skipping the check when `m01 = m10 = 0`,
returning `(x, y)` unchanged). Returns `⟨false, x, y⟩` on any check failure or underflow. -/
def hgcdApply (m : HgcdMat) (x y : Natural) : HgcdStep :=
  if m.m01.limbs.size = 0 && m.m10.limbs.size = 0 then
    ⟨true, x, y⟩
  else if !hgcdMatOk m then
    ⟨false, x, y⟩
  else
    let t0 := mulFast m.m11 x
    let u0 := mulFast m.m01 y
    let t1 := mulFast m.m00 y
    let u1 := mulFast m.m10 x
    if m.even then
      if Natural.ble u0 t0 && Natural.ble u1 t1 then
        ⟨true, Natural.sub t0 u0, Natural.sub t1 u1⟩
      else
        ⟨false, x, y⟩
    else
      if Natural.ble t0 u0 && Natural.ble t1 u1 then
        ⟨true, Natural.sub u0 t0, Natural.sub u1 t1⟩
      else
        ⟨false, x, y⟩

/-- 2×2 matrix multiplication `m1 * m2`, using `Natural.mulFast`. -/
def hgcdMatMul (m1 m2 : HgcdMat) : HgcdMat :=
  ⟨Natural.add (mulFast m1.m00 m2.m00) (mulFast m1.m01 m2.m10),
   Natural.add (mulFast m1.m00 m2.m01) (mulFast m1.m01 m2.m11),
   Natural.add (mulFast m1.m10 m2.m00) (mulFast m1.m11 m2.m10),
   Natural.add (mulFast m1.m10 m2.m01) (mulFast m1.m11 m2.m11),
   m1.even == m2.even⟩

/-- Convert a 4-word `lehmerMat` output `[p, q, r, s] = [m11, m01, m10, m00]` to an `HgcdMat`. -/
def hgcdMatOfWords (p q r s : UInt64) : HgcdMat :=
  let limb (w : UInt64) : Natural := ofLimbs ((Array.emptyWithCapacity 1).push w)
  ⟨limb s, limb q, limb r, limb p, true⟩

/-- Base case for `hgcd`: accumulates `lehmerMat` steps until `b.limbs.size ≤ stopLimbs` or no
further word step applies. Unproved candidate. -/
def hgcdBase (fuel stopLimbs : Nat) (x y : Natural) (acc : HgcdMat) : HgcdMat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if y.limbs.size ≤ stopLimbs then acc
    else if hs : x.limbs.size ≤ y.limbs.size + 1 then
      if hx : 2 ≤ x.limbs.size then
        let wm := lehmerMat x.limbs y.limbs hx hs
        if hw : 4 ≤ wm.size then
          let p := wm[0]'(by omega)
          let q := wm[1]'(by omega)
          let r := wm[2]'(by omega)
          let s := wm[3]'(by omega)
          if (q ||| r) = 0 then acc
          else if matOk p q r s = 1 then
            let t1 := mulLimbN x p
            let u1 := mulLimbN y q
            if Natural.ble u1 t1 = true then
              let t2 := mulLimbN y s
              let u2 := mulLimbN x r
              if Natural.ble u2 t2 = true then
                let a := Natural.sub t1 u1
                let b := Natural.sub t2 u2
                if Natural.blt a b = true then acc
                else
                  let step := hgcdMatOfWords p q r s
                  hgcdBase f stopLimbs a b (hgcdMatMul acc step)
              else acc
            else acc
          else acc
        else acc
      else acc
    else acc

/-- **Möller recursive half-GCD candidate** for `x > y`. Unproved: callers verify the returned
matrix via `hgcdApply`. -/
def hgcd (fuel : Nat) (x y : Natural) : HgcdMat :=
  match fuel with
  | 0 => hgcdId
  | f + 1 =>
    let n := x.limbs.size
    if n < 2 || y.limbs.size < 2 || Natural.ble x y = true then
      hgcdId
    else if n < hgcdThreshold then
      hgcdBase (n * 4 + 4) (n / 2 + 1) x y hgcdId
    else
      let p := n / 2
      if y.limbs.size ≤ p then
        hgcdId
      else
        let a1 := hiNat x p
        let b1 := hiNat y p
        if b1.limbs.size = 0 || Natural.ble a1 b1 = true then
          hgcdId
        else
          let m1 := hgcd f a1 b1
          let st1 := hgcdApply m1 x y
          if !st1.ok then
            hgcdId
          else if st1.b.limbs.size ≤ p || st1.b.limbs.size = 0 ||
              Natural.ble st1.a st1.b = true then
            m1
          else
            let qr := divModFast st1.a st1.b
            let mQ : HgcdMat := ⟨qr.q, ofNat 1, ofNat 1, ofNat 0, false⟩
            let m1' := hgcdMatMul m1 mQ
            let a' := st1.b
            let b' := qr.r
            if b'.limbs.size ≤ p || a'.limbs.size ≤ p + 1 || 2 * p ≤ a'.limbs.size then
              m1'
            else
              let l := 2 * p - a'.limbs.size
              if l = 0 || a'.limbs.size ≤ l + 1 then
                m1'
              else
                let a2 := hiNat a' l
                let b2 := hiNat b' l
                if b2.limbs.size = 0 || Natural.ble a2 b2 = true then
                  m1'
                else
                  let m2 := hgcd f a2 b2
                  hgcdMatMul m1' m2

/-- Fuel-driven checked GCD using `hgcd` above `hgcdThreshold` limbs, delegating smaller operands
to `IxMP.Natural.gcd` and falling back to one Euclid step if `hgcd` fails or does not decrease
`log2Nat x + log2Nat y`. Expects `y.toNat ≤ x.toNat` and `log2Nat x + log2Nat y < fuel`. -/
def gcdFastFuel (x y : Natural) : Nat → Natural
  | 0 => x
  | fuel + 1 =>
    if y.limbs.size = 0 then x
    else if h1 : y.limbs.size = 1 then gcdLimb x (y.limbs[0]'(by omega))
    else if y.limbs.size < hgcdThreshold then
      Natural.gcd x y
    else if x.limbs.size ≤ y.limbs.size + 1 then
      let m := hgcd (x.limbs.size + 2) x y
      let st := hgcdApply m x y
      if st.ok = true then
        if Natural.blt st.a st.b = true then
          if st.a.limbs.size = 0 then st.b
          else if log2Nat st.b + log2Nat st.a < log2Nat x + log2Nat y then
            gcdFastFuel st.b st.a fuel
          else
            gcdFastFuel y (Natural.mod x y) fuel
        else
          if st.b.limbs.size = 0 then st.a
          else if log2Nat st.a + log2Nat st.b < log2Nat x + log2Nat y then
            gcdFastFuel st.a st.b fuel
          else
            gcdFastFuel y (Natural.mod x y) fuel
      else
        gcdFastFuel y (Natural.mod x y) fuel
    else
      gcdFastFuel y (Natural.mod x y) fuel

/-- **Subquadratic GCD** using checked recursive half-GCD above `hgcdThreshold` limbs and
`IxMP.Natural.gcd` below. -/
def gcdFast (x y : Natural) : Natural :=
  if Natural.blt x y = true then gcdFastFuel y x (y.limbs.size * 128 + 2)
  else gcdFastFuel x y (x.limbs.size * 128 + 2)

end IxMP.Mpn

import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.DivSmall
import IxMP.Mpn.Row

/-!
# Lehmer's step for `gcd` (`IxMP.Nat.Lehmer`)

The pieces of `IxMP.Natural.gcd` (`IxMP.Nat.Gcd`) other than the recursion:

* `wordGcd a b`: `Nat.gcd` of two words (Euclid with the word remainder, a pinned `div`);
* `gcdLimb x d`: `Nat.gcd x d` for a limb `d ≠ 0` (`x % d` by `modW`, then `wordGcd`);
* `mulLimbN x w`: `x * w` for a limb `w` (`IxMP.Mpn.mulRow` into a fresh array of `x.size + 1` limbs);
* `matOk p q r s`: the proved check `p s = q r + 1` (on 128-bit products);
* `lehmerMat a b`: **an unproved candidate** for the cofactor matrix of Lehmer's method (D. H. Lehmer,
  "Euclid's algorithm for large numbers", 1938; Knuth, TAOCP vol. 2, 4.5.2, algorithm L): Euclid on the
  leading 64 bits of `a` and `b` (taken at the same bit position), with the cofactors tracked as a
  matrix of non-negative words of determinant one, stopping before a step that could make one of the
  full-precision results negative.

How `gcd` uses them (Möller's matrix form, "On Schönhage's algorithm and subquadratic integer gcd
computation", 2008, section 2): `lehmerMat` returns `[p, q, r, s]` such that, for the leading words
`â`, `b̂`, the reduced words are `x̂ = p â - q b̂`, `ŷ = s b̂ - r â`; `gcd` accepts the matrix only when
`matOk p q r s = 1` and the full-precision `p x ≥ q y` and `s y ≥ r x` (`Natural.ble`), and then
continues on `p x - q y` and `s y - r x`, whose gcd is `gcd x y` because the matrix is unimodular
(`IxMP.Natural.gcd_unimodular`). Any other outcome falls back to a proved Euclid step. So nothing about
`lehmerMat` needs a proof; it only decides how much each step gains.

`lehmerMat`'s loop keeps `â = m00 x̂ + m01 ŷ` and `b̂ = m10 x̂ + m11 ŷ` (all words, no overflow: each
product is at most `â` or `b̂`). Writing `â 2^h + α₀` and `b̂ 2^h + β₀` for the full numbers, the
full-precision results lie above `2^h (x̂ - m01)` and `2^h (ŷ - m10)`, so the loop stops before a step
after which `x̂ < m01` or `ŷ < m10`. It stops near `x̂, ŷ ≈ 2^32`: about 32 bits per step.

**Code shape.** No pair: the matrix is a four-limb array pushed from computed words (lane S's R2,
R5). The loop's state is six words and a fuel counter. The leading words are built from limbs each
read by the binding after its load (lane M finding 8), the shorter operand's missing limb by a
separate branch rather than a join over a limb (finding 11); every `let` is bound inside the branch that
uses it (rule R13: the grounded verifier's value check). Decisions are single comparisons
(rule R10).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- Structural helper for `wordGcd` (`fuel = 130` exceeds `log2 (2^128)`). -/
def wordGcdLoop (a b : UInt64) : Nat → UInt64
  | 0 => a
  | fuel + 1 => if b = 0 then a else wordGcdLoop b (a % b) fuel

/-- **`Nat.gcd` of two words** (Euclid). -/
def wordGcd (a b : UInt64) : UInt64 :=
  if a < b then wordGcdLoop b a 130 else wordGcdLoop a b 130

/-- **`Nat.gcd x d`** for a limb `d ≠ 0`, as a natural of at most one limb. -/
def gcdLimb (x : Natural) (d : UInt64) : Natural :=
  if h1 : x.limbs.size = 1 then
    let a := x.limbs[0]
    let g := wordGcd a d
    ofLimbs ((Array.emptyWithCapacity 1).push g)
  else
    let r := modW x d
    if h : 0 < r.limbs.size then
      let w := r.limbs[0]
      let g := wordGcd d w
      ofLimbs ((Array.emptyWithCapacity 1).push g)
    else ofLimbs ((Array.emptyWithCapacity 1).push d)

/-- **`x * w`** for a limb `w`. -/
def mulLimbN (x : Natural) (w : UInt64) : Natural :=
  ofLimbs (Mpn.mulRow (x.limbs.push 0) x.limbs w)

/-- **The check of a cofactor matrix**: `1` exactly when `p s = q r + 1` (compared as 128-bit
products). -/
def matOk (p q r s : UInt64) : UInt64 :=
  let ph := IxMP.Word.mulWideHi p s
  let pl := IxMP.Word.mulWideLo p s
  let qh := IxMP.Word.mulWideHi q r
  let ql := IxMP.Word.mulWideLo q r
  let l1 := IxMP.Word.addCarryLo ql 1 0
  let c := IxMP.Word.addCarryOut ql 1 0
  let h1 := qh + c
  if pl = l1 then (if ph = h1 then 1 else 0) else 0

/-- The candidate matrix `[p, q, r, s] = [m11, m01, m10, m00]`. -/
def lehmerOut (m00 m01 m10 m11 : UInt64) : Array UInt64 :=
  ((((Array.emptyWithCapacity 4).push m11).push m01).push m10).push m00

/-- Euclid on the leading words `x`, `y` with the matrix `[[m00, m01], [m10, m11]]` (unproved: see the
module docstring). -/
def lehmerLoop (x y m00 m01 m10 m11 : UInt64) : Nat → Array UInt64
  | 0 => lehmerOut m00 m01 m10 m11
  | k + 1 =>
    if y ≤ x then
      if y = 0 then lehmerOut m00 m01 m10 m11
      else
        let q := x / y
        let x' := x - q * y
        let n01 := m01 + q * m00
        let n11 := m11 + q * m10
        if n01 ≤ x' then lehmerLoop x' y m00 n01 m10 n11 k
        else lehmerOut m00 m01 m10 m11
    else
      if x = 0 then lehmerOut m00 m01 m10 m11
      else
        let q := y / x
        let y' := y - q * x
        let n00 := m00 + q * m01
        let n10 := m10 + q * m11
        if n10 ≤ y' then lehmerLoop x y' n00 m01 n10 m11 k
        else lehmerOut m00 m01 m10 m11

/-- **A candidate cofactor matrix** for `a` (at least two limbs) and `b` (as many limbs, or one
fewer): Euclid on their leading 64 bits at `a`'s top bit (unproved; `gcd` checks it). -/
def lehmerMat (a b : Array UInt64) (h : 2 ≤ a.size) (hb : a.size ≤ b.size + 1) : Array UInt64 :=
  if h2 : a.size ≤ b.size then
    let t := a[a.size - 1]
    let s := IxMP.Word.clz t
    let sh := 63 - s
    let t2 := a[a.size - 2]
    let lo := (t2 >>> 1) >>> sh
    let xh := (t <<< s) + lo
    let u := b[a.size - 1]
    let uh := u <<< s
    let u2 := b[a.size - 2]
    let ulo := (u2 >>> 1) >>> sh
    lehmerLoop xh (uh + ulo) 1 0 0 1 128
  else
    let t := a[a.size - 1]
    let s := IxMP.Word.clz t
    let sh := 63 - s
    let t2 := a[a.size - 2]
    let lo := (t2 >>> 1) >>> sh
    let xh := (t <<< s) + lo
    let u2 := b[a.size - 2]
    let ulo := (u2 >>> 1) >>> sh
    lehmerLoop xh ulo 1 0 0 1 128

end IxMP.Natural

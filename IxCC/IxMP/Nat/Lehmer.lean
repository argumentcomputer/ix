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

/-- Emit `[p, q, r, s]` with `p * s = q * r + 1` from `(u00, u01, u10, u11, even)`. -/
@[inline] def lehmerEmit (u00 u01 u10 u11 : UInt64) (even : Bool) : Array UInt64 :=
  if even then lehmerOut u11 u01 u10 u00 else lehmerOut u01 u11 u00 u10

/-- Fast 2-by-1 quotient estimate `⌊(u1 * 2^64 + u0) / d⌋` for normalized `d ≥ 2^63` and `u1 < d`. -/
@[inline] def divWide21Est (u1 u0 d : UInt64) : UInt64 :=
  let b : UInt64 := (1 : UInt64) <<< 32
  let m : UInt64 := b - 1
  let vn1 := d >>> 32
  let vn0 := d &&& m
  let un1 := u0 >>> 32
  let un0 := u0 &&& m
  let q1 := u1 / vn1
  let r1 := u1 - q1 * vn1
  let a1 : UInt64 := if b ≤ q1 then 1 else if (r1 <<< 32) + un1 < q1 * vn0 then 1 else 0
  let q1' := q1 - a1
  let r1' := r1 + a1 * vn1
  let a2 : UInt64 :=
    if r1' < b then (if b ≤ q1' then 1 else if (r1' <<< 32) + un1 < q1' * vn0 then 1 else 0) else 0
  let q1'' := q1' - a2
  let un21 := (u1 <<< 32) + un1 - q1'' * d
  let q0 := un21 / vn1
  let r0 := un21 - q0 * vn1
  let c1 : UInt64 := if b ≤ q0 then 1 else if (r0 <<< 32) + un0 < q0 * vn0 then 1 else 0
  let q0' := q0 - c1
  let r0' := r0 + c1 * vn1
  let c2 : UInt64 :=
    if r0' < b then (if b ≤ q0' then 1 else if (r0' <<< 32) + un0 < q0' * vn0 then 1 else 0) else 0
  (q1'' <<< 32) + (q0' - c2)

/-- Candidate quotient `q ≥ 1` of 128-bit `(ah, al) / (bh, bl)` for `bh ≠ 0`, or `0` if `q ≥ 2^64`. -/
@[inline] def div128QEst (ah al bh bl : UInt64) : UInt64 :=
  let s := IxMP.Word.clz bh
  if s = 0 then 0
  else
    let invS := (64 : UInt64) - s
    let btop := (bh <<< s) ||| (bl >>> invS)
    let a2 := ah >>> invS
    if a2 < btop then
      let a1 := (ah <<< s) ||| (al >>> invS)
      divWide21Est a2 a1 btop
    else 0

/-- Jebelean exact double-word stopping criterion for a candidate Lehmer step. -/
@[inline] def lehmerCheckOk (bh bl rh rl u10 u11 new10 new11 : UInt64) (even : Bool) : Bool :=
  let dl := IxMP.Word.subBorrowLo bl rl 0
  let ba := IxMP.Word.subBorrowOut bl rl 0
  let dh := IxMP.Word.subBorrowLo bh rh ba
  let bDiff := IxMP.Word.subBorrowOut bh rh ba
  if bDiff = 0 then
    if even then
      (if rh = 0 then new11 ≤ rl else true) && (if dh = 0 then new10 + u10 < dl else true)
    else
      (if rh = 0 then new10 ≤ rl else true) && (if dh = 0 then new11 + u11 < dl else true)
  else false

/-- Adjust candidate quotient `q` down by at most `fuel` so `q * (bh, bl) ≤ (ah, al)` (returns `0` on failure). -/
def div128AdjustQ (ah al bh bl q p2 p1 p0 : UInt64) : Nat → UInt64
  | 0 =>
    if p2 = 0 then
      if ah < p1 then 0 else if ah = p1 then (if al < p0 then 0 else q) else q
    else 0
  | fuel + 1 =>
    let tooBig := if p2 = 0 then (if ah < p1 then true else if ah = p1 then al < p0 else false) else true
    if tooBig then
      let p0' := IxMP.Word.subBorrowLo p0 bl 0
      let sb0 := IxMP.Word.subBorrowOut p0 bl 0
      let p1' := IxMP.Word.subBorrowLo p1 bh sb0
      let sb1 := IxMP.Word.subBorrowOut p1 bh sb0
      div128AdjustQ ah al bh bl (q - 1) (p2 - sb1) p1' p0' fuel
    else q

/-- 128-bit Lehmer-Jebelean cofactor loop (unproved: `gcd` checks `matOk` and full-precision bounds).
Handles `q ∈ {1, 2}` inline without division and uses `div128QEst` for `q ≥ 3`. -/
def lehmerLoop (ah al bh bl u00 u01 u10 u11 : UInt64) (even : Bool) : Nat → Array UInt64
  | 0 => lehmerEmit u00 u01 u10 u11 even
  | k + 1 =>
    if bh = 0 then lehmerEmit u00 u01 u10 u11 even
    else
      let t1l := IxMP.Word.subBorrowLo al bl 0
      let b1a := IxMP.Word.subBorrowOut al bl 0
      let t1h := IxMP.Word.subBorrowLo ah bh b1a
      let b1 := IxMP.Word.subBorrowOut ah bh b1a
      if b1 = 0 then
        let lt1 := if t1h < bh then true else if t1h = bh then t1l < bl else false
        if lt1 then
          let new10 := IxMP.Word.addCarryLo u10 u00 0
          let hi10 := IxMP.Word.addCarryOut u10 u00 0
          let new11 := IxMP.Word.addCarryLo u11 u01 0
          let hi11 := IxMP.Word.addCarryOut u11 u01 0
          if ((hi10 ||| hi11) ||| ((new10 ||| new11) >>> 63)) = 0 then
            if lehmerCheckOk bh bl t1h t1l u10 u11 new10 new11 even then
              lehmerLoop bh bl t1h t1l u10 u11 new10 new11 (!even) k
            else lehmerEmit u00 u01 u10 u11 even
          else lehmerEmit u00 u01 u10 u11 even
        else
          let t2l := IxMP.Word.subBorrowLo t1l bl 0
          let b2a := IxMP.Word.subBorrowOut t1l bl 0
          let t2h := IxMP.Word.subBorrowLo t1h bh b2a
          let lt2 := if t2h < bh then true else if t2h = bh then t2l < bl else false
          if lt2 then
            let d10 := IxMP.Word.addCarryLo u10 u10 0
            let c10 := IxMP.Word.addCarryOut u10 u10 0
            let new10 := IxMP.Word.addCarryLo d10 u00 0
            let hi10 := c10 + IxMP.Word.addCarryOut d10 u00 0
            let d11 := IxMP.Word.addCarryLo u11 u11 0
            let c11 := IxMP.Word.addCarryOut u11 u11 0
            let new11 := IxMP.Word.addCarryLo d11 u01 0
            let hi11 := c11 + IxMP.Word.addCarryOut d11 u01 0
            if ((hi10 ||| hi11) ||| ((new10 ||| new11) >>> 63)) = 0 then
              if lehmerCheckOk bh bl t2h t2l u10 u11 new10 new11 even then
                lehmerLoop bh bl t2h t2l u10 u11 new10 new11 (!even) k
              else lehmerEmit u00 u01 u10 u11 even
            else lehmerEmit u00 u01 u10 u11 even
          else
            let t3l := IxMP.Word.subBorrowLo t2l bl 0
            let b3a := IxMP.Word.subBorrowOut t2l bl 0
            let t3h := IxMP.Word.subBorrowLo t2h bh b3a
            let lt3 := if t3h < bh then true else if t3h = bh then t3l < bl else false
            let q : UInt64 :=
              if lt3 then 3
              else
                let q0 := div128QEst ah al bh bl
                if q0 = 0 then 0
                else
                  let p0 := IxMP.Word.mulWideLo q0 bl
                  let p1a := IxMP.Word.mulWideHi q0 bl
                  let p1b := IxMP.Word.mulWideLo q0 bh
                  let p2a := IxMP.Word.mulWideHi q0 bh
                  let p1 := IxMP.Word.addCarryLo p1a p1b 0
                  let p2 := p2a + IxMP.Word.addCarryOut p1a p1b 0
                  div128AdjustQ ah al bh bl q0 p2 p1 p0 2
            if q = 0 then lehmerEmit u00 u01 u10 u11 even
            else
              let m0l := IxMP.Word.mulWideLo q bl
              let m0h := IxMP.Word.mulWideHi q bl
              let m1l := IxMP.Word.mulWideLo q bh
              let ph := m0h + m1l
              let rl := IxMP.Word.subBorrowLo al m0l 0
              let rb := IxMP.Word.subBorrowOut al m0l 0
              let rh := IxMP.Word.subBorrowLo ah ph rb
              let q10l := IxMP.Word.mulWideLo q u10
              let q10h := IxMP.Word.mulWideHi q u10
              let new10 := IxMP.Word.addCarryLo q10l u00 0
              let hi10 := q10h + IxMP.Word.addCarryOut q10l u00 0
              let q11l := IxMP.Word.mulWideLo q u11
              let q11h := IxMP.Word.mulWideHi q u11
              let new11 := IxMP.Word.addCarryLo q11l u01 0
              let hi11 := q11h + IxMP.Word.addCarryOut q11l u01 0
              if ((hi10 ||| hi11) ||| ((new10 ||| new11) >>> 63)) = 0 then
                if lehmerCheckOk bh bl rh rl u10 u11 new10 new11 even then
                  lehmerLoop bh bl rh rl u10 u11 new10 new11 (!even) k
                else lehmerEmit u00 u01 u10 u11 even
              else lehmerEmit u00 u01 u10 u11 even
      else lehmerEmit u00 u01 u10 u11 even

/-- **A candidate cofactor matrix** for `a` (at least two limbs) and `b` (as many limbs, or one
fewer): 128-bit Lehmer-Jebelean on their aligned leading 128 bits (unproved; `gcd` checks it). -/
def lehmerMat (a b : Array UInt64) (h : 2 ≤ a.size) (hb : a.size ≤ b.size + 1) : Array UInt64 :=
  let n := a.size
  let aTop := a[n - 1]
  let aMid := a[n - 2]
  let s := IxMP.Word.clz aTop
  if h2 : n ≤ b.size then
    let bTop := b[n - 1]
    let bMid := b[n - 2]
    if s = 0 then lehmerLoop aTop aMid bTop bMid 1 0 0 1 true 100
    else
      let invS := (64 : UInt64) - s
      if h3 : 3 ≤ n then
        let aLow := a[n - 3] >>> invS
        let bLow := b[n - 3] >>> invS
        lehmerLoop ((aTop <<< s) ||| (aMid >>> invS)) ((aMid <<< s) ||| aLow)
          ((bTop <<< s) ||| (bMid >>> invS)) ((bMid <<< s) ||| bLow) 1 0 0 1 true 100
      else
        lehmerLoop ((aTop <<< s) ||| (aMid >>> invS)) (aMid <<< s)
          ((bTop <<< s) ||| (bMid >>> invS)) (bMid <<< s) 1 0 0 1 true 100
  else
    let bMid := b[n - 2]
    if s = 0 then lehmerLoop aTop aMid 0 bMid 1 0 0 1 true 100
    else
      let invS := (64 : UInt64) - s
      if h3 : 3 ≤ n then
        let aLow := a[n - 3] >>> invS
        let bLow := b[n - 3] >>> invS
        lehmerLoop ((aTop <<< s) ||| (aMid >>> invS)) ((aMid <<< s) ||| aLow)
          (bMid >>> invS) ((bMid <<< s) ||| bLow) 1 0 0 1 true 100
      else
        lehmerLoop ((aTop <<< s) ||| (aMid >>> invS)) (aMid <<< s)
          (bMid >>> invS) (bMid <<< s) 1 0 0 1 true 100

end IxMP.Natural

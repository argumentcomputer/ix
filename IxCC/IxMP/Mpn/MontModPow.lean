import IxMP.Word
import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Bits
import IxMP.Nat.MulFast
import IxMP.Nat.Div
import IxMP.Mpn.Cmp
import IxMP.Mpn.Sub

/-!
# CIOS Montgomery modular exponentiation (`IxMP.Mpn.MontModPow`)

* `montInv64 m0`: 6-step Newton inverse `-m₀⁻¹ mod 2⁶⁴` for odd `m0`.
* `montMulCiosOff` / `montMulCios`: Coarsely Integrated Operand Scanning (CIOS) Montgomery
  multiplication on a flat `n + 2`-limb accumulator array using `IxMP.Word` carry/mul primitives
  and proof-indexed loops.
* `montModPow`: 4-bit fixed-window CIOS Montgomery exponentiation for odd `mod ≥ 3` using a flat
  `16 * n`-limb `Array UInt64` table (rule R3), binary `mulFast`+`mod` for even `mod ≥ 2`, and `0`
  for `mod ≤ 1`.

Proved in `IxMP.Mpn.Proof.MontModPow`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Natural

/-- 6-step Newton inverse `-m₀⁻¹ mod 2⁶⁴` for odd `m₀`. -/
def montInv64 (m0 : UInt64) : UInt64 :=
  let x : UInt64 := 1
  let x := x * (2 - m0 * x)
  let x := x * (2 - m0 * x)
  let x := x * (2 - m0 * x)
  let x := x * (2 - m0 * x)
  let x := x * (2 - m0 * x)
  let x := x * (2 - m0 * x)
  0 - x

/-- Pass 1 inner loop of CIOS: `t[0..n) += a[aOff..aOff+n) * bi` with carry `c` (proof-indexed),
followed by propagating `c` into `t[n]` and `t[n + 1]`. -/
def ciosAddMulLoop (t a : Array UInt64) (aOff n j : Nat) (bi c : UInt64)
    (ht : n + 2 ≤ t.size) : Array UInt64 :=
  if hj : j < n then
    let aj := if ha : aOff + j < a.size then a[aOff + j] else 0
    let tj := t[j]'(by omega)
    let pLo := IxMP.Word.mulWideLo aj bi
    let pHi := IxMP.Word.mulWideHi aj bi
    let s0 := IxMP.Word.addCarryLo pLo tj 0
    let k0 := IxMP.Word.addCarryOut pLo tj 0
    let s1 := IxMP.Word.addCarryLo s0 c 0
    let k1 := IxMP.Word.addCarryOut s0 c 0
    let c' := pHi + k0 + k1
    let t' := t.set j s1 (by omega)
    ciosAddMulLoop t' a aOff n (j + 1) bi c' (by rw [Array.size_set]; exact ht)
  else
    let tn := t[n]'(by omega)
    let s := IxMP.Word.addCarryLo tn c 0
    let k := IxMP.Word.addCarryOut tn c 0
    let t1 := t.set n s (by omega)
    have ht1 : n + 2 ≤ t1.size := by rw [Array.size_set]; exact ht
    let tn1 := t1[n + 1]'(by omega)
    t1.set (n + 1) (tn1 + k) (by omega)
termination_by n - j

/-- Pass 2 inner loop of CIOS: for `j = 1 .. n - 1`, computes `t[j] + m[j] * q + c` and writes
the low word to `t[j - 1]`; at `j = n`, folds `c` into `t[n]` and `t[n + 1]` writing `t[n - 1]`,
`t[n]`, `t[n + 1]`. -/
def ciosReduceLoop (t m : Array UInt64) (n j : Nat) (q c : UInt64)
    (ht : n + 2 ≤ t.size) (hm : n ≤ m.size) : Array UInt64 :=
  if hj : j < n then
    let mj := m[j]'(by omega)
    let tj := t[j]'(by omega)
    let pLo := IxMP.Word.mulWideLo mj q
    let pHi := IxMP.Word.mulWideHi mj q
    let s0 := IxMP.Word.addCarryLo pLo tj 0
    let k0 := IxMP.Word.addCarryOut pLo tj 0
    let s1 := IxMP.Word.addCarryLo s0 c 0
    let k1 := IxMP.Word.addCarryOut s0 c 0
    let c' := pHi + k0 + k1
    let t' := t.set (j - 1) s1 (by omega)
    ciosReduceLoop t' m n (j + 1) q c' (by rw [Array.size_set]; exact ht) hm
  else if hpos : 0 < n then
    let tn := t[n]'(by omega)
    let s := IxMP.Word.addCarryLo tn c 0
    let k := IxMP.Word.addCarryOut tn c 0
    let t1 := t.set (n - 1) s (by omega)
    have ht1 : n + 2 ≤ t1.size := by rw [Array.size_set]; exact ht
    let tn1 := t1[n + 1]'(by omega)
    let s' := IxMP.Word.addCarryLo tn1 k 0
    let k' := IxMP.Word.addCarryOut tn1 k 0
    let t2 := t1.set n s' (by omega)
    have ht2 : n + 2 ≤ t2.size := by rw [Array.size_set]; exact ht1
    t2.set (n + 1) k' (by omega)
  else
    t
termination_by n - j

/-- Size preservation of `ciosAddMulLoop`. -/
theorem size_ciosAddMulLoop (a : Array UInt64) (aOff n : Nat) (bi : UInt64) :
    ∀ (k : Nat) (t : Array UInt64) (j : Nat) (c : UInt64) (ht : n + 2 ≤ t.size),
      n - j ≤ k → (ciosAddMulLoop t a aOff n j bi c ht).size = t.size
  | 0, t, j, c, ht, hk => by
    rw [ciosAddMulLoop, dite_eq_right (show ¬ j < n by omega)]
    simp only [Array.size_set]
  | k + 1, t, j, c, ht, hk => by
    rw [ciosAddMulLoop]
    by_cases hj : j < n
    · rw [dite_eq_left hj, size_ciosAddMulLoop a aOff n bi k _ (j + 1) _ _ (by omega)]
      simp only [Array.size_set]
    · rw [dite_eq_right hj]
      simp only [Array.size_set]

/-- Size preservation of `ciosReduceLoop`. -/
theorem size_ciosReduceLoop (m : Array UInt64) (n : Nat) (q : UInt64) (hm : n ≤ m.size) :
    ∀ (k : Nat) (t : Array UInt64) (j : Nat) (c : UInt64) (ht : n + 2 ≤ t.size),
      n - j ≤ k → (ciosReduceLoop t m n j q c ht hm).size = t.size
  | 0, t, j, c, ht, hk => by
    rw [ciosReduceLoop, dite_eq_right (show ¬ j < n by omega)]
    split <;> simp only [Array.size_set]
  | k + 1, t, j, c, ht, hk => by
    rw [ciosReduceLoop]
    by_cases hj : j < n
    · rw [dite_eq_left hj, size_ciosReduceLoop m n q hm k _ (j + 1) _ _ (by omega)]
      simp only [Array.size_set]
    · rw [dite_eq_right hj]
      split <;> simp only [Array.size_set]

/-- Outer CIOS loop running iterations `i .. n - 1`. -/
def ciosLoop (t a b m : Array UInt64) (aOff bOff n i : Nat) (mPrime : UInt64)
    (ht : n + 2 ≤ t.size) (hm : n ≤ m.size) : Array UInt64 :=
  if hi : i < n then
    let bi := if hb : bOff + i < b.size then b[bOff + i] else 0
    let t1 := ciosAddMulLoop t a aOff n 0 bi 0 ht
    have ht1 : n + 2 ≤ t1.size := by
      change n + 2 ≤ (ciosAddMulLoop t a aOff n 0 bi 0 ht).size
      rw [size_ciosAddMulLoop a aOff n bi n t 0 0 ht (by omega)]
      exact ht
    let t0 := t1[0]'(by omega)
    let q := t0 * mPrime
    let m0 := m[0]'(by omega)
    let pLo := IxMP.Word.mulWideLo m0 q
    let pHi := IxMP.Word.mulWideHi m0 q
    let k0 := IxMP.Word.addCarryOut pLo t0 0
    let c0 := pHi + k0
    let t2 := ciosReduceLoop t1 m n 1 q c0 ht1 hm
    have ht2 : n + 2 ≤ t2.size := by
      change n + 2 ≤ (ciosReduceLoop t1 m n 1 q c0 ht1 hm).size
      rw [size_ciosReduceLoop m n q hm n t1 1 c0 ht1 (by omega)]
      exact ht1
    ciosLoop t2 a b m aOff bOff n (i + 1) mPrime ht2 hm
  else t
termination_by n - i

/-- Size preservation of `ciosLoop`. -/
theorem size_ciosLoop (a b m : Array UInt64) (aOff bOff n : Nat) (mPrime : UInt64)
    (hm : n ≤ m.size) :
    ∀ (k : Nat) (t : Array UInt64) (i : Nat) (ht : n + 2 ≤ t.size),
      n - i ≤ k → (ciosLoop t a b m aOff bOff n i mPrime ht hm).size = t.size
  | 0, t, i, ht, hk => by
    rw [ciosLoop, dite_eq_right (show ¬ i < n by omega)]
  | k + 1, t, i, ht, hk => by
    rw [ciosLoop]
    by_cases hi : i < n
    · rw [dite_eq_left hi, size_ciosLoop a b m aOff bOff n mPrime hm k _ (i + 1) _ (by omega),
        size_ciosReduceLoop m n _ hm n _ 1 _ _ (by omega),
        size_ciosAddMulLoop a aOff n _ n t 0 0 ht (by omega)]
    · rw [dite_eq_right hi]

/-- CIOS Montgomery multiplication reading `a[aOff ..< aOff + n)` and `b[bOff ..< bOff + n)`
(zero-extended past array ends) modulo `m[0 ..< n)` with `mPrime = -m[0]⁻¹ mod 2⁶⁴`. Returns an
`n`-limb array `res` with `res < m` and `res * (2⁶⁴)^n ≡ a * b (mod m)`. -/
def montMulCiosOff (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff : Nat)
    (m : Array UInt64) (mPrime : UInt64) (n : Nat) : Array UInt64 :=
  if hm : n ≤ m.size then
    let z : UInt64 := mPrime - mPrime
    let t0 := zeroPush (Array.emptyWithCapacity (n + 2)) z (n + 2)
    have ht0 : n + 2 ≤ t0.size := by
      have hsz : ∀ (k : Nat) (d : Array UInt64), (zeroPush d z k).size = d.size + k := by
        intro k
        refine Nat.strongRecOn k ?_
        intro k ih d
        match k with
        | 0 => simp only [zeroPush, Nat.add_zero]
        | 1 => simp only [zeroPush, Array.size_push]
        | 2 => simp only [zeroPush, Array.size_push]
        | 3 => simp only [zeroPush, Array.size_push]
        | k' + 4 =>
          rw [zeroPush, ih k' (by omega), Array.size_push, Array.size_push, Array.size_push, Array.size_push]
          omega
      rw [hsz]
      omega
    let t := ciosLoop t0 a b m aOff bOff n 0 mPrime ht0 hm
    have ht : n + 2 ≤ t.size := by
      change n + 2 ≤ (ciosLoop t0 a b m aOff bOff n 0 mPrime ht0 hm).size
      rw [size_ciosLoop a b m aOff bOff n mPrime hm n t0 0 ht0 (by omega)]
      exact ht0
    let t' :=
      if t[n]'(by omega) ≠ 0 then
        subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
      else
        match cmpN t 0 m 0 n (by omega) (by omega) with
        | .lt => t
        | _ => subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
    popTo t' n
  else
    #[]

/-- **CIOS Montgomery multiplication** of `a` and `b` modulo `m` (`n` limbs, `mPrime = -m₀⁻¹ mod 2⁶⁴`). -/
def montMulCios (a b m : Array UInt64) (mPrime : UInt64) (n : Nat) : Array UInt64 :=
  montMulCiosOff a 0 b 0 m mPrime n

/-- Append `k` limbs of `src[off ..< off + k)` (zero-padded past `src.size`) to `dst`. -/
def pushWindowPad (dst src : Array UInt64) (off : Nat) : Nat → Array UInt64
  | 0 => dst
  | k + 1 =>
    let w := if h : off < src.size then src[off] else 0
    pushWindowPad (dst.push w) src (off + 1) k

/-- Build the flat `16 * n`-limb table holding `base^k * R mod m` for `k = 0 .. 15`. -/
def buildMontTableLoop (tbl baseM m : Array UInt64) (mPrime : UInt64) (n k : Nat) :
    Nat → Array UInt64
  | 0 => tbl
  | rem + 1 =>
    let next := montMulCiosOff tbl ((k - 1) * n) baseM 0 m mPrime n
    let tbl' := pushWindowPad tbl next 0 n
    buildMontTableLoop tbl' baseM m mPrime n (k + 1) rem

/-- Build the flat `16 * n`-limb window table `[R, base*R, base²*R, ..., base¹⁵*R] (mod m)`. -/
def buildMontTable (oneM baseM m : Array UInt64) (mPrime : UInt64) (n : Nat) : Array UInt64 :=
  let tbl := Array.emptyWithCapacity (16 * n)
  let tbl := pushWindowPad tbl oneM 0 n
  let tbl := pushWindowPad tbl baseM 0 n
  buildMontTableLoop tbl baseM m mPrime n 2 14

/-- Process the 16 4-bit nibbles of one exponent word from MSB (`nib = 15`) down to LSB (`0`). -/
def montNibbleLoop (acc tbl m : Array UInt64) (mPrime : UInt64) (n : Nat) (word : UInt64) :
    Nat → Array UInt64
  | 0 => acc
  | k + 1 =>
    let acc := montMulCios acc acc m mPrime n
    let acc := montMulCios acc acc m mPrime n
    let acc := montMulCios acc acc m mPrime n
    let acc := montMulCios acc acc m mPrime n
    let sh := UInt64.ofNat (k * 4)
    let w := ((word >>> sh) &&& 15).toUInt8.toNat
    let acc' :=
      if w = 0 then acc
      else montMulCiosOff acc 0 tbl (w * n) m mPrime n
    montNibbleLoop acc' tbl m mPrime n word k

/-- Process exponent limbs from MSB down to LSB in 4-bit windows. -/
def montExpLimbLoop (acc tbl exp m : Array UInt64) (mPrime : UInt64) (n : Nat) :
    Nat → Array UInt64
  | 0 => acc
  | i + 1 =>
    let word := if hi : i < exp.size then exp[i] else 0
    let acc' := montNibbleLoop acc tbl m mPrime n word 16
    montExpLimbLoop acc' tbl exp m mPrime n i

/-- Binary modular exponentiation scanning bits of `word` from LSB to MSB (even modulus fallback). -/
def modPowWordLoop (acc base mod : Natural) (word : UInt64) : Nat → Natural
  | 0 => acc
  | k + 1 =>
    let acc' := if (word &&& 1) = 1 then Natural.mod (mulFast acc base) mod else acc
    let base' := Natural.mod (mulFast base base) mod
    modPowWordLoop acc' base' mod (word >>> 1) k

/-- Repeated squaring of `base` modulo `mod` `k` times (advancing across one 64-bit limb). -/
def modPowBitSq (b m : Natural) : Nat → Natural
  | 0 => b
  | k + 1 => modPowBitSq (Natural.mod (mulFast b b) m) m k

/-- Full binary modular exponentiation over all limbs of `exp` (even modulus fallback). -/
def modPowLimbLoop (acc base mod : Natural) (exp : Array UInt64) (i : Nat) : Natural :=
  if hi : i < exp.size then
    let w := exp[i]
    let acc' := modPowWordLoop acc base mod w 64
    let base' := modPowBitSq base mod 64
    modPowLimbLoop acc' base' mod exp (i + 1)
  else acc
termination_by exp.size - i

/-- **CIOS Montgomery modular exponentiation**: computes `base ^ exp % mod` (and `0` when
`mod = 0`). Uses 4-bit fixed-window CIOS Montgomery multiplication with a flat `16 * n`-limb table
for odd `mod ≥ 3`, and binary `mulFast`+`mod` for even `mod ≥ 2`. -/
def montModPow (base exp mod : Natural) : Natural :=
  if h0 : mod.limbs.size = 0 then
    ofNat 0
  else if h1 : mod.limbs.size = 1 ∧ mod.limbs[0]'(by omega) = 1 then
    ofNat 0
  else if exp.limbs.size = 0 then
    ofNat 1
  else
    let m0 := mod.limbs[0]'(by omega)
    if (m0 &&& 1) = 0 then
      modPowLimbLoop (ofNat 1) (Natural.mod base mod) mod exp.limbs 0
    else
      let n := mod.limbs.size
      let m := mod.limbs
      let mPrime := montInv64 m0
      let r2 := Natural.mod (shiftLeft (ofNat 1) (128 * n)) mod
      let oneM := montMulCios (ofNat 1).limbs r2.limbs m mPrime n
      let baseMod := Natural.mod base mod
      let baseM := montMulCios baseMod.limbs r2.limbs m mPrime n
      let tbl := buildMontTable oneM baseM m mPrime n
      let acc := montExpLimbLoop oneM tbl exp.limbs m mPrime n exp.limbs.size
      ofLimbs (montMulCios acc (ofNat 1).limbs m mPrime n)

end IxMP.Mpn

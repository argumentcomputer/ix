import IxMP.Nat.Basic
import IxMP.Nat.Div
import IxMP.Nat.MulFast
import IxMP.Mpn.Proof.Div

/-!
# Decimal printing (`IxMP.Nat.Decimal`)

`toDecimal x`: the decimal digits of `x`, most significant first, as `Nat.repr` prints them
(`IxMP.Natural.toDecimal_eq_repr`, in `IxMP.Nat.Proof.Decimal`). Up to `decTopBase` limbs (and at the
leaves of the divide-and-conquer below), the value is cut into base-`10^19` chunks by repeated in-place
division of a copy of the limbs by `10^19` (`IxMP.Mpn.divRem1NLoop` with a single precomputed
reciprocal `v = Mpn.recip chunk`: `10^19` is normalized, `2^63 ≤ 10^19 < 2^64`); each chunk below the
top one prints as exactly 19 digits (`padDigitsFast`), the top one without leading zeros
(`wordDigitsFast`). Above `decTopBase`, `toDecimalChars` builds a single flat `Array UInt64` power
table (`buildPowTable`: `P_k = 10^(19·2^k)` packed into `2^k` limbs at offset `2^k - 1`, zero
constructors holding limb arrays, rule R2) once and splits top-down (`decTopT`, `decPadT`). The
digits are built as a list from the least significant end, so each chunk is prepended once.

`decLoop` runs at most `2 len + 2` steps (`decLoopF`, well-founded on that bound: no correctness theorem
in the termination argument, rule R15); `decLoop_decreasing` (each division lowers the window's value) is
kept as a lemma.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- `10^19`, the largest power of ten in a limb; normalized (`2^63 ≤ 10^19`). -/
def chunk : UInt64 := 10000000000000000000

theorem chunk_toNat : chunk.toNat = 10 ^ 19 := rfl

/-- The length of `a[0, len)` without its most significant zero limbs. -/
def trimLen (a : Array UInt64) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    if h : len < a.size then
      if a[len] = 0 then trimLen a len else len + 1
    else trimLen a len

/-- `trimLen` keeps the value and leaves a non-zero top limb. -/
theorem trimLen_spec (a : Array UInt64) : ∀ len : Nat,
    trimLen a len ≤ len ∧ natOfWindow a 0 (trimLen a len) = natOfWindow a 0 len ∧
    (trimLen a len = 0 ∨ limbAt a (trimLen a len - 1) ≠ 0)
  | 0 => ⟨Nat.le_refl 0, rfl, Or.inl rfl⟩
  | len + 1 => by
    obtain ⟨ih1, ih2, ih3⟩ := trimLen_spec a len
    have hv := natOfWindow_succ_high a 0 len
    rw [Nat.zero_add] at hv
    by_cases h : len < a.size
    · by_cases h0 : a[len] = 0
      · have hz : limbAt a len = 0 := by rw [limbAt_of_lt h]; exact h0
        rw [trimLen, dite_eq_left h, ite_eq_left h0]
        refine ⟨by omega, ?_, ih3⟩
        rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
      · rw [trimLen, dite_eq_left h, ite_eq_right h0]
        refine ⟨Nat.le_refl _, rfl, Or.inr ?_⟩
        rw [Nat.add_sub_cancel, limbAt_of_lt h]
        exact h0
    · have hz : limbAt a len = 0 := limbAt_of_le (by omega)
      rw [trimLen, dite_eq_right h]
      refine ⟨by omega, ?_, ih3⟩
      rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]

/-- A window of `n ≥ 2` limbs with a non-zero top limb is at least `2^64`. -/
theorem base_le_natOfWindow (a : Array UInt64) (n : Nat) (h1 : 2 ≤ n)
    (htop : limbAt a (n - 1) ≠ 0) : 2 ^ 64 ≤ natOfWindow a 0 n := by
  have hv := natOfWindow_succ_high a 0 (n - 1)
  rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hv
  have hl : 1 ≤ (limbAt a (n - 1)).toNat := by
    have : (limbAt a (n - 1)).toNat ≠ 0 := fun h => htop (UInt64.toNat_inj.mp (by rw [h]; rfl))
    omega
  have hp : 2 ^ 64 ≤ (2 ^ 64) ^ (n - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 ^ 64 by decide) (show 1 ≤ n - 1 by omega)
    rwa [Nat.pow_one] at this
  have hm := Nat.mul_le_mul hp hl
  omega

/-- Each division by `10^19` lowers the value of the trimmed window. -/
theorem decLoop_decreasing (buf : Array UInt64) (len : Nat) (h1 : ¬ trimLen buf len ≤ 1)
    (hs : trimLen buf len < buf.size) :
    natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) <
      natOfWindow buf 0 len := by
  obtain ⟨-, ht2, ht3⟩ := trimLen_spec buf len
  have htop : limbAt buf (trimLen buf len - 1) ≠ 0 := by
    rcases ht3 with h | h
    · omega
    · exact h
  have hV := base_le_natOfWindow buf (trimLen buf len) (by omega) htop
  obtain ⟨-, -, hq, -⟩ := Mpn.divRem1N_spec buf (trimLen buf len) chunk
    (by rw [chunk_toNat]; decide) hs
  rw [chunk_toNat] at hq
  rw [← ht2]
  generalize natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) = q at hq ⊢
  generalize natOfWindow buf 0 (trimLen buf len) = V at hq hV ⊢
  omega

/-- The decimal digits of the word `w` (no leading zero; `0` prints as `0`), prepended to `acc`. -/
def wordDigits (w : UInt64) (acc : List Char) : List Char :=
  if h : w < 10 then Nat.digitChar w.toNat :: acc
  else wordDigits (w / 10) (Nat.digitChar (w % 10).toNat :: acc)
termination_by w.toNat
decreasing_by
  have h' : ¬ w.toNat < 10 := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
  rw [UInt64.toNat_div]
  show w.toNat / 10 < w.toNat
  omega

/-- The `k` low decimal digits of `x`, with leading zeros, prepended to `acc`. -/
def padDigits : Nat → UInt64 → List Char → List Char
  | 0, _, acc => acc
  | k + 1, x, acc => padDigits k (x / 10) (Nat.digitChar (x % 10).toNat :: acc)

/-- Magic multiplier `⌈2^67 / 10⌉ = 0xCCCCCCCCCCCCCCCD`, built from 32-bit halves so no `Nat`
literal is at or above `2^63`. -/
@[inline] def div10Magic : UInt64 :=
  ((3435973836 : UInt64) <<< 32) ||| 3435973837

/-- Exact `x / 10` on any `UInt64` using `div10Magic` (one `mul` + `shr`, zero hardware `DIV`). -/
@[inline] def div10 (x : UInt64) : UInt64 :=
  (IxMP.Word.mulWideHi x div10Magic) >>> 3

/-- Branchless ASCII decimal digit `'0' + (d &&& 15)` (valid for every `d`, equals
`Nat.digitChar d.toNat` for `d < 10`; replaces the 16-way `Nat.digitChar` branch tree). -/
@[inline] def decChar (d : UInt64) : Char :=
  ⟨48 + (d.toUInt32 &&& 15), by
    have h : (d.toUInt32 &&& 15).toNat < 16 := by
      rw [UInt32.toNat_and]
      have h15 : (15 : UInt32).toNat = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have h48 : (48 + (d.toUInt32 &&& 15)).toNat < 0xd800 := by
      rw [UInt32.toNat_add]
      have : (48 : UInt32).toNat = 48 := rfl
      omega
    exact Or.inl h48⟩

/-- Fast `k` low decimal digits of `x` with leading zeros: uses `div10` (zero hardware `DIV`s) and
branchless `decChar`. -/
def padDigitsFast : Nat → UInt64 → List Char → List Char
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let q := div10 x
    let rem := x - q * 10
    padDigitsFast k q (decChar rem :: acc)

/-- Fast decimal digits of a word `w` (no leading zero) using `div10` and `decChar`; fuel `20`
covers every `UInt64` (`2^64 < 10^20`). -/
def wordDigitsFast : Nat → UInt64 → List Char → List Char
  | 0, w, acc => decChar w :: acc
  | k + 1, w, acc =>
    if w < 10 then decChar w :: acc
    else
      let q := div10 w
      let rem := w - q * 10
      wordDigitsFast k q (decChar rem :: acc)

/-- Prepend `k` zero characters `'0'` onto `acc`. -/
def padZeros : Nat → List Char → List Char
  | 0, acc => acc
  | k + 1, acc => padZeros k ('0' :: acc)

/-- `decLoopV`: `decLoopF` using a precomputed reciprocal `v = Mpn.recip chunk` so `recip` is
computed once rather than per chunk. No `UInt64` crosses a join (rule R1). -/
def decLoopV (fuel : Nat) (buf : Array UInt64) (len : Nat) (v : UInt64) (acc : List Char) :
    List Char :=
  if hf : fuel = 0 then wordDigitsFast 20 0 acc
  else
    let n := trimLen buf len
    if h1 : n ≤ 1 then
      if h0 : 0 < n then
        if hb : 0 < buf.size then wordDigitsFast 20 buf[0] acc
        else wordDigitsFast 20 0 acc
      else wordDigitsFast 20 0 acc
    else if hs : n < buf.size then
      let q := Mpn.divRem1NLoop buf chunk v n 0
      if h : 0 < q.size then
        let r := q[q.size - 1]
        decLoopV (fuel - 1) q n v (padDigitsFast 19 r acc)
      else decLoopV (fuel - 1) q n v (padDigitsFast 19 0 acc)
    else acc
termination_by fuel

/-- `decLoop` with a bound `fuel` on its steps (well-founded on `fuel`), so its termination refers to no
correctness theorem (rule R15). `decLoop` passes `2 len + 2`, which `decLoop_eq` proves enough (each step
divides the value by `10^19 > 2^63`); the case `0` (`wordDigits 0`) is never reached. -/
def decLoopF (fuel : Nat) (buf : Array UInt64) (len : Nat) (acc : List Char) : List Char :=
  decLoopV fuel buf len (Mpn.recip chunk) acc

/-- The decimal digits of `buf[0, len)`, prepended to `acc`, for `len < buf.size` (the last limb of
`buf` is scratch for the remainders). -/
def decLoop (buf : Array UInt64) (len : Nat) (acc : List Char) : List Char :=
  decLoopF (2 * len + 2) buf len acc

/-! ## Divide and conquer

Above `decTopBase` limbs the value is split by `P_k = 10^(19·2^k)` (`buildPowTable` computes each
`P_k` once by squaring `10^19` and packs them into a single flat `Array UInt64` — zero constructors
holding a limb array, rule R2): `x = q P_k + r` by one division (`divModFast`), the digits of `q`
(no leading zeros, `decTopT`) before the `19·2^k` digits of `r` (with leading zeros, `decPadT`),
each half split again by `P_(k-1)`. At `decPadBase` and below, `padLoopV` prints a fixed number of
chunks by repeated trimmed division with the precomputed reciprocal `v = Mpn.recip chunk`. -/

/-- `2^k`, by doubling. -/
def chunkCount : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * chunkCount k

/-- `10^(19·2^k)`: `10^19` squared `k` times. -/
def chunkPow : Nat → Natural
  | 0 => ofLimbs ((Array.emptyWithCapacity 1).push chunk)
  | k + 1 => sqrFast (chunkPow k)

/-- Pack `m` consecutive powers `P_j, …, P_{j+m-1}` into a flat `Array UInt64`, each `P_i`
occupying `w = 2^i` limbs at offset `2^i - 1` (zero-padded via `zeroPush` with computed zero,
rule R5). Zero constructors hold a limb array (rule R2). -/
def buildPowTableLoop : Nat → Nat → Natural → Array UInt64 → Array UInt64
  | 0, _, _, acc => acc
  | m + 1, w, cur, acc =>
    let z : UInt64 := UInt64.ofNat w - UInt64.ofNat w
    let acc := appendFrom acc cur.limbs 0
    let acc := zeroPush acc z (w - cur.limbs.size)
    if m = 0 then acc else buildPowTableLoop m (2 * w) (sqrFast cur) acc

/-- Build the flat `Array UInt64` power table holding `P_0, …, P_{lv - 1}` in `2^lv - 1` limbs
using `lv - 1` calls to `sqrFast`. -/
def buildPowTable (lv : Nat) : Array UInt64 :=
  let cap := chunkCount lv - 1
  let p0 := ofLimbs ((Array.emptyWithCapacity 1).push chunk)
  buildPowTableLoop lv 1 p0 (Array.emptyWithCapacity cap)

/-- Read power `P_k = 10^(19·2^k)` from the flat power table `tab` (`2^k` limbs at offset `2^k - 1`). -/
def getPow (tab : Array UInt64) (k : Nat) : Natural :=
  let w := chunkCount k
  let off := w - 1
  ofLimbs (takeLimbsLoop (Array.emptyWithCapacity w) tab off (off + w))

/-- `padLoopV`: print `19 c` decimal digits of `buf[0, len)` with leading zeros using precomputed
reciprocal `v = Mpn.recip chunk`, trimming `len` at each step and short-circuiting once zero. -/
def padLoopV (buf : Array UInt64) (len c : Nat) (v : UInt64) (acc : List Char) : List Char :=
  if hc : c = 0 then acc
  else
    let n := trimLen buf len
    if h0 : n = 0 then padZeros (19 * c) acc
    else if hs : n < buf.size then
      let q := Mpn.divRem1NLoop buf chunk v n 0
      if h : 0 < q.size then
        let r := q[q.size - 1]
        padLoopV q n (c - 1) v (padDigitsFast 19 r acc)
      else padLoopV q n (c - 1) v (padDigitsFast 19 0 acc)
    else acc
termination_by c

/-- The `19 c` decimal digits of `buf[0, len)` with leading zeros (the value taken modulo `10^(19 c)`),
prepended to `acc`, for `len < buf.size` (the last limb of `buf` is scratch for the remainders). -/
def padLoop (buf : Array UInt64) (len : Nat) (c : Nat) (acc : List Char) : List Char :=
  padLoopV buf len c (Mpn.recip chunk) acc

/-- The level at and below which `decPad` prints by `padLoop` (`2^3` chunks). -/
def decPadBase : Nat := 3

/-- The size (in limbs) at and below which `decTop` prints by `decLoop`. -/
def decTopBase : Nat := 16

/-- The `19·2^k` decimal digits of `x` with leading zeros (`x` modulo `10^(19·2^k)`), prepended to
`acc`, using the flat precomputed power table `tab` and reciprocal `v`. -/
def decPadT (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (acc : List Char) :
    List Char :=
  if hk : k = 0 then padLoopV (x.limbs.push 0) x.limbs.size 1 v acc
  else if k ≤ decPadBase then padLoopV (x.limbs.push 0) x.limbs.size (chunkCount k) v acc
  else
    let qr := divModFast x (getPow tab (k - 1))
    decPadT (k - 1) tab v qr.q (decPadT (k - 1) tab v qr.r acc)
termination_by k

/-- The decimal digits of `x` (no leading zeros), prepended to `acc`, using the flat precomputed
power table `tab` and reciprocal `v`. -/
def decTopT (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (acc : List Char) :
    List Char :=
  if hk : k = 0 then decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v acc
  else if x.limbs.size ≤ decTopBase then
    decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v acc
  else
    let qr := divModFast x (getPow tab (k - 1))
    if qr.q.limbs.size = 0 then decTopT (k - 1) tab v qr.r acc
    else decTopT (k - 1) tab v qr.q (decPadT (k - 1) tab v qr.r acc)
termination_by k

/-- The `19·2^k` decimal digits of `x` with leading zeros (`x` modulo `10^(19·2^k)`), prepended to
`acc`. -/
def decPad (k : Nat) (x : Natural) (acc : List Char) : List Char :=
  if hk : k = 0 then padLoop (x.limbs.push 0) x.limbs.size 1 acc
  else if k ≤ decPadBase then padLoop (x.limbs.push 0) x.limbs.size (chunkCount k) acc
  else
    let p := divMod x (chunkPow (k - 1))
    decPad (k - 1) p.1 (decPad (k - 1) p.2 acc)
termination_by k

/-- The decimal digits of `x` (no leading zeros), prepended to `acc`; `k` is the split level (every
`k` is correct; the work is least when `x < P_k^2`). -/
def decTop (k : Nat) (x : Natural) (acc : List Char) : List Char :=
  if hk : k = 0 then decLoop (x.limbs.push 0) x.limbs.size acc
  else if x.limbs.size ≤ decTopBase then decLoop (x.limbs.push 0) x.limbs.size acc
  else
    let p := divMod x (chunkPow (k - 1))
    if p.1.limbs.size = 0 then decTop (k - 1) p.2 acc
    else decTop (k - 1) p.1 (decPad (k - 1) p.2 acc)
termination_by k

/-- The first split level for `n` limbs: the least `k ≤ f` with `n + c / 32 ≤ 2 c`, `c = 2^k` (so that
`x < P_k^2`, `P_k` having about `0.987 · 2^k` limbs). -/
def decLevel (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, c => if n + c / 32 ≤ 2 * c then 0 else decLevel n f (2 * c) + 1

/-- **The decimal digits** of `x`, most significant first (`Nat.toDigits 10 x.toNat`). -/
def toDecimalChars (x : Natural) : List Char :=
  if h1 : x.limbs.size ≤ 1 then
    if h0 : 0 < x.limbs.size then wordDigitsFast 20 x.limbs[0] []
    else wordDigitsFast 20 0 []
  else
    let v := Mpn.recip chunk
    if x.limbs.size ≤ decTopBase then
      decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v []
    else
      let lv := decLevel x.limbs.size 64 1 + 1
      let tab := buildPowTable lv
      decTopT lv tab v x []

/-- **Decimal printing**: `toDecimal x = Nat.repr x.toNat` (`toDecimal_eq_repr`). -/
def toDecimal (x : Natural) : String := String.ofList (toDecimalChars x)

end IxMP.Natural

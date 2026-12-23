import IxMP.Word

/-!
# Exact 3-Prime 64-Bit Generalized Goldilocks NTT Multiplication (`IxMP.Mpn.NttMul`)

Subquadratic exact big-integer multiplication and squaring over three 64-bit generalized
Goldilocks primes `p = 2^64 - k * 2^32 + 1` (all with 2-adicity ≥ 32 and product
`p₁ · p₂ · p₃ > 2^191`, supporting exact convolution up to `2^28` total limbs):

* `p₁ = 2^64 - 2^32 + 1        = 18446744069414584321` (`ε₁ = 2^32 - 1`)
* `p₂ = 2^64 - 4 * 2^32 + 1    = 18446744056529682433` (`ε₂ = 4 * 2^32 - 1`)
* `p₃ = 2^64 - 58 * 2^32 + 1   = 18446743824601448449` (`ε₃ = 58 * 2^32 - 1`)

Algorithm:
* Parameterized 3-fold `ε`-reduction `reduce128Sub` (exact for any `p = 2^64 - ε`, `0 < ε < 2^39`).
* In-place radix-2 Gentleman-Sande (DIF) forward NTT (natural → bit-reversed order) with running
  twiddle `w := mulMod w wlen` (no bit-reversal pass and no `pow` in inner loops).
* Pointwise multiply (or pointwise square for `nttSqrLimbs`, skipping the second forward NTT).
* In-place radix-2 Cooley-Tukey (DIT) inverse NTT (bit-reversed → natural order), scaled by
  `N⁻¹ = ((p + 1) / 2)^k mod p`.
* Single-pass fused Garner CRT reconstruction and 3-limb carry propagation directly into the
  output `Array UInt64` (zero floating-point rounding).

Runtime rules: no pairs holding limbs, no `UInt64.toNat`, no `Nat` literal `≥ 2^63`, structural
recursion only, proof-indexed `Array.set` / `getElem`. Specifications and primality proofs are in
`IxMP.Mpn.Proof.NttMul`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

namespace NttMul

open IxMP.Word

/-! ## Prime and CRT Constants (all `UInt64` literals `< 2^63`) -/

/-- `ε₁ = 2^32 - 1`, `p₁ = 2^64 - ε₁ = 18446744069414584321`. -/
@[inline] def eps1 : UInt64 := 4294967295
@[inline] def modU1 : UInt64 := 0 - eps1
/-- Primitive `2^32`-th root of unity mod `p₁` and its inverse. -/
@[inline] def w1 : UInt64 := 1753635133440165772
@[inline] def iw1 : UInt64 := 8554224884056360729

/-- `ε₂ = 4 * 2^32 - 1`, `p₂ = 2^64 - ε₂ = 18446744056529682433`. -/
@[inline] def eps2 : UInt64 := 17179869183
@[inline] def modU2 : UInt64 := 0 - eps2
/-- Primitive `2^32`-th root of unity mod `p₂` and its inverse. -/
@[inline] def w2 : UInt64 := 0 - 9196365619318381914
@[inline] def iw2 : UInt64 := 8419956307030695549

/-- `ε₃ = 58 * 2^32 - 1`, `p₃ = 2^64 - ε₃ = 18446743824601448449`. -/
@[inline] def eps3 : UInt64 := 249108103167
@[inline] def modU3 : UInt64 := 0 - eps3
/-- Primitive `2^32`-th root of unity mod `p₃` and its inverse. -/
@[inline] def w3 : UInt64 := 0 - 754395559113950329
@[inline] def iw3 : UInt64 := 0 - 3629117817164566482

/-- `p₁⁻¹ mod p₂ = 18446744055098026669`. -/
@[inline] def inv12 : UInt64 := 0 - 18611524947
/-- `(p₁ * p₂)⁻¹ mod p₃ = 17481855664754164076`. -/
@[inline] def inv123 : UInt64 := 0 - 964888408955387540
/-- `p₁ mod p₃ = 57 * 2^32 = 244813135872`. -/
@[inline] def p1ModP3 : UInt64 := 244813135872
/-- `(p₁ * p₂) mod p₃ = 766754741548026`. -/
@[inline] def p1p2ModP3 : UInt64 := 766754741548026
/-- Low 64 bits of `p₁ * p₂`: `18446744052234715137`. -/
@[inline] def p1p2Lo : UInt64 := 0 - 21474836479
/-- High 64 bits of `p₁ * p₂`: `18446744052234715141`. -/
@[inline] def p1p2Hi : UInt64 := 0 - 21474836475

/-! ## Parameterized Modular Arithmetic for `p = 2^64 - ε` (`0 < ε < 2^39`) -/

/-- Canonicalize a `UInt64` into `[0, modU)`. -/
@[inline] def canonMod (modU x : UInt64) : UInt64 :=
  if modU ≤ x then x - modU else x

/-- Modular addition `(a + b) mod p` for `p = 2^64 - ε` (`0 < ε < 2^39`). Unconditional. -/
@[inline] def addMod (eps modU a b : UInt64) : UInt64 :=
  let s := addCarryLo a b 0
  let c := addCarryOut a b 0
  if c < 1 then canonMod modU s
  else
    let r := s + eps
    let c2 := addCarryOut s eps 0
    if c2 < 1 then canonMod modU r
    else r + eps

/-- Modular subtraction `(a - b) mod p` for `p = 2^64 - ε` (`0 < ε < 2^39`). Unconditional. -/
@[inline] def subMod (eps modU a b : UInt64) : UInt64 :=
  let d := a - b
  if a < b then
    let r := d - eps
    if d < eps then r - eps else r
  else
    canonMod modU d

/-- Three-fold `ε`-reduction of a 128-bit integer `lo + hi * 2^64` modulo `p = 2^64 - ε`
for any `0 < ε < 2^39`. Returns a canonical value in `[0, p)`.
* Fold 1: `lo + hi * ε < 2^103`, so `h₁ < 2^39`.
* Fold 2: `s₁ + h₁ * ε < 2^78`, so `h₂ < 2^15`.
* Fold 3: `h₂ * ε < 2^54 < 2^64`, so a single non-overflowing multiply and carry fix finishes. -/
@[inline] def reduce128Sub (eps modU lo hi : UInt64) : UInt64 :=
  let p1Lo := mulWideLo hi eps
  let p1Hi := mulWideHi hi eps
  let s1 := addCarryLo lo p1Lo 0
  let c1 := addCarryOut lo p1Lo 0
  let h1 := p1Hi + c1
  let p2Lo := mulWideLo h1 eps
  let p2Hi := mulWideHi h1 eps
  let s2 := addCarryLo s1 p2Lo 0
  let c2 := addCarryOut s1 p2Lo 0
  let h2 := p2Hi + c2
  let t3 := h2 * eps
  let s3 := addCarryLo s2 t3 0
  let c3 := addCarryOut s2 t3 0
  if c3 < 1 then canonMod modU s3 else s3 + eps

/-- Modular multiplication `(a * b) mod p`. -/
@[inline] def mulMod (eps modU a b : UInt64) : UInt64 :=
  reduce128Sub eps modU (mulWideLo a b) (mulWideHi a b)

/-- Repeated squaring `x ^ (2 ^ k) mod p` (structural on `k`). -/
def sqrNMod (eps modU x : UInt64) : Nat → UInt64
  | 0 => canonMod modU x
  | k + 1 => sqrNMod eps modU (mulMod eps modU x x) k

/-- Modular exponentiation `base ^ exp mod p` (structural on `fuel`). -/
def powModFuel (eps modU acc base : UInt64) (exp : Nat) : Nat → UInt64
  | 0 => acc
  | fuel + 1 =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then mulMod eps modU acc base else acc
      powModFuel eps modU acc' (mulMod eps modU base base) (exp / 2) fuel

/-- `2⁻¹ mod p = (p + 1) / 2` for odd `p = modU`. -/
@[inline] def inv2Mod (modU : UInt64) : UInt64 :=
  (modU >>> 1) + 1

/-- `(2 ^ k)⁻¹ mod p`, computed in `k` multiplications (zero Fermat exponentiation). -/
def invPow2Mod (eps modU : UInt64) (k : Nat) : UInt64 :=
  powModFuel eps modU 1 (inv2Mod modU) k (k + 1)

/-! ## Buffer Initialization, Pointwise Ops, and Scaling -/

/-- Copy `a[0..count)` into `buf[0..count)`, canonicalizing each limb modulo `modU`. -/
def loadModLoop (modU : UInt64) (a buf : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size) (hb : i + rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let v := canonMod modU (a[i]'(by omega))
    let buf' := buf.set i v (by omega)
    loadModLoop modU a buf' (i + 1) rem' (by omega) (by rw [Array.size_set]; omega)

theorem loadModLoop_size (modU : UInt64) (a buf : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size) (hb : i + rem ≤ buf.size) :
    (loadModLoop modU a buf i rem ha hb).size = buf.size := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih =>
    unfold loadModLoop
    rw [ih, Array.size_set]

/-- Allocate a zero-padded buffer of size `n` holding `a[j] % modU`. -/
def loadMod (modU : UInt64) (a : Array UInt64) (n : Nat) (h : a.size ≤ n) : Array UInt64 :=
  let buf := Array.replicate n 0
  loadModLoop modU a buf 0 a.size (by omega) (by rw [Array.size_replicate]; omega)

theorem loadMod_size (modU : UInt64) (a : Array UInt64) (n : Nat) (h : a.size ≤ n) :
    (loadMod modU a n h).size = n := by
  unfold loadMod
  rw [loadModLoop_size, Array.size_replicate]

/-- In-place pointwise multiplication `buf1[i] := buf1[i] * buf2[i] mod p`. -/
def pointwiseMulLoop (eps modU : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size) : Array UInt64 :=
  match rem with
  | 0 => buf1
  | rem' + 1 =>
    let p := mulMod eps modU (buf1[i]'(by omega)) (buf2[i]'(by omega))
    let buf1' := buf1.set i p (by omega)
    pointwiseMulLoop eps modU buf1' buf2 (i + 1) rem' (by rw [Array.size_set]; omega) (by omega)

theorem pointwiseMulLoop_size (eps modU : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size) :
    (pointwiseMulLoop eps modU buf1 buf2 i rem h1 h2).size = buf1.size := by
  induction rem generalizing buf1 i with
  | zero => rfl
  | succ rem' ih =>
    unfold pointwiseMulLoop
    rw [ih, Array.size_set]

/-- In-place pointwise squaring `buf[i] := buf[i] * buf[i] mod p`. -/
def pointwiseSqrLoop (eps modU : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let x := buf[i]'(by omega)
    let buf' := buf.set i (mulMod eps modU x x) (by omega)
    pointwiseSqrLoop eps modU buf' (i + 1) rem' (by rw [Array.size_set]; omega)

theorem pointwiseSqrLoop_size (eps modU : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) :
    (pointwiseSqrLoop eps modU buf i rem h).size = buf.size := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih =>
    unfold pointwiseSqrLoop
    rw [ih, Array.size_set]

/-- In-place scaling `buf[i] := buf[i] * s mod p`. -/
def scaleModLoop (eps modU s : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let v := mulMod eps modU (buf[i]'(by omega)) s
    let buf' := buf.set i v (by omega)
    scaleModLoop eps modU s buf' (i + 1) rem' (by rw [Array.size_set]; omega)

theorem scaleModLoop_size (eps modU s : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) :
    (scaleModLoop eps modU s buf i rem h).size = buf.size := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih =>
    unfold scaleModLoop
    rw [ih, Array.size_set]

/-! ## In-Place DIF Forward NTT (Natural → Bit-Reversed) -/

/-- Inner butterfly loop of one DIF stage on block `[off, off + 2 * half)`. -/
def difFwdInner (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j0 := off + i
    let j1 := j0 + half
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let s := addMod eps modU u v
    let d := subMod eps modU u v
    let t := mulMod eps modU d w
    let buf1 := buf.set j0 s (by omega)
    let buf2 := buf1.set j1 t (by rw [Array.size_set]; omega)
    let w' := mulMod eps modU w wlen
    difFwdInner eps modU wlen buf2 off half (by rw [Array.size_set, Array.size_set]; omega)
      (i + 1) rem' (by omega) w'

theorem difFwdInner_size (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64) :
    (difFwdInner eps modU wlen buf off half hbound i rem hrem w).size = buf.size := by
  induction rem generalizing buf i w with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdInner
    rw [ih, Array.size_set, Array.size_set]

/-- Block loop of one DIF stage across `rem` consecutive blocks of size `2 * half`. -/
def difFwdBlocks (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    have hstep : off + (half + half) ≤ buf.size := by
      have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
        Nat.succ_mul rem' (half + half)
      omega
    let buf' := difFwdInner eps modU wlen buf off half hstep 0 half (Nat.zero_add half) 1
    have hsz : buf'.size = buf.size := difFwdInner_size ..
    have hnext : (off + (half + half)) + rem' * (half + half) ≤ buf'.size := by
      rw [hsz]
      have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
        Nat.succ_mul rem' (half + half)
      omega
    difFwdBlocks eps modU wlen buf' half (off + (half + half)) rem' hnext

theorem difFwdBlocks_size (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size) :
    (difFwdBlocks eps modU wlen buf half off rem hbound).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdBlocks
    rw [ih, difFwdInner_size]

/-- Recursive stage driver for DIF forward NTT of size `2 ^ s` across `numBlocks` blocks.
Runs `s` stages from `half = 2 ^ (s - 1)` down to `1`, squaring `wlen` once per stage. -/
def difFwdStages (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (wlen : UInt64) (hsz : numBlocks * 2 ^ s = buf.size) : Array UInt64 :=
  match s with
  | 0 => buf
  | s' + 1 =>
    let half := 1 <<< s'
    have hhalf : half = 2 ^ s' := by
      dsimp only [half]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hbound : 0 + numBlocks * (half + half) ≤ buf.size := by
      have hp : 2 ^ (s' + 1) = half + half := by
        rw [hhalf, Nat.pow_succ]; omega
      rw [Nat.zero_add, ← hp, hsz]
      exact Nat.le_refl _
    let buf' := difFwdBlocks eps modU wlen buf half 0 numBlocks hbound
    have hsz1 : buf'.size = buf.size := difFwdBlocks_size ..
    have hsz' : (numBlocks + numBlocks) * 2 ^ s' = buf'.size := by
      rw [hsz1, ← hsz, Nat.pow_succ, Nat.add_mul]
      have h1 : numBlocks * 2 ^ s' * 2 = numBlocks * 2 ^ s' + numBlocks * 2 ^ s' :=
        Nat.mul_two _
      have h2 : numBlocks * (2 ^ s' * 2) = numBlocks * 2 ^ s' * 2 := (Nat.mul_assoc ..).symm
      rw [h2, h1]
    let wlen' := mulMod eps modU wlen wlen
    difFwdStages eps modU buf' s' (numBlocks + numBlocks) wlen' hsz'

theorem difFwdStages_size (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (wlen : UInt64) (hsz : numBlocks * 2 ^ s = buf.size) :
    (difFwdStages eps modU buf s numBlocks wlen hsz).size = buf.size := by
  induction s generalizing buf numBlocks wlen with
  | zero => rfl
  | succ s' ih =>
    unfold difFwdStages
    rw [ih, difFwdBlocks_size]

/-! ## In-Place DIT Inverse NTT (Bit-Reversed → Natural) -/

/-- Inner butterfly loop of one DIT stage on block `[off, off + 2 * half)`. -/
def ditInvInner (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j0 := off + i
    let j1 := j0 + half
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let t := mulMod eps modU v w
    let s := addMod eps modU u t
    let d := subMod eps modU u t
    let buf1 := buf.set j0 s (by omega)
    let buf2 := buf1.set j1 d (by rw [Array.size_set]; omega)
    let w' := mulMod eps modU w wlen
    ditInvInner eps modU wlen buf2 off half (by rw [Array.size_set, Array.size_set]; omega)
      (i + 1) rem' (by omega) w'

theorem ditInvInner_size (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64) :
    (ditInvInner eps modU wlen buf off half hbound i rem hrem w).size = buf.size := by
  induction rem generalizing buf i w with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvInner
    rw [ih, Array.size_set, Array.size_set]

/-- Block loop of one DIT stage across `rem` consecutive blocks of size `2 * half`. -/
def ditInvBlocks (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    have hstep : off + (half + half) ≤ buf.size := by
      have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
        Nat.succ_mul rem' (half + half)
      omega
    let buf' := ditInvInner eps modU wlen buf off half hstep 0 half (Nat.zero_add half) 1
    have hsz : buf'.size = buf.size := ditInvInner_size ..
    have hnext : (off + (half + half)) + rem' * (half + half) ≤ buf'.size := by
      rw [hsz]
      have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
        Nat.succ_mul rem' (half + half)
      omega
    ditInvBlocks eps modU wlen buf' half (off + (half + half)) rem' hnext

theorem ditInvBlocks_size (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size) :
    (ditInvBlocks eps modU wlen buf half off rem hbound).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvBlocks
    rw [ih, ditInvInner_size]

/-- Tail-recursive stage driver for DIT inverse NTT.
Runs `rem` stages starting from `half` (doubling `half` and halving `numBlocks` each step),
using `wlen = rootInv ^ (2 ^ (rem - 1)) mod p` for each stage. -/
def ditInvStagesLoop (eps modU rootInv : UInt64) (buf : Array UInt64)
    (rem numBlocks half : Nat) (hsz : numBlocks * (half + half) = buf.size)
    (hdiv : rem = 0 ∨ 2 ^ (rem - 1) ∣ numBlocks) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    have hbound : 0 + numBlocks * (half + half) ≤ buf.size := by
      rw [Nat.zero_add, hsz]; exact Nat.le_refl _
    let wlen := sqrNMod eps modU rootInv rem'
    let buf' := ditInvBlocks eps modU wlen buf half 0 numBlocks hbound
    match rem' with
    | 0 => buf'
    | rem'' + 1 =>
      have hd : 2 ^ (rem'' + 1) ∣ numBlocks := by
        rcases hdiv with h0 | hd
        · cases h0
        · exact hd
      have hnb : numBlocks = (numBlocks / 2) + (numBlocks / 2) := by
        have h2 : 2 ∣ numBlocks := by
          have : 2 ^ (rem'' + 1) = 2 * 2 ^ rem'' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this] at hd
          exact Nat.dvd_trans ⟨2 ^ rem'', rfl⟩ hd
        omega
      have hsz' : (numBlocks / 2) * ((half + half) + (half + half)) = buf'.size := by
        calc numBlocks / 2 * ((half + half) + (half + half))
            = (numBlocks / 2 + numBlocks / 2) * (half + half) := by rw [Nat.mul_add, Nat.add_mul]
          _ = numBlocks * (half + half) := by rw [← hnb]
          _ = buf.size := hsz
          _ = buf'.size := (ditInvBlocks_size ..).symm
      have hdiv' : rem'' + 1 = 0 ∨ 2 ^ rem'' ∣ numBlocks / 2 := by
        right
        rcases hd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (2 ^ rem'' * q) 2,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      ditInvStagesLoop eps modU rootInv buf' (rem'' + 1) (numBlocks / 2) (half + half) hsz' hdiv'

theorem ditInvStagesLoop_size (eps modU rootInv : UInt64) (buf : Array UInt64)
    (rem numBlocks half : Nat) (hsz : numBlocks * (half + half) = buf.size)
    (hdiv : rem = 0 ∨ 2 ^ (rem - 1) ∣ numBlocks) :
    (ditInvStagesLoop eps modU rootInv buf rem numBlocks half hsz hdiv).size = buf.size := by
  induction rem generalizing buf numBlocks half with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvStagesLoop
    cases rem' with
    | zero => exact ditInvBlocks_size ..
    | succ rem'' =>
      dsimp only
      rw [ih, ditInvBlocks_size]

/-- Stage driver for DIT inverse NTT of size `2 ^ s` across `numBlocks` blocks.
Runs `s` stages from `half = 1` up to `2 ^ (s - 1)`. -/
def ditInvStages (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (rootInv : UInt64) (hsz : numBlocks * 2 ^ s = buf.size) : Array UInt64 :=
  match s with
  | 0 => buf
  | s' + 1 =>
    let half := 1 <<< s'
    have hhalf : half = 2 ^ s' := by
      dsimp only [half]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hnb : numBlocks * half * (1 + 1) = buf.size := by
      rw [hhalf, ← hsz, Nat.pow_succ, Nat.mul_assoc]
    have hdiv : s' + 1 = 0 ∨ 2 ^ s' ∣ numBlocks * half :=
      Or.inr ⟨numBlocks, by rw [hhalf, Nat.mul_comm]⟩
    ditInvStagesLoop eps modU rootInv buf (s' + 1) (numBlocks * half) 1 hnb hdiv

theorem ditInvStages_size (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (rootInv : UInt64) (hsz : numBlocks * 2 ^ s = buf.size) :
    (ditInvStages eps modU buf s numBlocks rootInv hsz).size = buf.size := by
  cases s with
  | zero => rfl
  | succ s' =>
    unfold ditInvStages
    exact ditInvStagesLoop_size ..

/-! ## Single-Prime Convolution and Squaring -/

/-- Compute the linear convolution of `a` and `b` modulo `p = 2^64 - ε` in a buffer of size
`n = 2 ^ k` (`a.size + b.size ≤ n`, `k ≤ 32`). -/
def convolvePrime (eps modU w iw : UInt64) (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n) (hb : b.size ≤ n) : Array UInt64 :=
  let root := sqrNMod eps modU w (32 - k)
  let rootInv := sqrNMod eps modU iw (32 - k)
  let invN := invPow2Mod eps modU k
  let buf1 := loadMod modU a n ha
  let buf2 := loadMod modU b n hb
  have h1 : 1 * 2 ^ k = buf1.size := by rw [Nat.one_mul, loadMod_size, hn]
  have h2 : 1 * 2 ^ k = buf2.size := by rw [Nat.one_mul, loadMod_size, hn]
  let f1 := difFwdStages eps modU buf1 k 1 root h1
  let f2 := difFwdStages eps modU buf2 k 1 root h2
  have hf1 : f1.size = n := by rw [difFwdStages_size, loadMod_size]
  have hf2 : f2.size = n := by rw [difFwdStages_size, loadMod_size]
  let prod := pointwiseMulLoop eps modU f1 f2 0 n (by omega) (by omega)
  have hprod : 1 * 2 ^ k = prod.size := by
    rw [Nat.one_mul, pointwiseMulLoop_size, hf1, hn]
  let inv := ditInvStages eps modU prod k 1 rootInv hprod
  have hinv : inv.size = n := by rw [ditInvStages_size, pointwiseMulLoop_size, hf1]
  scaleModLoop eps modU invN inv 0 n (by omega)

theorem convolvePrime_size (eps modU w iw : UInt64) (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n) (hb : b.size ≤ n) :
    (convolvePrime eps modU w iw a b k n hn ha hb).size = n := by
  unfold convolvePrime
  rw [scaleModLoop_size, ditInvStages_size, pointwiseMulLoop_size, difFwdStages_size, loadMod_size]

/-- Compute the linear auto-convolution of `a` with itself modulo `p = 2^64 - ε` using only
one forward NTT, one pointwise square, and one inverse NTT. -/
def squarePrime (eps modU w iw : UInt64) (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n) : Array UInt64 :=
  let root := sqrNMod eps modU w (32 - k)
  let rootInv := sqrNMod eps modU iw (32 - k)
  let invN := invPow2Mod eps modU k
  let buf := loadMod modU a n ha
  have h1 : 1 * 2 ^ k = buf.size := by rw [Nat.one_mul, loadMod_size, hn]
  let f := difFwdStages eps modU buf k 1 root h1
  have hf : f.size = n := by rw [difFwdStages_size, loadMod_size]
  let sq := pointwiseSqrLoop eps modU f 0 n (by omega)
  have hsq : 1 * 2 ^ k = sq.size := by
    rw [Nat.one_mul, pointwiseSqrLoop_size, hf, hn]
  let inv := ditInvStages eps modU sq k 1 rootInv hsq
  have hinv : inv.size = n := by rw [ditInvStages_size, pointwiseSqrLoop_size, hf]
  scaleModLoop eps modU invN inv 0 n (by omega)

theorem squarePrime_size (eps modU w iw : UInt64) (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n) :
    (squarePrime eps modU w iw a k n hn ha).size = n := by
  unfold squarePrime
  rw [scaleModLoop_size, ditInvStages_size, pointwiseSqrLoop_size, difFwdStages_size, loadMod_size]

/-! ## Fused Garner CRT Reconstruction and 3-Limb Carry Propagation -/

/-- Compute Garner CRT mixed-radix digits `(x2, x3)` from `(r1, r2, r3)` (factored out so
each definition stays well within `IxCK`'s kernel-oracle annotation fuel budget). -/
def garnerDigits (r1 r2 r3 : UInt64) : UInt64 × UInt64 :=
  let x1Mod2 := canonMod modU2 r1
  let d12 := subMod eps2 modU2 r2 x1Mod2
  let x2 := mulMod eps2 modU2 d12 inv12
  let x1Mod3 := canonMod modU3 r1
  let x2Mod3 := canonMod modU3 x2
  let t12Mod3 := addMod eps3 modU3 x1Mod3 (mulMod eps3 modU3 p1ModP3 x2Mod3)
  let d123 := subMod eps3 modU3 r3 t12Mod3
  let x3 := mulMod eps3 modU3 d123 inv123
  (x2, x3)

/-- Compute `s + t = x1 + p1*x2 + p1*p2*x3` as three 64-bit limbs `(u0, u1, u2)`. -/
def garnerSum3 (x1 x2 x3 : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p1x2Lo := mulWideLo modU1 x2
  let p1x2Hi := mulWideHi modU1 x2
  let s0 := addCarryLo p1x2Lo x1 0
  let s1 := addCarryLo p1x2Hi (addCarryOut p1x2Lo x1 0) 0
  let aLo := mulWideLo p1p2Lo x3
  let aHi := mulWideHi p1p2Lo x3
  let bLo := mulWideLo p1p2Hi x3
  let bHi := mulWideHi p1p2Hi x3
  let t1 := addCarryLo aHi bLo 0
  let t2 := bHi + addCarryOut aHi bLo 0
  let u0 := addCarryLo s0 aLo 0
  let uc0 := addCarryOut s0 aLo 0
  let u1 := addCarryLo s1 t1 uc0
  let u2 := addCarryLo t2 (addCarryOut s1 t1 uc0) 0
  (u0, u1, u2)

/-- Carry limb `d1` of `(u0, u1, u2) + (cy0, cy1)`. -/
def garnerAddCarryD1 (u0 u1 cy0 cy1 : UInt64) : UInt64 :=
  addCarryLo u1 cy1 (addCarryOut u0 cy0 0)

/-- Carry limb `d2` of `(u0, u1, u2) + (cy0, cy1)`. -/
def garnerAddCarryD2 (u0 u1 u2 cy0 cy1 : UInt64) : UInt64 :=
  addCarryLo u2 (addCarryOut u1 cy1 (addCarryOut u0 cy0 0)) 0

/-- Reconstruct exact 3-limb coefficients from `(b1[i], b2[i], b3[i])` via Garner CRT and
propagate the 2-limb carry `cy0 + cy1 * 2^64` directly into `out[i]` in a single pass.
Computes `d0 := addCarryLo u0 cy0 0` directly at `out.set` so `natRep.packedStore` sees a
native 64-bit word. -/
def garnerLoop (b1 b2 b3 out : Array UInt64) (i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size)
    (ho : i + rem ≤ out.size) : Array UInt64 :=
  match rem with
  | 0 => out
  | rem' + 1 =>
    let r1 := b1[i]'(by omega)
    let r2 := b2[i]'(by omega)
    let r3 := b3[i]'(by omega)
    let (x2, x3) := garnerDigits r1 r2 r3
    let (u0, u1, u2) := garnerSum3 r1 x2 x3
    let out' := out.set i (addCarryLo u0 cy0 0) (by omega)
    garnerLoop b1 b2 b3 out' (i + 1) rem'
      (garnerAddCarryD1 u0 u1 cy0 cy1) (garnerAddCarryD2 u0 u1 u2 cy0 cy1)
      (by omega) (by omega) (by omega) (by rw [Array.size_set]; omega)

theorem garnerLoop_size (b1 b2 b3 out : Array UInt64) (i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size)
    (ho : i + rem ≤ out.size) :
    (garnerLoop b1 b2 b3 out i rem cy0 cy1 h1 h2 h3 ho).size = out.size := by
  induction rem generalizing out i cy0 cy1 with
  | zero => rfl
  | succ rem' ih =>
    unfold garnerLoop
    rw [ih, Array.size_set]

/-! ## Power-of-Two Sizing -/

/-- Find the smallest `k ≤ 28` such that `target ≤ 2 ^ k` (structural fuel loop). -/
def nextLog2Loop (target : Nat) : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | fuel + 1, k, pow =>
    if target ≤ pow then k else nextLog2Loop target fuel (k + 1) (pow + pow)

def nextLog2 (target : Nat) : Nat :=
  nextLog2Loop target 28 0 1

theorem nextLog2_spec (target : Nat) (h : target ≤ 2 ^ 28) :
    nextLog2 target ≤ 28 ∧ target ≤ 2 ^ nextLog2 target := by
  suffices aux : ∀ (fuel k : Nat),
      target ≤ 2 ^ (k + fuel) →
      nextLog2Loop target fuel k (2 ^ k) ≤ k + fuel ∧
      target ≤ 2 ^ nextLog2Loop target fuel k (2 ^ k) by
    have := aux 28 0 (by simpa using h)
    simpa [nextLog2] using this
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    exact ⟨Nat.le_refl _, hk⟩
  | succ fuel' ih =>
    intro k hk
    unfold nextLog2Loop
    by_cases hle : target ≤ 2 ^ k
    · rw [ite_eq_left hle]
      exact ⟨by omega, hle⟩
    · rw [ite_eq_right hle]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      rw [hpow]
      have hk' : target ≤ 2 ^ (k + 1 + fuel') := by
        have heq : k + 1 + fuel' = k + (fuel' + 1) := by omega
        rw [heq]; exact hk
      have ⟨h1, h2⟩ := ih (k + 1) hk'
      exact ⟨by omega, h2⟩

end NttMul

/-! ## Public API (`IxMP.Mpn`) -/

/-- Recommended limb-count threshold for switching from Toom multiplication to 3-prime NTT. -/
def nttMulThreshold : Nat := 2048

/-- Guard predicate: both operands non-empty and total product length fits in `2^28` limbs. -/
def canNttMul (n m : Nat) : Bool :=
  0 < n && 0 < m && n + m ≤ 1 <<< 28

/-- Exact product limbs of `a * b` using 3-prime 64-bit generalized Goldilocks NTT and Garner CRT.
Returns `Array.replicate (a.size + b.size) 0` when either input is empty, and `#[]` if
`a.size + b.size > 2^28`. -/
def nttMulLimbs (a b : Array UInt64) : Array UInt64 :=
  let outLen := a.size + b.size
  if a.size = 0 || b.size = 0 then
    Array.replicate outLen 0
  else if hcap : outLen ≤ 1 <<< 28 then
    let k := NttMul.nextLog2 outLen
    let n := 1 <<< k
    have hn : n = 2 ^ k := by dsimp only [n]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hcap' : outLen ≤ 2 ^ 28 := by
      have : (1 : Nat) <<< 28 = 2 ^ 28 := by decide
      omega
    have hge : outLen ≤ n := by rw [hn]; exact (NttMul.nextLog2_spec outLen hcap').2
    have ha : a.size ≤ n := by omega
    have hb : b.size ≤ n := by omega
    let b1 := NttMul.convolvePrime NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a b k n hn ha hb
    let b2 := NttMul.convolvePrime NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a b k n hn ha hb
    let b3 := NttMul.convolvePrime NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a b k n hn ha hb
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    let out := Array.replicate outLen 0
    have ho : 0 + outLen ≤ out.size := by rw [Nat.zero_add, Array.size_replicate]; exact Nat.le_refl _
    NttMul.garnerLoop b1 b2 b3 out 0 outLen 0 0 h1 h2 h3 ho
  else
    #[]

/-- Exact square limbs of `a * a` using 3-prime 64-bit generalized Goldilocks NTT and Garner CRT.
Skips the second forward NTT (3 forward + 3 inverse NTTs instead of 4 forward + 3 inverse).
Returns `#[]` if `a` is empty or `2 * a.size > 2^28`. -/
def nttSqrLimbs (a : Array UInt64) : Array UInt64 :=
  let outLen := a.size + a.size
  if a.size = 0 then
    #[]
  else if hcap : outLen ≤ 1 <<< 28 then
    let k := NttMul.nextLog2 outLen
    let n := 1 <<< k
    have hn : n = 2 ^ k := by dsimp only [n]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hcap' : outLen ≤ 2 ^ 28 := by
      have : (1 : Nat) <<< 28 = 2 ^ 28 := by decide
      omega
    have hge : outLen ≤ n := by rw [hn]; exact (NttMul.nextLog2_spec outLen hcap').2
    have ha : a.size ≤ n := by omega
    let b1 := NttMul.squarePrime NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a k n hn ha
    let b2 := NttMul.squarePrime NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a k n hn ha
    let b3 := NttMul.squarePrime NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a k n hn ha
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    let out := Array.replicate outLen 0
    have ho : 0 + outLen ≤ out.size := by rw [Nat.zero_add, Array.size_replicate]; exact Nat.le_refl _
    NttMul.garnerLoop b1 b2 b3 out 0 outLen 0 0 h1 h2 h3 ho
  else
    #[]

end IxMP.Mpn

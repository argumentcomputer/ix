import IxMP.Field.Goldilocks

/-!
# Certified Goldilocks Radix-2 NTT & Coset LDE (`IxMP.Ntt.Goldilocks`)

Pure-Lean, proof-indexed, in-place `Array Goldilocks` Number-Theoretic Transforms over the
Goldilocks prime field `p = 2^64 - 2^32 + 1` (two-adicity `32`, generator `g = 7`):

- `twoAdicGenerators`: exact 33-entry Plonky3 / `CertiFRI` table (`entry k` generates the subgroup
  of order `2^k`, with `entry (k + 1) ^ 2 = entry k` mod `p`). Every constant is built from
  32-bit `UInt64` halves (`mkU64`) so no `Nat` literal reaches `2^63`.
- `cosetShift`: `ofUInt64 7` (multiplicative generator of `𝔽_p^*`).
- `bitRev` / `bitRevPermute`: bit-reversal permutation (in-place swaps on proof-indexed arrays).
- `nttDit`: Cooley-Tukey radix-2 DIT forward NTT (natural order in → natural order out).
- `nttDifBitRev`: Gentleman-Sande radix-2 DIF forward NTT (natural order in → bit-reversed out).
- `nttDif`: DIF forward NTT composed with `bitRevPermute` (natural order in → natural order out).
- `inttDit`: inverse DIT NTT (natural order in → natural order out, scaled by `N⁻¹ mod p`).
- `inttDifBitRev`: inverse DIF NTT (natural order in → bit-reversed out, scaled by `N⁻¹ mod p`).
- `inttDif`: inverse DIF NTT (natural order in → natural order out).
- `inttFromBitRev`: DIF→DIT fast inverse pairing (bit-reversed in → natural order out, no bit-rev).
- `cosetNtt`: coset DFT evaluating a degree `< N` polynomial on `shift · ⟨ω_N⟩`.
- `cosetLde`: coset low-degree extension (`scale by 7^i`, zero-pad to `2^(logN + logBlowup)`,
  forward DIT NTT).
- `cosetLdeFromEvals`: interpolate evaluations on `⟨ω_{logN}⟩` via `inttDit` and run `cosetLde`.
- `dftEval` / `cosetDftEval`: direct mathematical DFT specifications.

Correctness, round-trip, DIT/DIF equivalence, and coset-evaluation theorems live in
`IxMP.Ntt.Proof.Goldilocks`.
-/

set_option autoImplicit false

namespace IxMP.Ntt.Goldilocks

open IxMP.Field IxMP.Field.Goldilocks

/-- Construct a `UInt64` from 32-bit high and low halves (avoids `Nat` literals `≥ 2^63`). -/
@[inline] def mkU64 (hi lo : UInt64) : UInt64 := (hi <<< 32) ||| lo

/-- Two-adicity of the Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
def twoAdicity : Nat := 32

/-- Multiplicative inverse of `2` modulo `p`: `(p + 1) / 2 = 0x7fffffff80000001`. -/
@[inline] def INV2 : Goldilocks := ⟨mkU64 0x7fffffff 0x80000001⟩

/-- Exact 33-entry Plonky3 / `CertiFRI` table `Goldilocks::TWO_ADIC_GENERATORS`.
Entry `k` (`0 ≤ k ≤ 32`) is a primitive `2^k`-th root of unity modulo `p`, and
`twoAdicGenerators[k + 1] ^ 2 ≡ twoAdicGenerators[k] (mod p)`. -/
def twoAdicGenerators : Array UInt64 := #[
  mkU64 0x00000000 0x00000001, mkU64 0xffffffff 0x00000000, mkU64 0x00010000 0x00000000,
  mkU64 0xfffffffe 0xff000001, mkU64 0xefffffff 0x00000001, mkU64 0x00003fff 0xffffc000,
  mkU64 0x00000080 0x00000000, mkU64 0xf80007ff 0x08000001, mkU64 0xbf79143c 0xe60ca966,
  mkU64 0x1905d02a 0x5c411f4e, mkU64 0x9d8f2ad7 0x8bfed972, mkU64 0x0653b480 0x1da1c8cf,
  mkU64 0xf2c35199 0x959dfcb6, mkU64 0x1544ef23 0x35d17997, mkU64 0xe0ee0993 0x10bba1e2,
  mkU64 0xf6b2cffe 0x2306baac, mkU64 0x54df9630 0xbf79450e, mkU64 0xabd0a6e8 0xaa3d8a0e,
  mkU64 0x81281a7b 0x05f9beac, mkU64 0xfbd41c6b 0x8caa3302, mkU64 0x30ba2ecd 0x5e93e76d,
  mkU64 0xf502aef5 0x32322654, mkU64 0x4b2a18ad 0xe67246b5, mkU64 0xea9d5a13 0x36fbc98b,
  mkU64 0x86cdcc31 0xc307e171, mkU64 0x4bbaf597 0x6ecfefd8, mkU64 0xed41d05b 0x78d6e286,
  mkU64 0x10d78dd8 0x915a171d, mkU64 0x59049500 0x004a4485, mkU64 0xdfa8c93b 0xa46d2666,
  mkU64 0x7e9bd009 0xb86a0845, mkU64 0x400a7f75 0x5588e659, mkU64 0x185629dc 0xda58878c]

/-- Primitive `2^logN`-th root of unity for `logN ≤ 32`; returns `0` for `logN > 32`. -/
def twoAdicGenerator (logN : Nat) : Goldilocks :=
  match twoAdicGenerators[logN]? with
  | some w => Goldilocks.ofUInt64 w
  | none => Goldilocks.zero

/-- Inverse of the primitive `2^logN`-th root of unity. -/
def invTwoAdicGenerator (logN : Nat) : Goldilocks :=
  Goldilocks.inv (twoAdicGenerator logN)

/-- Standard Plonky3 / `CertiFRI` coset shift `g = 7`. -/
@[inline] def cosetShift : Goldilocks := Goldilocks.ofUInt64 7

/-- Multiplicative inverse `(2^logN)⁻¹ mod p = (2⁻¹)^logN`. -/
def invTwoPow (logN : Nat) : Goldilocks :=
  Goldilocks.pow INV2 logN

/-! ## Bit-Reversal Permutation -/

/-- Reverse the low `k` bits of `x`, shifting into `acc`. -/
def bitRevLoop : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc => bitRevLoop k (x >>> 1) ((acc <<< 1) ||| (x &&& 1))

/-- Reverse the low `logN` bits of `i`. -/
@[inline] def bitRev (logN i : Nat) : Nat :=
  bitRevLoop logN i 0

/-- Proof-indexed in-place bit-reversal swap loop. -/
def bitRevSwapLoop (logN n i : Nat) (a : Array Goldilocks) (hsz : a.size = n) :
    { b : Array Goldilocks // b.size = n } :=
  if h : i < n then
    let j := bitRev logN i
    if hj : i < j ∧ j < n then
      let vi := a[i]'(by omega)
      let vj := a[j]'(by omega)
      let a1 := a.set i vj (by omega)
      let a2 := a1.set j vi (by rw [Array.size_set]; omega)
      bitRevSwapLoop logN n (i + 1) a2 (by rw [Array.size_set, Array.size_set, hsz])
    else
      bitRevSwapLoop logN n (i + 1) a hsz
  else ⟨a, hsz⟩
termination_by n - i

/-- In-place bit-reversal permutation on an array of length `2^logN` (leaves other sizes unchanged). -/
def bitRevPermute (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    (bitRevSwapLoop logN (2 ^ logN) 0 a h).val
  else a

/-! ## Canonicalization & Scaling Helpers -/

/-- Map a function across a proof-indexed array preserving its size. -/
def mapArrLoop (f : Goldilocks → Goldilocks) (n i : Nat) (a : Array Goldilocks) (hsz : a.size = n) :
    { b : Array Goldilocks // b.size = n } :=
  if h : i < n then
    let v := f (a[i]'(by omega))
    let a' := a.set i v (by omega)
    mapArrLoop f n (i + 1) a' (by rw [Array.size_set, hsz])
  else ⟨a, hsz⟩
termination_by n - i

/-- In-place canonicalization of every element in `a`. -/
def canonicalizeArr (a : Array Goldilocks) : Array Goldilocks :=
  (mapArrLoop Goldilocks.canonicalize a.size 0 a rfl).val

/-- In-place scaling of every element in `a` by `s`. -/
def scaleArr (s : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  (mapArrLoop (Goldilocks.mul s) a.size 0 a rfl).val

/-- Proof-indexed in-place coset scaling loop: `a[i] ↦ a[i] * shift^i`. -/
def cosetScaleLoop (shift : Goldilocks) (n i : Nat) (curPow : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = n) :
    { b : Array Goldilocks // b.size = n } :=
  if h : i < n then
    let v := Goldilocks.mul (a[i]'(by omega)) curPow
    let a' := a.set i v (by omega)
    cosetScaleLoop shift n (i + 1) (Goldilocks.mul curPow shift) a' (by rw [Array.size_set, hsz])
  else ⟨a, hsz⟩
termination_by n - i

/-- Multiply entry `i` of `a` by `shift^i` in-place. -/
def cosetScale (shift : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  (cosetScaleLoop shift a.size 0 Goldilocks.one a rfl).val

/-- Zero-pad (or truncate if larger) an array to exact length `target`. -/
def padZero (target : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  Array.ofFn fun (i : Fin target) =>
    if h : i.val < a.size then (a[i.val]'h).canonicalize else Goldilocks.zero

/-! ## Radix-2 DIT Butterflies (Cooley-Tukey) -/

/-- Inner butterfly loop for one DIT block `[start, start + 2 * half)`. -/
def ditInner (n start half j : Nat) (w wLen : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = n) (hb : start + 2 * half ≤ n) :
    { b : Array Goldilocks // b.size = n } :=
  if h : j < half then
    let i0 := start + j
    let i1 := i0 + half
    let u := a[i0]'(by omega)
    let v := Goldilocks.mul (a[i1]'(by omega)) w
    let a1 := a.set i0 (Goldilocks.add u v) (by omega)
    let a2 := a1.set i1 (Goldilocks.sub u v) (by rw [Array.size_set]; omega)
    ditInner n start half (j + 1) (Goldilocks.mul w wLen) wLen a2
      (by rw [Array.size_set, Array.size_set, hsz]) hb
  else ⟨a, hsz⟩
termination_by half - j

/-- Block loop across all `n / (2 * half)` DIT blocks of one stage. -/
def ditBlockLoop (n start half : Nat) (wLen : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = n) (hhalf : 0 < half) :
    { b : Array Goldilocks // b.size = n } :=
  if hb : start + 2 * half ≤ n then
    let res := ditInner n start half 0 Goldilocks.one wLen a hsz hb
    ditBlockLoop n (start + 2 * half) half wLen res.val res.property hhalf
  else ⟨a, hsz⟩
termination_by n - start

/-- Stage loop for DIT stages `s, s + 1, ..., logN - 1` (each stage doubles block size). -/
def ditStageLoop (logN s : Nat) (inverse : Bool)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    { b : Array Goldilocks // b.size = 2 ^ logN } :=
  if hs : s < logN then
    let half := 2 ^ s
    let root := twoAdicGenerator (s + 1)
    let wLen := if inverse then Goldilocks.inv root else root
    let res := ditBlockLoop (2 ^ logN) 0 half wLen a hsz (Nat.two_pow_pos s)
    ditStageLoop logN (s + 1) inverse res.val res.property
  else ⟨a, hsz⟩
termination_by logN - s

/-- Canonicalize the sole element of a size-1 array (`logN = 0`). -/
@[inline] def canonicalizeOne (n : Nat) (a : Array Goldilocks) (hsz : a.size = n) :
    { b : Array Goldilocks // b.size = n } :=
  if h0 : 0 < n then
    ⟨a.set 0 (a[0]'(by omega)).canonicalize (by omega), by rw [Array.size_set, hsz]⟩
  else ⟨a, hsz⟩

/-- Radix-2 DIT butterfly passes without the initial bit-reversal (bit-reversed in → natural out). -/
def nttDitNoBitRev (logN : Nat) (inverse : Bool) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    if logN = 0 then (canonicalizeOne (2 ^ logN) a h).val
    else (ditStageLoop logN 0 inverse a h).val
  else a

/-- Cooley-Tukey radix-2 DIT forward NTT (natural order in → natural order out). -/
def nttDit (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    if logN = 0 then (canonicalizeOne (2 ^ logN) a h).val
    else
      let br := bitRevSwapLoop logN (2 ^ logN) 0 a h
      (ditStageLoop logN 0 false br.val br.property).val
  else a

/-- Cooley-Tukey radix-2 DIT inverse NTT (natural order in → natural order out). -/
def inttDit (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    let br := bitRevSwapLoop logN (2 ^ logN) 0 a h
    let raw := ditStageLoop logN 0 true br.val br.property
    (mapArrLoop (Goldilocks.mul (invTwoPow logN)) (2 ^ logN) 0 raw.val raw.property).val
  else a

/-! ## Radix-2 DIF Butterflies (Gentleman-Sande) -/

/-- Inner butterfly loop for one DIF block `[start, start + 2 * half)`. -/
def difInner (n start half j : Nat) (w wLen : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = n) (hb : start + 2 * half ≤ n) :
    { b : Array Goldilocks // b.size = n } :=
  if h : j < half then
    let i0 := start + j
    let i1 := i0 + half
    let u := a[i0]'(by omega)
    let v := a[i1]'(by omega)
    let a1 := a.set i0 (Goldilocks.add u v) (by omega)
    let a2 := a1.set i1 (Goldilocks.mul (Goldilocks.sub u v) w) (by rw [Array.size_set]; omega)
    difInner n start half (j + 1) (Goldilocks.mul w wLen) wLen a2
      (by rw [Array.size_set, Array.size_set, hsz]) hb
  else ⟨a, hsz⟩
termination_by half - j

/-- Block loop across all `n / (2 * half)` DIF blocks of one stage. -/
def difBlockLoop (n start half : Nat) (wLen : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = n) (hhalf : 0 < half) :
    { b : Array Goldilocks // b.size = n } :=
  if hb : start + 2 * half ≤ n then
    let res := difInner n start half 0 Goldilocks.one wLen a hsz hb
    difBlockLoop n (start + 2 * half) half wLen res.val res.property hhalf
  else ⟨a, hsz⟩
termination_by n - start

/-- Stage loop for DIF stages `rem = logN, logN - 1, ..., 1` (each stage halves block size). -/
def difStageLoop (logN rem : Nat) (inverse : Bool)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    { b : Array Goldilocks // b.size = 2 ^ logN } :=
  match rem with
  | 0 => ⟨a, hsz⟩
  | m + 1 =>
    let half := 2 ^ m
    let root := twoAdicGenerator (m + 1)
    let wLen := if inverse then Goldilocks.inv root else root
    let res := difBlockLoop (2 ^ logN) 0 half wLen a hsz (Nat.two_pow_pos m)
    difStageLoop logN m inverse res.val res.property

/-- Gentleman-Sande radix-2 DIF forward NTT (natural order in → bit-reversed order out). -/
def nttDifBitRev (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    if logN = 0 then (canonicalizeOne (2 ^ logN) a h).val
    else (difStageLoop logN logN false a h).val
  else a

/-- Gentleman-Sande radix-2 DIF forward NTT (natural order in → natural order out). -/
def nttDif (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    if logN = 0 then (canonicalizeOne (2 ^ logN) a h).val
    else
      let raw := difStageLoop logN logN false a h
      (bitRevSwapLoop logN (2 ^ logN) 0 raw.val raw.property).val
  else a

/-- Gentleman-Sande radix-2 DIF inverse NTT (natural order in → bit-reversed out, scaled by `N⁻¹`). -/
def inttDifBitRev (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    let raw := difStageLoop logN logN true a h
    (mapArrLoop (Goldilocks.mul (invTwoPow logN)) (2 ^ logN) 0 raw.val raw.property).val
  else a

/-- Gentleman-Sande radix-2 DIF inverse NTT (natural order in → natural order out). -/
def inttDif (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    let raw := difStageLoop logN logN true a h
    let br := bitRevSwapLoop logN (2 ^ logN) 0 raw.val raw.property
    (mapArrLoop (Goldilocks.mul (invTwoPow logN)) (2 ^ logN) 0 br.val br.property).val
  else a

/-- Fast Plonky3 DIF→DIT inverse pairing (bit-reversed in → natural order out, zero bit-rev). -/
def inttFromBitRev (logN : Nat) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    let raw := ditStageLoop logN 0 true a h
    (mapArrLoop (Goldilocks.mul (invTwoPow logN)) (2 ^ logN) 0 raw.val raw.property).val
  else a

/-! ## Coset NTT & Coset LDE -/

/-- Forward coset NTT: evaluates polynomial `a` at `shift · ω_N^k` for `k = 0, ..., 2^logN - 1`. -/
def cosetNtt (logN : Nat) (shift : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  if h : a.size = 2 ^ logN then
    let sc := cosetScaleLoop shift (2 ^ logN) 0 Goldilocks.one a h
    let br := bitRevSwapLoop logN (2 ^ logN) 0 sc.val sc.property
    (ditStageLoop logN 0 false br.val br.property).val
  else a

/-- Coset low-degree extension from polynomial coefficients:
scale `coeffs[i]` by `cosetShift^i` (`cosetShift = 7`), zero-pad to `2^(logN + logBlowup)`,
and run forward radix-2 DIT NTT (matching Plonky3 `Radix2Dit` coset evaluation domain). -/
def cosetLde (logN logBlowup : Nat) (coeffs : Array Goldilocks) : Array Goldilocks :=
  let extLog := logN + logBlowup
  let extN := 2 ^ extLog
  let sc := cosetScale cosetShift coeffs
  let padded := padZero extN sc
  nttDit extLog padded

/-- Coset LDE starting from evaluations on `⟨ω_{logN}⟩`:
interpolate via `inttDit`, then evaluate on `7 · ⟨ω_{logN + logBlowup}⟩` via `cosetLde`. -/
def cosetLdeFromEvals (logN logBlowup : Nat) (evals : Array Goldilocks) : Array Goldilocks :=
  cosetLde logN logBlowup (inttDit logN evals)

/-! ## Mathematical DFT & Polynomial Evaluation Specifications -/

/-- Sum `f 0 + f 1 + ... + f (n - 1)` in `Goldilocks` (returns canonical zero when `n = 0`). -/
def fieldSum : Nat → (Nat → Goldilocks) → Goldilocks
  | 0, _ => Goldilocks.zero
  | n + 1, f => Goldilocks.add (fieldSum n f) (f n)

/-- Evaluate polynomial with coefficients `a[0..a.size)` at point `x ∈ 𝔽_p`. -/
def polyEval (a : Array Goldilocks) (x : Goldilocks) : Goldilocks :=
  fieldSum a.size fun i =>
    Goldilocks.mul (a.getD i Goldilocks.zero) (Goldilocks.pow x i)

/-- Direct DFT specification with primitive root `ω`: entry `k` is `∑_{i < a.size} a[i] · ω^(i·k)`. -/
def dftEval (ω : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  Array.ofFn fun (k : Fin a.size) =>
    polyEval a (Goldilocks.pow ω k.val)

/-- Direct coset DFT specification: entry `k` is `∑_{i < a.size} a[i] · (shift · ω^k)^i`. -/
def cosetDftEval (shift ω : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  Array.ofFn fun (k : Fin a.size) =>
    polyEval a (Goldilocks.mul shift (Goldilocks.pow ω k.val))

end IxMP.Ntt.Goldilocks

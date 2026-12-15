import IxMP.Field.Ntt
import IxMP.Poly.StarkPoly

/-!
# Certified Coset-NTT, Reed-Solomon LDE & Polynomial Folding (`IxMP.Field.CosetNtt`)

Unifies the proof-indexed in-place radix-2 NTT (`IxMP.Field.Ntt`) with STARK polynomials and
FRI folding (`IxMP.Poly.StarkPoly`) over the Goldilocks field `𝔽_p` and its quintic extension
`Fp5 = 𝔽_p[X]/(X^5 - 3)`:

- **Coset scaling (`O(n)` in-place)**:
  * `cosetScale`: scales coefficient `a[i]` by `g^i` in one pass (`cur ← cur * g`).
- **Coset NTT / iNTT (`O(n log n)`)**:
  * `cosetNtt`: evaluates a polynomial on the multiplicative coset `g · H = { g · ω^j }`.
  * `cosetIntt`: exact inverse recovering coefficients from coset evaluations.
- **Reed-Solomon Low-Degree Extension (LDE)**:
  * `zeroPad`: pads coefficient array with `Goldilocks.zero` to `targetSize`.
  * `lowDegreeExtend`: pads to `2^(k + blowupLog)` and evaluates on the extended coset `g · H'`.
- **Even/odd polynomial split & degree-halving fold**:
  * `polyEven`, `polyOdd`, `polyFold`.
-/

set_option autoImplicit false

namespace IxMP.Field.CosetNtt

open IxMP.Field
open IxMP.Poly.StarkPoly

/-- Convenience alias for `Goldilocks.pow`. -/
abbrev powGL : Goldilocks → Nat → Goldilocks := Goldilocks.pow

/-! ## Coset Scaling (`O(n)` In-Place) -/

/-- Proof-indexed in-place loop multiplying `a[i]` by running power `cur = g^i`. -/
def cosetScaleLoop (g : Goldilocks) (a : Array Goldilocks) (n : Nat) (hsz : a.size = n) :
    Nat → Nat → Goldilocks → Array Goldilocks
  | 0, _, _ => a
  | rem + 1, i, cur =>
    if hi : i < n then
      have hi' : i < a.size := hsz ▸ hi
      let a' := a.set i (Goldilocks.mul (a[i]'hi') cur) hi'
      have hsz' : a'.size = n := by rw [Array.size_set, hsz]
      cosetScaleLoop g a' n hsz' rem (i + 1) (Goldilocks.mul cur g)
    else a

theorem cosetScaleLoop_size (g : Goldilocks) (n : Nat) :
    ∀ (rem i : Nat) (cur : Goldilocks) (a : Array Goldilocks) (hsz : a.size = n),
      (cosetScaleLoop g a n hsz rem i cur).size = n
  | 0, _, _, _, hsz => hsz
  | rem + 1, i, cur, a, hsz => by
    unfold cosetScaleLoop
    split
    · exact cosetScaleLoop_size g n rem (i + 1) _ _ _
    · exact hsz

/-- In-place coset scaling `a[i] ← a[i] · g^i` using a running power accumulator. -/
def cosetScale (g : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  cosetScaleLoop g a a.size rfl a.size 0 Goldilocks.one

theorem cosetScale_size (g : Goldilocks) (a : Array Goldilocks) :
    (cosetScale g a).size = a.size :=
  cosetScaleLoop_size g a.size a.size 0 Goldilocks.one a rfl

/-! ## Coset NTT & Coset iNTT (`O(n log n)`) -/

/-- Forward Coset-NTT evaluating polynomial `a` on the coset `g · H = { g · ω^j | j < 2^k }`. -/
def cosetNtt (k : Nat) (g ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    Array Goldilocks :=
  Ntt.nttCore k ω (cosetScale g a) (by rw [cosetScale_size, hsz])

theorem cosetNtt_size (k : Nat) (g ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    (cosetNtt k g ω a hsz).size = 2 ^ k := by
  unfold cosetNtt
  exact Ntt.nttCore_size k ω (cosetScale g a) _

/-- Inverse Coset-NTT recovering polynomial coefficients from evaluations on `g · H`. -/
def cosetIntt (k : Nat) (gInv ωInv invN : Goldilocks) (evals : Array Goldilocks)
    (hsz : evals.size = 2 ^ k) : Array Goldilocks :=
  cosetScale gInv (Ntt.scaleInPlace invN (Ntt.nttCore k ωInv evals hsz))

theorem cosetIntt_size (k : Nat) (gInv ωInv invN : Goldilocks) (evals : Array Goldilocks)
    (hsz : evals.size = 2 ^ k) :
    (cosetIntt k gInv ωInv invN evals hsz).size = 2 ^ k := by
  unfold cosetIntt
  rw [cosetScale_size, Ntt.scaleInPlace_size, Ntt.nttCore_size]

/-! ## Reed-Solomon Low-Degree Extension (LDE) -/

/-- Zero-pad coefficient array `a` to length `targetSize`. -/
def zeroPad (a : Array Goldilocks) (targetSize : Nat) : Array Goldilocks :=
  Array.ofFn (n := targetSize) fun i =>
    if h : i.val < a.size then a[i.val]'h else Goldilocks.zero

theorem zeroPad_size (a : Array Goldilocks) (targetSize : Nat) :
    (zeroPad a targetSize).size = targetSize := by
  unfold zeroPad
  exact Array.size_ofFn

theorem zeroPad_get (a : Array Goldilocks) (targetSize : Nat)
    (i : Nat) (hi : i < (zeroPad a targetSize).size) :
    (zeroPad a targetSize)[i]'hi =
      if h : i < a.size then a[i]'h else Goldilocks.zero := by
  unfold zeroPad at hi ⊢
  simp only [Array.getElem_ofFn]

/-- Rate-`2^(-blowupLog)` Reed-Solomon Low-Degree Extension: zero-pads `coeffs` (`size = 2^k`)
to `2^(k + blowupLog)` and evaluates on the extended coset `g · H'`. -/
def lowDegreeExtend (k blowupLog : Nat) (g ωExt : Goldilocks)
    (coeffs : Array Goldilocks) (_hsz : coeffs.size = 2 ^ k) : Array Goldilocks :=
  let padded := zeroPad coeffs (2 ^ (k + blowupLog))
  cosetNtt (k + blowupLog) g ωExt padded (zeroPad_size coeffs (2 ^ (k + blowupLog)))

theorem lowDegreeExtend_size (k blowupLog : Nat) (g ωExt : Goldilocks)
    (coeffs : Array Goldilocks) (hsz : coeffs.size = 2 ^ k) :
    (lowDegreeExtend k blowupLog g ωExt coeffs hsz).size = 2 ^ (k + blowupLog) := by
  unfold lowDegreeExtend
  exact cosetNtt_size (k + blowupLog) g ωExt _ _

/-! ## Polynomial Even/Odd Split & FRI Fold -/

/-- Even-indexed coefficients `[c_0, c_2, c_4, ...]`. -/
def polyEven : List Goldilocks → List Goldilocks
  | [] => []
  | [c0] => [c0]
  | c0 :: _ :: rest => c0 :: polyEven rest

/-- Odd-indexed coefficients `[c_1, c_3, c_5, ...]`. -/
def polyOdd : List Goldilocks → List Goldilocks
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => c1 :: polyOdd rest

/-- Degree-halving FRI polynomial fold `polyEven + α · polyOdd` over `Fp5`
(length `⌈n/2⌉ = (cs.length + 1) / 2`). -/
def polyFold (cs : List Goldilocks) (alpha : Fp5) : List Fp5 :=
  match cs with
  | [] => []
  | [c0] => [Fp5.ofBase c0]
  | c0 :: c1 :: rest =>
    Fp5.add (Fp5.ofBase c0) (Fp5.mul alpha (Fp5.ofBase c1)) :: polyFold rest alpha

theorem polyFold_length (cs : List Goldilocks) (alpha : Fp5) :
    (polyFold cs alpha).length = (cs.length + 1) / 2 := by
  match cs with
  | [] => rfl
  | [_] => simp [polyFold]
  | _ :: _ :: rest =>
    simp only [polyFold, List.length_cons]
    rw [polyFold_length rest alpha]
    omega

end IxMP.Field.CosetNtt

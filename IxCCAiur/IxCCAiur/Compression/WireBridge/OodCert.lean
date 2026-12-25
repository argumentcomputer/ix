import IxCCAiur.Compression.WireBridge.OodLogup

/-! # CertiFRI's lookup constraints in the field model (`WireBridge.OodCert`)

CertiFRI computes the lookup constraints on arrays of three extension elements, multiplied with
the structure constants of the basis (`coordMul` with `basisTable`). `aOf` reads such an array
as an element of `T3`; `coordMul` is then the product of `T3` (`aOf_coordMul`), a lookup
message is `∑_i γ^i * arg_i + β` (`aOf_lookupMessage`), and a group's constraint is
`(∏_j m_j) * diff - ∑_j c_j * ∏_{i ≠ j} m_i` (`aOf_groupConstraint`).

The lemmas take the degree `d` with `d = 3`, since CertiFRI's code passes
`ExtensionOps.degree`, which is `3` by definition and fixes the sizes of the arrays.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

/-- An array of three coordinates as a triple. -/
def aOf (a : Array GoldilocksExt3) : T3 := ⟨tm (a.getD 0 0), tm (a.getD 1 0), tm (a.getD 2 0)⟩

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : i < n <;> simp [h]

theorem aOf_ofFn {d : Nat} (hd : d = 3) (f : Fin d → GoldilocksExt3) :
    aOf (Array.ofFn f) = ⟨tm (f ⟨0, by omega⟩), tm (f ⟨1, by omega⟩), tm (f ⟨2, by omega⟩)⟩ := by
  subst hd
  simp only [aOf, getD_ofFn]
  rfl

theorem aOf_coordOne {d : Nat} (hd : d = 3) : aOf (coordOne (EF := GoldilocksExt3) d) = 1 := by
  unfold coordOne
  rw [aOf_ofFn hd]
  refine T3.ext ?_ ?_ ?_ <;> simp [tm_zero, tm_one]

/-! ## The structure constants -/

/-- The powers `1, X, X²` of the basis, in the model. -/
def xp (i : Nat) : Fp3Model := if i = 0 then 1 else if i = 1 then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩

/-- Coordinate `k` of an element of the model. -/
def coordOf (p : Fp3Model) (k : Nat) : GoldilocksField :=
  if k = 0 then p.c0 else if k = 1 then p.c1 else p.c2

theorem tm_basisElem (i : Nat) (hi : i < 3) :
    tm (basisElem Goldilocks (EF := GoldilocksExt3) i) = xp i := by
  have z : Goldilocks.toZMod Goldilocks.zero = 0 := Goldilocks.toZMod_zero
  have o : Goldilocks.toZMod Goldilocks.one = 1 := Goldilocks.toZMod_one
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show basisElem Goldilocks (EF := GoldilocksExt3) 0 =
      ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩ by decide]
    ext <;> simp [GoldilocksExt3.toModel, xp, z, o]
  · rw [show basisElem Goldilocks (EF := GoldilocksExt3) 1 =
      ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩ by decide]
    ext <;> simp [GoldilocksExt3.toModel, xp, z, o]
  · rw [show basisElem Goldilocks (EF := GoldilocksExt3) 2 =
      ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩ by decide]
    ext <;> simp [GoldilocksExt3.toModel, xp, z, o]

theorem tm_embed_toBasis (p : GoldilocksExt3) (k : Nat) (hk : k < 3) :
    tm (ExtensionOps.embed (F := Goldilocks)
        ((ExtensionOps.toBasis (F := Goldilocks) p).getD k 0) : GoldilocksExt3) =
      Fp3Model.embed (coordOf (tm p) k) := by
  rw [tm_embed]
  show Fp3Model.embed (Goldilocks.toZMod (#[p.c0, p.c1, p.c2].getD k 0)) = _
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl

theorem tm_basisTable (t : Nat) :
    tm ((basisTable Goldilocks (EF := GoldilocksExt3)).getD t 0) =
      if t < 27 then Fp3Model.embed (coordOf (xp (t / 9) * xp (t / 3 % 3)) (t % 3)) else 0 := by
  unfold basisTable
  rw [getD_ofFn]
  by_cases ht : t < 27
  · have ht' : t < ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) *
        ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) *
        ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) := ht
    simp only [↓reduceDIte, ht, ↓reduceIte, deg3]
    rw [tm_embed_toBasis _ _ (Nat.mod_lt _ (by decide)), tm_mul,
      tm_basisElem _ (by omega), tm_basisElem _ (Nat.mod_lt _ (by decide))]
  · have ht' : ¬ t < ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) *
        ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) *
        ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) := ht
    simp only [ht', ↓reduceDIte, ht, ↓reduceIte, tm_zero]

theorem embed_zero : Fp3Model.embed 0 = 0 := by ext <;> simp
theorem embed_one : Fp3Model.embed 1 = 1 := by ext <;> simp

theorem tm_sumRange_three (f : Nat → GoldilocksExt3) :
    tm (sumRange 3 f) = tm (f 0) + tm (f 1) + tm (f 2) := by
  show tm (0 + f 0 + f 1 + f 2) = _
  simp only [tm_add, tm_zero, zero_add]

theorem aOf_coordMul {d : Nat} (hd : d = 3) (a b : Array GoldilocksExt3) :
    aOf (coordMul d (basisTable Goldilocks (EF := GoldilocksExt3)) a b) = aOf a * aOf b := by
  subst hd
  unfold coordMul
  rw [aOf_ofFn rfl]
  simp only [tm_sumRange_three, tm_mul, tm_basisTable]
  norm_num [xp, coordOf, embed_zero, embed_one]
  refine T3.ext ?_ ?_ ?_ <;> simp [aOf] <;> ring

/-! ## Messages -/

theorem aOf_add {d : Nat} (hd : d = 3) (x y : Array GoldilocksExt3) :
    aOf (Array.ofFn (n := d) fun k => x.getD k.val 0 + y.getD k.val 0) = aOf x + aOf y := by
  rw [aOf_ofFn hd]
  refine T3.ext ?_ ?_ ?_ <;> simp [aOf, tm_add]

theorem aOf_zeros {d : Nat} (hd : d = 3) :
    aOf (Array.ofFn (n := d) fun _ => (0 : GoldilocksExt3)) = 0 := by
  rw [aOf_ofFn hd]
  refine T3.ext ?_ ?_ ?_ <;> simp [tm_zero]

/-- One step of CertiFRI's fingerprint: times `γ`, plus an argument in the first coordinate. -/
theorem aOf_fpStep {d : Nat} (hd : d = 3) (gamma acc : Array GoldilocksExt3)
    (x : GoldilocksExt3) :
    aOf (Array.ofFn (n := d) fun k =>
        if k.val = 0 then (coordMul d (basisTable Goldilocks) acc gamma).getD 0 0 + x
        else (coordMul d (basisTable Goldilocks) acc gamma).getD k.val 0) =
      aOf acc * aOf gamma + T3.sc (tm x) := by
  rw [aOf_ofFn hd]
  have hm := aOf_coordMul hd acc gamma
  have h0 := congrArg T3.y0 hm
  have h1 := congrArg T3.y1 hm
  have h2 := congrArg T3.y2 hm
  simp only [aOf] at h0 h1 h2
  refine T3.ext ?_ ?_ ?_
  · show tm ((coordMul d (basisTable Goldilocks) acc gamma).getD 0 0 + x) = _
    rw [tm_add, h0]; rfl
  · show tm ((coordMul d (basisTable Goldilocks) acc gamma).getD 1 0) = _
    rw [h1]; simp [aOf]
  · show tm ((coordMul d (basisTable Goldilocks) acc gamma).getD 2 0) = _
    rw [h2]; simp [aOf]

/-- **A lookup message**: `∑_i γ^i * arg_i + β`, by Horner's rule from the last argument. -/
theorem aOf_lookupMessage {d : Nat} (hd : d = 3) (beta gamma buf : Array GoldilocksExt3)
    (L : Lookup) :
    aOf (lookupMessage d (basisTable Goldilocks) beta gamma buf L) =
      L.args.toList.foldr (fun arg acc => acc * aOf gamma + T3.sc (tm (buf.getD arg 0))) 0 +
        aOf beta := by
  unfold lookupMessage
  simp only []
  rw [aOf_add hd]
  congr 1
  rw [← Array.foldr_toList]
  induction L.args.toList with
  | nil => exact aOf_zeros hd
  | cons a l ih => rw [List.foldr_cons, List.foldr_cons, aOf_fpStep hd, ih]

/-! ## Groups -/

theorem aOf_scaleSub {d : Nat} (hd : d = 3) (acc others : Array GoldilocksExt3)
    (c : GoldilocksExt3) :
    aOf (Array.ofFn (n := d) fun k => acc.getD k.val 0 - others.getD k.val 0 * c) =
      aOf acc - T3.sc (tm c) * aOf others := by
  rw [aOf_ofFn hd, T3.sc_mul]
  refine T3.ext ?_ ?_ ?_ <;> simp [aOf, tm_sub, tm_mul, mul_comm]

theorem foldl_aOf_mul {d : Nat} (hd : d = 3) (ms : List (Array GoldilocksExt3)) :
    ∀ init : Array GoldilocksExt3,
      aOf (ms.foldl (coordMul d (basisTable Goldilocks)) init) =
        ms.foldl (fun p m => p * aOf m) (aOf init) := by
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih => intro init; rw [List.foldl_cons, List.foldl_cons, ih, aOf_coordMul hd]

theorem list_foldl_mul_range {R : Type} [CommRing R] (φ : Array GoldilocksExt3 → R)
    (ms : Array (Array GoldilocksExt3)) (a : R) :
    ms.toList.foldl (fun p m => p * φ m) a =
      a * ∏ i ∈ Finset.range ms.size, φ (ms.getD i #[]) := by
  rw [← foldl_range_mul]
  have : ∀ (l : List (Array GoldilocksExt3)) (a : R),
      l.foldl (fun p m => p * φ m) a =
        (List.range l.length).foldl (fun p i => p * φ (l.getD i #[])) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons m l ih =>
      intro a
      rw [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
        List.foldl_map]
      simp
  rw [this, Array.length_toList]
  congr 1
  funext p i
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem foldl_size3 {β : Type} (f : Array GoldilocksExt3 → β → Array GoldilocksExt3)
    (hf : ∀ a b, (f a b).size = 3) :
    ∀ (l : List β) (init : Array GoldilocksExt3), init.size = 3 → (l.foldl f init).size = 3
  | [], _, h => h
  | b :: l, init, _ => foldl_size3 f hf l (f init b) (hf init b)

/-- **A group's constraint**: the product of the messages times the step, minus every
multiplicity times the product of the other messages. -/
theorem aOf_groupConstraint {d : Nat} (hd : d = 3) (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    aOf (groupConstraint d (basisTable Goldilocks) msgs mults diff) =
      (∏ i ∈ Finset.range msgs.size, aOf (msgs.getD i #[])) * aOf diff -
        ∑ j ∈ Finset.range msgs.size,
          T3.sc (tm (mults.getD j 0)) * prodExcept (fun i => aOf (msgs.getD i #[])) msgs.size j := by
  unfold groupConstraint
  simp only []
  rw [← List.foldl_hom aOf (g₂ := fun (acc : T3) j =>
      acc - T3.sc (tm (mults.getD j 0)) * prodExcept (fun i => aOf (msgs.getD i #[])) msgs.size j)]
  · rw [aOf_coordMul hd, ← Array.foldl_toList, foldl_aOf_mul hd, aOf_coordOne hd,
      list_foldl_mul_range, one_mul]
    have := foldl_range_add (R := T3)
      (fun j => -(T3.sc (tm (mults.getD j 0)) *
        prodExcept (fun i => aOf (msgs.getD i #[])) msgs.size j)) msgs.size
    simp only [← sub_eq_add_neg] at this
    rw [this, Finset.sum_neg_distrib, sub_eq_add_neg]
  · intro acc j
    rw [aOf_scaleSub hd]
    congr 2
    rw [← List.foldl_hom aOf (g₂ := fun (p : T3) i =>
        p * (if i = j then 1 else aOf (msgs.getD i #[])))]
    · rw [aOf_coordOne hd, foldl_range_mul, one_mul]
      rfl
    · intro p i
      by_cases h : i = j
      · simp [h]
      · simp [h, aOf_coordMul hd]

theorem groupConstraint_size {d : Nat} (hd : d = 3) (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    (groupConstraint d (basisTable Goldilocks) msgs mults diff).size = 3 := by
  subst hd
  unfold groupConstraint
  refine foldl_size3 _ (fun _ _ => by simp only [Array.size_ofFn]) _ _ ?_
  simp only [coordMul, Array.size_ofFn]

/-- An array of three values folded with `α`. -/
theorem tm_foldl_three (A : Array GoldilocksExt3) (hA : A.size = 3) (alpha a : GoldilocksExt3) :
    tm (A.foldl (fun folded v => folded * alpha + v) a) = emit3 (tm alpha) (tm a) (aOf A) := by
  rw [← Array.foldl_toList]
  have hl : A.toList = [A.getD 0 0, A.getD 1 0, A.getD 2 0] := by
    apply List.ext_getElem
    · simp [hA]
    · intro i h1 _
      simp only [Array.length_toList, hA] at h1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [Array.getD_eq_getD_getElem?, hA]
  rw [hl]
  simp [emit3, aOf, tm_add, tm_mul]

/-- Folding the concatenation of arrays produced group by group. -/
theorem foldl_concat (G : Nat → Array GoldilocksExt3) (f : GoldilocksExt3 → GoldilocksExt3 → GoldilocksExt3) :
    ∀ (l : List Nat) (out : Array GoldilocksExt3) (a : GoldilocksExt3),
      (l.foldl (fun out g => out ++ G g) out).foldl f a =
        l.foldl (fun a g => (G g).foldl f a) (out.foldl f a)
  | [], _, _ => rfl
  | g :: l, out, a => by
    rw [List.foldl_cons, List.foldl_cons, foldl_concat G f l (out ++ G g) a, Array.foldl_append]

end WireBridge

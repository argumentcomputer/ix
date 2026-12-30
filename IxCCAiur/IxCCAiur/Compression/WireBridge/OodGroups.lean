import IxCCAiur.Compression.WireBridge.OodCert

/-! # CertiFRI's lookup constraints, group by group (`WireBridge.OodGroups`)

`logupConstraintValues` concatenates, group after group, the three coordinates of each group's
constraint (`certGroup`); `logupConstraintValues_eq_groups` states it so. Each group's
coordinates are, as a triple, `groupVal` (`WireBridge.OodLogup`) for CertiFRI's messages,
multiplicities, column triples and wrapped triple (`aOf_certGroup`), so folding the lookup
constraint values with `α` is folding the groups' triples (`logupConstraintValues_fold`).
With `runFromF_groups` this is the mirror's computation once the two sides' messages,
multiplicities and triples agree.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

section Cert

variable (lookups : Array Lookup) (buf stage2 stage2Next publics deltaScaled : Array GoldilocksExt3)
  (isLastRow : GoldilocksExt3)

/-- CertiFRI's message of lookup `i`, as a triple. -/
def certM (i : Nat) : T3 :=
  aOf (lookupMessage 3 (basisTable Goldilocks) (publics.extract 0 3) (publics.extract 3 6) buf
    (lookups.getD i default))

/-- CertiFRI's multiplicity of lookup `i`, as a triple. -/
def certC (i : Nat) : T3 := T3.sc (tm (buf.getD (lookups.getD i default).multiplicity 0))

/-- CertiFRI's column triple of group `g`. -/
def certS (g : Nat) : T3 :=
  ⟨tm (stage2.getD (g * 3) 0), tm (stage2.getD (g * 3 + 1) 0), tm (stage2.getD (g * 3 + 2) 0)⟩

/-- CertiFRI's wrapped triple: the next row's first triple plus the last-row term. -/
def certW : T3 :=
  ⟨tm (stage2Next.getD 0 0 + isLastRow * deltaScaled.getD 0 0),
    tm (stage2Next.getD 1 0 + isLastRow * deltaScaled.getD 1 0),
    tm (stage2Next.getD 2 0 + isLastRow * deltaScaled.getD 2 0)⟩

/-- The lookups of group `g`, `size` at a time. -/
def certChunk (size g : Nat) : Array Lookup := lookups.extract (g * size) ((g + 1) * size)

/-- CertiFRI's step of group `g` of `G`, in coordinates: the next group's column triple, or for
the last group the wrapped triple, minus the group's own. -/
def certDiff (G g : Nat) : Array GoldilocksExt3 :=
  Array.ofFn (n := 3) fun j =>
    (if g + 1 < G then stage2.getD ((g + 1) * 3 + j.val) 0
      else (Array.ofFn (n := 3) fun k =>
        stage2Next.getD k.val 0 + isLastRow * deltaScaled.getD k.val 0).getD j.val 0)
      - stage2.getD (g * 3 + j.val) 0

/-- The coordinates of the constraint of group `g` of `G`, `size` lookups at a time. -/
def certGroup (size G g : Nat) : Array GoldilocksExt3 :=
  groupConstraint 3 (basisTable Goldilocks)
    ((certChunk lookups size g).map
      (lookupMessage 3 (basisTable Goldilocks) (publics.extract 0 3) (publics.extract 3 6) buf))
    ((certChunk lookups size g).map fun lookup => buf.getD lookup.multiplicity 0)
    (certDiff stage2 stage2Next deltaScaled isLastRow G g)

end Cert

/-- `logupConstraintValues` is the concatenation of the groups' coordinates. -/
theorem logupConstraintValues_eq_groups (lookups : Array Lookup)
    (buf stage2 stage2Next publics deltaScaled : Array GoldilocksExt3) (isLastRow : GoldilocksExt3)
    (k : Nat) :
    logupConstraintValues Goldilocks lookups buf stage2 stage2Next publics deltaScaled isLastRow k =
      (List.range (lookupGroups lookups.size k)).foldl
        (fun out g => out ++ certGroup lookups buf stage2 stage2Next publics deltaScaled isLastRow
          (max k 1) (lookupGroups lookups.size k) g) #[] := rfl

theorem certChunk_size (lookups : Array Lookup) (k g : Nat) :
    (certChunk lookups k g).size = groupSize lookups.size k g := by
  unfold certChunk groupSize
  rw [Array.size_extract, Nat.succ_mul]
  omega

theorem getD_map_certChunk {β : Type} (lookups : Array Lookup) (k g : Nat) (f : Lookup → β)
    (d : β) {i : Nat} (hi : i < (certChunk lookups k g).size) :
    ((certChunk lookups k g).map f).getD i d = f (lookups.getD (g * k + i) default) := by
  have h1 : i < ((certChunk lookups k g).map f).size := by simpa using hi
  have h2 : g * k + i < lookups.size := by
    unfold certChunk at hi; rw [Array.size_extract] at hi; omega
  unfold certChunk at h1 ⊢
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some,
    Array.getElem_map, Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h2, Option.getD_some]

/-- The number of groups: `g + 1` groups fit exactly when lookup `(g + 1) * k` exists. -/
theorem succ_lt_lookupGroups {n k : Nat} (hk : 1 ≤ k) (g : Nat) :
    g + 1 < lookupGroups n k ↔ (g + 1) * k < n := by
  unfold lookupGroups
  rw [show max k 1 = k by omega, show n + (k - 1) = n + k - 1 by omega]
  have hdiv : ∀ x : Nat, x < (n + k - 1) / k ↔ x * k < n := by
    intro x
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]
    omega
  constructor
  · intro h
    have : g + 1 < (n + k - 1) / k := by
      rcases Nat.lt_or_ge ((n + k - 1) / k) 1 with h1 | h1
      · rw [Nat.max_eq_right (by omega)] at h; omega
      · rw [Nat.max_eq_left h1] at h; exact h
    exact (hdiv _).mp this
  · intro h
    have := (hdiv _).mpr h
    omega

theorem lookupGroups_of_pos {n k : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    lookupGroups n k = (n + k - 1) / k := by
  unfold lookupGroups
  rw [show max k 1 = k by omega, show n + (k - 1) = n + k - 1 by omega]
  have : 1 ≤ (n + k - 1) / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  omega

theorem lookupGroups_zero {k : Nat} (hk : 1 ≤ k) : lookupGroups 0 k = 1 := by
  unfold lookupGroups
  rw [show max k 1 = k by omega, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  rfl

/-- The step of group `g` as a triple. -/
theorem aOf_certDiff (stage2 stage2Next deltaScaled : Array GoldilocksExt3)
    (isLastRow : GoldilocksExt3) (G g : Nat) :
    aOf (certDiff stage2 stage2Next deltaScaled isLastRow G g) =
      (if g + 1 < G then certS stage2 (g + 1) else certW stage2Next deltaScaled isLastRow) -
        certS stage2 g := by
  unfold certDiff
  rw [aOf_ofFn rfl]
  by_cases h : g + 1 < G
  · simp only [h, ↓reduceIte]
    refine T3.ext ?_ ?_ ?_ <;> simp only [certS, T3.sub_y0, T3.sub_y1, T3.sub_y2, tm_sub,
      Nat.add_zero]
  · simp only [h, ↓reduceIte, getD_ofFn]
    refine T3.ext ?_ ?_ ?_ <;> simp only [certS, certW, T3.sub_y0, T3.sub_y1, T3.sub_y2, tm_sub,
      Nat.add_zero, show (0 : Nat) < 3 from by decide, show (1 : Nat) < 3 from by decide,
      show (2 : Nat) < 3 from by decide, ↓reduceDIte]

theorem prodExcept_congr {R : Type} [CommRing R] {f f' : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = f' i) (j : Nat) : prodExcept f n j = prodExcept f' n j := by
  unfold prodExcept
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

/-- **One group**: CertiFRI's coordinates of group `g` are `groupVal` of CertiFRI's messages,
multiplicities, column triples and wrapped triple. -/
theorem aOf_certGroup {lookups : Array Lookup}
    {buf stage2 stage2Next publics deltaScaled : Array GoldilocksExt3} {isLastRow : GoldilocksExt3}
    {k : Nat} (hk : 1 ≤ k) (g : Nat) :
    aOf (certGroup lookups buf stage2 stage2Next publics deltaScaled isLastRow k
        (lookupGroups lookups.size k) g) =
      groupVal lookups.size k (certM lookups buf publics) (certC lookups buf) (certS stage2)
        (certW stage2Next deltaScaled isLastRow) g := by
  unfold certGroup
  rw [aOf_groupConstraint rfl, aOf_certDiff, Array.size_map, certChunk_size]
  unfold groupVal
  rw [incr_eq]
  have hM : ∀ i, i < groupSize lookups.size k g →
      aOf (((certChunk lookups k g).map (lookupMessage 3 (basisTable Goldilocks)
        (publics.extract 0 3) (publics.extract 3 6) buf)).getD i #[]) =
        certM lookups buf publics (g * k + i) := fun i hi => by
    rw [getD_map_certChunk _ _ _ _ _ (by rw [certChunk_size]; exact hi)]
    rfl
  have hC : ∀ j, j < groupSize lookups.size k g →
      T3.sc (tm (((certChunk lookups k g).map fun lookup => buf.getD lookup.multiplicity 0).getD
        j 0)) = certC lookups buf (g * k + j) := fun j hj => by
    rw [getD_map_certChunk _ _ _ _ _ (by rw [certChunk_size]; exact hj)]
    rfl
  have hD : (if g + 1 < lookupGroups lookups.size k then certS stage2 (g + 1)
      else certW stage2Next deltaScaled isLastRow) =
      (if (g + 1) * k < lookups.size then certS stage2 (g + 1)
        else certW stage2Next deltaScaled isLastRow) := by
    rw [if_congr (succ_lt_lookupGroups hk g) rfl rfl]
  rw [hD, Finset.prod_congr rfl (fun i hi => hM i (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun j hj => by
      rw [hC j (Finset.mem_range.mp hj), prodExcept_congr hM j])]

theorem certGroup_size (lookups : Array Lookup)
    (buf stage2 stage2Next publics deltaScaled : Array GoldilocksExt3) (isLastRow : GoldilocksExt3)
    (size G g : Nat) :
    (certGroup lookups buf stage2 stage2Next publics deltaScaled isLastRow size G g).size = 3 :=
  groupConstraint_size rfl _ _ _

/-- **CertiFRI's lookup constraints, folded with `α`**: folding, group after group, the three
coordinates of `groupVal` of each group, for groups of `k ≥ 1` lookups. -/
theorem logupConstraintValues_fold {lookups : Array Lookup}
    {buf stage2 stage2Next publics deltaScaled : Array GoldilocksExt3} {isLastRow : GoldilocksExt3}
    {k : Nat} (hk : 1 ≤ k) (alpha a : GoldilocksExt3) :
    tm ((logupConstraintValues Goldilocks lookups buf stage2 stage2Next publics deltaScaled
        isLastRow k).foldl (fun folded v => folded * alpha + v) a) =
      (List.range (lookupGroups lookups.size k)).foldl
        (fun a g => emit3 (tm alpha) a
          (groupVal lookups.size k (certM lookups buf publics) (certC lookups buf)
            (certS stage2) (certW stage2Next deltaScaled isLastRow) g)) (tm a) := by
  rw [logupConstraintValues_eq_groups, show max k 1 = k by omega, foldl_concat,
    Array.foldl_empty]
  refine (List.foldl_hom tm fun x g => ?_).symm
  rw [tm_foldl_three _ (certGroup_size _ _ _ _ _ _ _ _ _ _), aOf_certGroup hk]

end WireBridge

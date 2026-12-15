import IxMP.Field.Ntt

/-!
# Soundness Proofs for Goldilocks Radix-2 NTT (`IxMP.Field.NttProof`)

Formal correctness proofs for the proof-indexed in-place radix-2 NTT in `IxMP.Field.Ntt`:
- `nttInPlace_canonical`, `nttInPlace_eq_dft`: in-place butterfly NTT equals reference `dft`.
- `inttInPlace_nttInPlace`: exact round-trip `inttInPlace (nttInPlace a) = a.map canonicalize`.
- `dft_pointwise_mul`, `cyclicConv_ntt`: convolution theorem in DFT/NTT domains.
-/

set_option autoImplicit false

namespace IxMP.Field.Ntt

open Goldilocks

private theorem mod_add_mul_congr {a1 a2 b1 b2 e1 e2 w p : Nat}
    (ha : a1 = a2) (hb : b1 = b2) (he : e1 = e2) :
    (a1 + b1 * w ^ e1) % p = (a2 + b2 * w ^ e2) % p := by
  subst ha; subst hb; subst he; rfl

private theorem mod_sub_mul_congr {a1 a2 b1 b2 e1 e2 w p : Nat}
    (ha : a1 = a2) (hb : b1 = b2) (he : e1 = e2) :
    (a1 + p - (b1 * w ^ e1) % p) % p = (a2 + p - (b2 * w ^ e2) % p) % p := by
  subst ha; subst hb; subst he; rfl

private theorem mul_mod_strip_mid (a x y p : Nat) :
    a * (x % p) * y % p = a * (x * y) % p := by
  rw [Nat.mul_assoc, Nat.mul_mod a, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-! ## Section 5: Formal Correctness Proofs (`nttInPlace_eq_dft`, `inttInPlace_nttInPlace`) -/

private theorem butterflyInner_zero (a : Array Goldilocks) (n : Nat) (hsz : a.size = n)
    (base half : Nat) (hblk : base + 2 * half ≤ n) (wStep : Goldilocks) (j : Nat)
    (w : Goldilocks) :
    butterflyInner a n hsz base half hblk wStep 0 j w = a := rfl

private theorem butterflyInner_spec (n base half : Nat) (hblk : base + 2 * half ≤ n)
    (wStep : Goldilocks) :
    ∀ (rem j : Nat) (w : Goldilocks) (a : Array Goldilocks) (hsz : a.size = n),
      j + rem = half →
      w.toNat = wStep.toNat ^ j % modulus →
      ∀ (idx : Nat) (hidx : idx < n),
        if hA : base + j ≤ idx ∧ idx < base + half then
          let t := idx - base
          have hu : base + t < a.size := by omega
          have hv : base + t + half < a.size := by omega
          ((butterflyInner a n hsz base half hblk wStep rem j w)[idx]'(by
              rw [butterflyInner_size]; exact hidx)).Canonical ∧
          ((butterflyInner a n hsz base half hblk wStep rem j w)[idx]'(by
              rw [butterflyInner_size]; exact hidx)).toNat =
            ((a[base + t]'hu).toNat + (a[base + t + half]'hv).toNat * (wStep.toNat ^ t)) % modulus
        else if hB : base + half + j ≤ idx ∧ idx < base + 2 * half then
          let t := idx - (base + half)
          have hu : base + t < a.size := by omega
          have hv : base + t + half < a.size := by omega
          ((butterflyInner a n hsz base half hblk wStep rem j w)[idx]'(by
              rw [butterflyInner_size]; exact hidx)).Canonical ∧
          ((butterflyInner a n hsz base half hblk wStep rem j w)[idx]'(by
              rw [butterflyInner_size]; exact hidx)).toNat =
            ((a[base + t]'hu).toNat + modulus -
              ((a[base + t + half]'hv).toNat * (wStep.toNat ^ t)) % modulus) % modulus
        else
          (butterflyInner a n hsz base half hblk wStep rem j w)[idx]'(by
              rw [butterflyInner_size]; exact hidx) =
            a[idx]'(hsz ▸ hidx)
  | 0, j, w, a, hsz, hsum, _, idx, hidx => by
    have h1 : ¬ (base + j ≤ idx ∧ idx < base + half) := by omega
    have h2 : ¬ (base + half + j ≤ idx ∧ idx < base + 2 * half) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]
    exact arr_get_congr_coll (butterflyInner_zero a n hsz base half hblk wStep j w) _
  | rem + 1, j, w, a, hsz, hsum, hw, idx, hidx => by
    have hj : j < half := by omega
    have hu0 : base + j < a.size := by omega
    have hv0 : base + j + half < a.size := by omega
    obtain ⟨x, hx⟩ : ∃ v, v = a[base + j]'hu0 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ v, v = Goldilocks.mul (a[base + j + half]'hv0) w := ⟨_, rfl⟩
    obtain ⟨a1, ha1⟩ : ∃ v, v = a.set (base + j) (Goldilocks.add x y) hu0 := ⟨_, rfl⟩
    have hv1 : base + j + half < a1.size := by rw [ha1, Array.size_set]; exact hv0
    obtain ⟨a2, ha2⟩ : ∃ v, v = a1.set (base + j + half) (Goldilocks.sub x y) hv1 := ⟨_, rfl⟩
    obtain ⟨wNext, hwNextEq⟩ : ∃ v, v = Goldilocks.mul w wStep := ⟨_, rfl⟩
    have hsz2 : a2.size = n := by rw [ha2, Array.size_set, ha1, Array.size_set, hsz]
    have hstep : butterflyInner a n hsz base half hblk wStep (rem + 1) j w =
        butterflyInner a2 n hsz2 base half hblk wStep rem (j + 1) wNext := by
      conv => lhs; unfold butterflyInner
      simp only [hj, ↓reduceDIte]
      subst hwNextEq; subst ha2; subst ha1; subst hx; subst hy; rfl
    have ha2_u : a2[base + j]'(hsz2 ▸ (by omega)) = Goldilocks.add x y := by
      rw [arr_get_congr_coll ha2, arr_get_set_ne (by omega), arr_get_congr_coll ha1,
        arr_get_set_self]
    have ha2_v : a2[base + j + half]'(hsz2 ▸ (by omega)) = Goldilocks.sub x y := by
      rw [arr_get_congr_coll ha2, arr_get_set_self]
    have ha2_ne : ∀ (p : Nat) (hp : p < n), p ≠ base + j → p ≠ base + j + half →
        a2[p]'(hsz2 ▸ hp) = a[p]'(hsz ▸ hp) := fun p hp hne1 hne2 => by
      rw [arr_get_congr_coll ha2, arr_get_set_ne (Ne.symm hne2), arr_get_congr_coll ha1,
        arr_get_set_ne (Ne.symm hne1)]
    have hwNext : wNext.toNat = wStep.toNat ^ (j + 1) % modulus := by
      rw [hwNextEq, Goldilocks.toNat_mul, hw, Nat.mod_mul_mod, ← Nat.pow_succ]
    have ih := butterflyInner_spec n base half hblk wStep rem (j + 1) wNext
      a2 hsz2 (by omega) hwNext idx hidx
    by_cases hA : base + j ≤ idx ∧ idx < base + half
    · rw [dite_eq_left hA]
      rw [arr_get_congr_coll hstep]
      by_cases hAj : idx = base + j
      · subst hAj
        have hnot1 : ¬ (base + (j + 1) ≤ base + j ∧ base + j < base + half) := by omega
        have hnot2 : ¬ (base + half + (j + 1) ≤ base + j ∧ base + j < base + 2 * half) := by omega
        rw [dite_eq_right hnot1, dite_eq_right hnot2] at ih
        rw [ih, ha2_u]
        refine ⟨canonical_add _ _, ?_⟩
        rw [Goldilocks.toNat_add, hx, hy, Goldilocks.toNat_mul, hw, Nat.mul_mod_mod,
          Nat.add_mod_mod]
        exact mod_add_mul_congr
          (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
          (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
          (by omega)
      · have hA' : base + (j + 1) ≤ idx ∧ idx < base + half := by omega
        rw [dite_eq_left hA'] at ih
        obtain ⟨hcan, hto⟩ := ih
        have h1 := ha2_ne (base + (idx - base)) (by omega) (by omega) (by omega)
        have h2 := ha2_ne (base + (idx - base) + half) (by omega) (by omega) (by omega)
        refine ⟨hcan, ?_⟩
        rw [hto, h1, h2]
    · rw [dite_eq_right hA]
      by_cases hB : base + half + j ≤ idx ∧ idx < base + 2 * half
      · rw [dite_eq_left hB]
        rw [arr_get_congr_coll hstep]
        by_cases hBj : idx = base + half + j
        · subst hBj
          have hnot1 : ¬ (base + (j + 1) ≤ base + half + j ∧ base + half + j < base + half) := by
            omega
          have hnot2 : ¬ (base + half + (j + 1) ≤ base + half + j ∧
              base + half + j < base + 2 * half) := by omega
          rw [dite_eq_right hnot1, dite_eq_right hnot2] at ih
          rw [ih,
            arr_get_congr_idx (show base + half + j = base + j + half by omega),
            ha2_v]
          refine ⟨canonical_sub _ _, ?_⟩
          rw [Goldilocks.toNat_sub, hx, hy, Goldilocks.toNat_mul, hw, Nat.mul_mod_mod]
          exact mod_sub_mul_congr
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            (by omega)
        · have hnot1 : ¬ (base + (j + 1) ≤ idx ∧ idx < base + half) := by omega
          have hB' : base + half + (j + 1) ≤ idx ∧ idx < base + 2 * half := by omega
          rw [dite_eq_right hnot1, dite_eq_left hB'] at ih
          obtain ⟨hcan, hto⟩ := ih
          have h1 := ha2_ne (base + (idx - (base + half))) (by omega) (by omega) (by omega)
          have h2 := ha2_ne (base + (idx - (base + half)) + half) (by omega) (by omega) (by omega)
          refine ⟨hcan, ?_⟩
          rw [hto, h1, h2]
      · rw [dite_eq_right hB]
        rw [arr_get_congr_coll hstep]
        have hnot1 : ¬ (base + (j + 1) ≤ idx ∧ idx < base + half) := by omega
        have hnot2 : ¬ (base + half + (j + 1) ≤ idx ∧ idx < base + 2 * half) := by omega
        rw [dite_eq_right hnot1, dite_eq_right hnot2] at ih
        rw [ih, ha2_ne idx hidx (by omega) (by omega)]

private theorem blk_bound {base rem half n idx : Nat}
    (hsum : base + rem * (2 * half) = n) (hidx : idx < n) (hge : base ≤ idx) :
    (idx - base) % (2 * half) ≤ idx - base ∧
    idx - (idx - base) % (2 * half) + 2 * half ≤ n := by
  have hmodLe : (idx - base) % (2 * half) ≤ idx - base := Nat.mod_le _ _
  refine ⟨hmodLe, ?_⟩
  have h2hPos : 0 < 2 * half := by
    cases half with
    | zero => simp at hsum; omega
    | succ _ => omega
  have hltMul : idx - base < rem * (2 * half) := by omega
  have hqLt : (idx - base) / (2 * half) < rem := by
    rw [Nat.mul_comm] at hltMul
    exact Nat.div_lt_of_lt_mul hltMul
  have hqLe : ((idx - base) / (2 * half) + 1) * (2 * half) ≤ rem * (2 * half) :=
    Nat.mul_le_mul_right (2 * half) hqLt
  have hdiv := Nat.div_add_mod (idx - base) (2 * half)
  rw [Nat.mul_comm (2 * half)] at hdiv
  rw [Nat.add_mul, Nat.one_mul] at hqLe
  omega

private theorem butterflyBlocks_zero (a : Array Goldilocks) (n : Nat) (hsz : a.size = n)
    (half : Nat) (wStep : Goldilocks) (base : Nat) :
    butterflyBlocks a n hsz half wStep 0 base = a := rfl

private theorem butterflyBlocks_spec (n half : Nat) (wStep : Goldilocks) :
    ∀ (rem base : Nat) (a : Array Goldilocks) (hsz : a.size = n)
      (hsum : base + rem * (2 * half) = n) (idx : Nat) (hidx : idx < n),
        if hge : base ≤ idx then
          let off := (idx - base) % (2 * half)
          let blk := idx - off
          if hlow : off < half then
            have hbb := blk_bound hsum hidx hge
            have hu : blk + off < a.size := by omega
            have hv : blk + off + half < a.size := by omega
            ((butterflyBlocks a n hsz half wStep rem base)[idx]'(by
                rw [butterflyBlocks_size]; exact hidx)).Canonical ∧
            ((butterflyBlocks a n hsz half wStep rem base)[idx]'(by
                rw [butterflyBlocks_size]; exact hidx)).toNat =
              ((a[blk + off]'hu).toNat +
                (a[blk + off + half]'hv).toNat * (wStep.toNat ^ off)) % modulus
          else
            have hbb := blk_bound hsum hidx hge
            let t := off - half
            have h2h : 0 < 2 * half := by
              cases half with
              | zero => simp at hsum; omega
              | succ _ => omega
            have hoffLt : off < 2 * half := Nat.mod_lt _ h2h
            have hu : blk + t < a.size := by omega
            have hv : blk + t + half < a.size := by omega
            ((butterflyBlocks a n hsz half wStep rem base)[idx]'(by
                rw [butterflyBlocks_size]; exact hidx)).Canonical ∧
            ((butterflyBlocks a n hsz half wStep rem base)[idx]'(by
                rw [butterflyBlocks_size]; exact hidx)).toNat =
              ((a[blk + t]'hu).toNat + modulus -
                ((a[blk + t + half]'hv).toNat * (wStep.toNat ^ t)) % modulus) % modulus
        else
          (butterflyBlocks a n hsz half wStep rem base)[idx]'(by
              rw [butterflyBlocks_size]; exact hidx) =
            a[idx]'(hsz ▸ hidx)
  | 0, base, a, hsz, hsum, idx, hidx => by
    have hnot : ¬ (base ≤ idx) := by omega
    rw [dite_eq_right hnot]
    exact arr_get_congr_coll (butterflyBlocks_zero a n hsz half wStep base) _
  | rem + 1, base, a, hsz, hsum, idx, hidx => by
    have hblk : base + 2 * half ≤ n := by
      have h1 : 1 * (2 * half) ≤ (rem + 1) * (2 * half) :=
        Nat.mul_le_mul_right (2 * half) (Nat.succ_pos rem)
      omega
    obtain ⟨a', ha'⟩ :
        ∃ v, v = butterflyInner a n hsz base half hblk wStep half 0 Goldilocks.one := ⟨_, rfl⟩
    have hsz' : a'.size = n := by rw [ha', butterflyInner_size]
    have hstep : butterflyBlocks a n hsz half wStep (rem + 1) base =
        butterflyBlocks a' n hsz' half wStep rem (base + 2 * half) := by
      conv => lhs; unfold butterflyBlocks
      simp only [hblk, ↓reduceDIte]
      subst ha'; rfl
    have hsum' : base + 2 * half + rem * (2 * half) = n := by
      rw [Nat.add_mul, Nat.one_mul] at hsum; omega
    have ih := butterflyBlocks_spec n half wStep rem (base + 2 * half) a' hsz' hsum' idx hidx
    by_cases hge : base ≤ idx
    · rw [dite_eq_left hge]
      by_cases hin : idx < base + 2 * half
      · have hnot' : ¬ (base + 2 * half ≤ idx) := by omega
        rw [dite_eq_right hnot'] at ih
        have hbi := butterflyInner_spec n base half hblk wStep half 0 Goldilocks.one a hsz
          (Nat.zero_add half) (by simp [toNat_one]) idx hidx
        have hoff : (idx - base) % (2 * half) = idx - base := Nat.mod_eq_of_lt (by omega)
        have hblkEq : idx - (idx - base) % (2 * half) = base := by rw [hoff]; omega
        by_cases hlow : idx < base + half
        · have hA : base + 0 ≤ idx ∧ idx < base + half := by omega
          rw [dite_eq_left hA] at hbi
          have hlow' : (idx - base) % (2 * half) < half := by omega
          rw [dite_eq_left hlow', arr_get_congr_coll hstep, ih, arr_get_congr_coll ha']
          refine ⟨hbi.1, ?_⟩
          rw [hbi.2]
          exact mod_add_mul_congr
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            hoff.symm
        · have hnotA : ¬ (base + 0 ≤ idx ∧ idx < base + half) := by omega
          have hB : base + half + 0 ≤ idx ∧ idx < base + 2 * half := by omega
          rw [dite_eq_right hnotA, dite_eq_left hB] at hbi
          have hnotLow' : ¬ ((idx - base) % (2 * half) < half) := by omega
          rw [dite_eq_right hnotLow', arr_get_congr_coll hstep, ih, arr_get_congr_coll ha']
          refine ⟨hbi.1, ?_⟩
          have htEq : (idx - base) % (2 * half) - half = idx - (base + half) := by omega
          rw [hbi.2]
          exact mod_sub_mul_congr
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            (congrArg Goldilocks.toNat (arr_get_congr_idx (by omega) _))
            htEq.symm
      · have hge' : base + 2 * half ≤ idx := by omega
        rw [dite_eq_left hge'] at ih
        have hoffEq : (idx - (base + 2 * half)) % (2 * half) = (idx - base) % (2 * half) := by
          have h1 : idx - base = (idx - (base + 2 * half)) + 2 * half := by omega
          rw [h1, Nat.add_mod_right]
        have hblkGe : base + 2 * half ≤ idx - (idx - base) % (2 * half) := by
          have hdiv := Nat.div_add_mod (idx - (base + 2 * half)) (2 * half)
          rw [hoffEq] at hdiv
          omega
        have hpres : ∀ (p : Nat) (hp : p < n), base + 2 * half ≤ p →
            a'[p]'(hsz' ▸ hp) = a[p]'(hsz ▸ hp) := fun p hp hgep => by
          have hbi := butterflyInner_spec n base half hblk wStep half 0 Goldilocks.one a hsz
            (Nat.zero_add half) (by simp [toNat_one]) p hp
          have h1 : ¬ (base + 0 ≤ p ∧ p < base + half) := by omega
          have h2 : ¬ (base + half + 0 ≤ p ∧ p < base + 2 * half) := by omega
          rw [dite_eq_right h1, dite_eq_right h2] at hbi
          rw [arr_get_congr_coll ha']
          exact hbi
        by_cases hlow : (idx - base) % (2 * half) < half
        · have hlow' : (idx - (base + 2 * half)) % (2 * half) < half := by omega
          rw [dite_eq_left hlow'] at ih
          rw [dite_eq_left hlow, arr_get_congr_coll hstep]
          refine ⟨ih.1, ?_⟩
          have hbb := blk_bound hsum hidx hge
          rw [ih.2]
          exact mod_add_mul_congr
            (congrArg Goldilocks.toNat
              ((arr_get_congr_idx (by omega) _).trans (hpres _ (by omega) (by omega))))
            (congrArg Goldilocks.toNat
              ((arr_get_congr_idx (by omega) _).trans (hpres _ (by omega) (by omega))))
            hoffEq
        · have hnotLow' : ¬ ((idx - (base + 2 * half)) % (2 * half) < half) := by omega
          rw [dite_eq_right hnotLow'] at ih
          rw [dite_eq_right hlow, arr_get_congr_coll hstep]
          refine ⟨ih.1, ?_⟩
          have hbb := blk_bound hsum hidx hge
          have h2h : 0 < 2 * half := by
            cases half with
            | zero => simp at hsum; omega
            | succ _ => omega
          have hoffLt : (idx - base) % (2 * half) < 2 * half := Nat.mod_lt _ h2h
          rw [ih.2]
          exact mod_sub_mul_congr
            (congrArg Goldilocks.toNat
              ((arr_get_congr_idx (by omega) _).trans (hpres _ (by omega) (by omega))))
            (congrArg Goldilocks.toNat
              ((arr_get_congr_idx (by omega) _).trans (hpres _ (by omega) (by omega))))
            (by rw [hoffEq])
    · rw [dite_eq_right hge, arr_get_congr_coll hstep]
      have hnot' : ¬ (base + 2 * half ≤ idx) := by omega
      rw [dite_eq_right hnot'] at ih
      have hbi := butterflyInner_spec n base half hblk wStep half 0 Goldilocks.one a hsz
        (Nat.zero_add half) (by simp [toNat_one]) idx hidx
      have h1 : ¬ (base + 0 ≤ idx ∧ idx < base + half) := by omega
      have h2 : ¬ (base + half + 0 ≤ idx ∧ idx < base + 2 * half) := by omega
      rw [dite_eq_right h1, dite_eq_right h2] at hbi
      rw [ih, arr_get_congr_coll ha', hbi]

/-- Stage-`s` radix-2 butterfly invariant: element `b * 2^s + j` holds the `j`-th DFT of the
stride-`2^(k - s)` coset starting at `bitRev (k - s) b`, at root `ω^(2^(k - s))`. -/
private def stageVal (k : Nat) (ω : Goldilocks) (orig : Array Goldilocks)
    (horig : orig.size = 2 ^ k) (s b j : Nat) : Nat :=
  (finSum (2 ^ s) fun t =>
    let idx := bitRev (k - s) b + t * 2 ^ (k - s)
    if h : idx < 2 ^ k then
      (orig[idx]'(horig ▸ h)).toNat * (ω.toNat ^ (2 ^ (k - s) * (t * j)) % modulus)
    else 0) % modulus

private theorem stageVal_step {k s b j : Nat} {ω : Goldilocks} {orig : Array Goldilocks}
    (horig : orig.size = 2 ^ k) (hω : IsPrimPow2Root k ω)
    (hs : s < k) (_hb : b < 2 ^ (k - (s + 1))) (_hj : j < 2 ^ s) :
    (stageVal k ω orig horig s (2 * b) j +
      stageVal k ω orig horig s (2 * b + 1) j * (ω.toNat ^ (2 ^ (k - 1 - s))) ^ j) % modulus =
      stageVal k ω orig horig (s + 1) b j ∧
    (stageVal k ω orig horig s (2 * b) j + modulus -
      (stageVal k ω orig horig s (2 * b + 1) j *
        (ω.toNat ^ (2 ^ (k - 1 - s))) ^ j) % modulus) % modulus =
      stageVal k ω orig horig (s + 1) b (j + 2 ^ s) := by
  have hksub : k - s = (k - (s + 1)) + 1 := by omega
  have hsubEq : k - 1 - s = k - (s + 1) := by omega
  have hpowStep : 2 ^ (k - s) = 2 * 2 ^ (k - (s + 1)) := by
    rw [hksub, Nat.pow_succ']
  have hrevEven : bitRev (k - s) (2 * b) = bitRev (k - (s + 1)) b := by
    rw [hksub]; exact bitRev_even (k - (s + 1)) b
  have hrevOdd : bitRev (k - s) (2 * b + 1) = bitRev (k - (s + 1)) b + 2 ^ (k - (s + 1)) := by
    rw [hksub]; exact bitRev_odd (k - (s + 1)) b
  have htermBound : ∀ t, t < 2 ^ (s + 1) →
      bitRev (k - (s + 1)) b + t * 2 ^ (k - (s + 1)) < 2 ^ k := fun t ht => by
    have hbr := bitRev_lt (k - (s + 1)) b
    have hmul : (t + 1) * 2 ^ (k - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (k - (s + 1)) :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show s + 1 + (k - (s + 1)) = k by omega] at hmul
    omega
  -- Express `stageVal (s + 1)` via `finSum_split_even_odd`.
  have hsplit : ∀ j', stageVal k ω orig horig (s + 1) b j' =
      (finSum (2 ^ s) (fun t =>
          let idx := bitRev (k - (s + 1)) b + (2 * t) * 2 ^ (k - (s + 1))
          if h : idx < 2 ^ k then
            (orig[idx]'(horig ▸ h)).toNat * (ω.toNat ^ (2 ^ (k - (s + 1)) * (2 * t * j')) % modulus)
          else 0) +
       finSum (2 ^ s) (fun t =>
          let idx := bitRev (k - (s + 1)) b + (2 * t + 1) * 2 ^ (k - (s + 1))
          if h : idx < 2 ^ k then
            (orig[idx]'(horig ▸ h)).toNat *
              (ω.toNat ^ (2 ^ (k - (s + 1)) * ((2 * t + 1) * j')) % modulus)
          else 0)) % modulus := fun j' => by
    unfold stageVal
    rw [Nat.pow_succ', finSum_split_even_odd]
  have hE : ∀ j', finSum (2 ^ s) (fun t =>
        let idx := bitRev (k - (s + 1)) b + (2 * t) * 2 ^ (k - (s + 1))
        if h : idx < 2 ^ k then
          (orig[idx]'(horig ▸ h)).toNat * (ω.toNat ^ (2 ^ (k - (s + 1)) * (2 * t * j')) % modulus)
        else 0) % modulus =
      finSum (2 ^ s) (fun t =>
        let idx := bitRev (k - s) (2 * b) + t * 2 ^ (k - s)
        if h : idx < 2 ^ k then
          (orig[idx]'(horig ▸ h)).toNat * (ω.toNat ^ (2 ^ (k - s) * (t * j')) % modulus)
        else 0) % modulus := fun j' => by
    apply finSum_congr
    intro t ht
    have hidx : bitRev (k - (s + 1)) b + 2 * t * 2 ^ (k - (s + 1)) =
        bitRev (k - s) (2 * b) + t * 2 ^ (k - s) := by
      rw [hrevEven, hpowStep, Nat.mul_comm 2 t, Nat.mul_assoc]
    have hlt : bitRev (k - (s + 1)) b + 2 * t * 2 ^ (k - (s + 1)) < 2 ^ k :=
      htermBound (2 * t) (by rw [Nat.pow_succ']; omega)
    have hlt' : bitRev (k - s) (2 * b) + t * 2 ^ (k - s) < 2 ^ k := hidx ▸ hlt
    simp only [hlt, hlt', ↓reduceDIte]
    have hexp : 2 ^ (k - (s + 1)) * (2 * t * j') = 2 ^ (k - s) * (t * j') := by
      rw [hpowStep, Nat.mul_assoc 2 t j', Nat.mul_left_comm (2 ^ (k - (s + 1))) 2,
        ← Nat.mul_assoc 2]
    rw [hexp, arr_get_congr_idx hidx]
  have hO : ∀ j', finSum (2 ^ s) (fun t =>
        let idx := bitRev (k - (s + 1)) b + (2 * t + 1) * 2 ^ (k - (s + 1))
        if h : idx < 2 ^ k then
          (orig[idx]'(horig ▸ h)).toNat *
            (ω.toNat ^ (2 ^ (k - (s + 1)) * ((2 * t + 1) * j')) % modulus)
        else 0) % modulus =
      (finSum (2 ^ s) (fun t =>
        let idx := bitRev (k - s) (2 * b + 1) + t * 2 ^ (k - s)
        if h : idx < 2 ^ k then
          (orig[idx]'(horig ▸ h)).toNat * (ω.toNat ^ (2 ^ (k - s) * (t * j')) % modulus)
        else 0) * ω.toNat ^ (2 ^ (k - (s + 1)) * j')) % modulus := fun j' => by
    rw [← finSum_mul_right]
    apply finSum_congr
    intro t ht
    have hidx : bitRev (k - (s + 1)) b + (2 * t + 1) * 2 ^ (k - (s + 1)) =
        bitRev (k - s) (2 * b + 1) + t * 2 ^ (k - s) := by
      rw [hrevOdd, hpowStep, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 t, Nat.mul_assoc]
      omega
    have hlt : bitRev (k - (s + 1)) b + (2 * t + 1) * 2 ^ (k - (s + 1)) < 2 ^ k :=
      htermBound (2 * t + 1) (by rw [Nat.pow_succ']; omega)
    have hlt' : bitRev (k - s) (2 * b + 1) + t * 2 ^ (k - s) < 2 ^ k := hidx ▸ hlt
    simp only [hlt, hlt', ↓reduceDIte]
    have hexp : 2 ^ (k - (s + 1)) * ((2 * t + 1) * j') =
        2 ^ (k - s) * (t * j') + 2 ^ (k - (s + 1)) * j' := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, hpowStep]
      congr 1
      rw [Nat.mul_assoc 2 t j', Nat.mul_left_comm (2 ^ (k - (s + 1))) 2, ← Nat.mul_assoc 2]
    rw [hexp, Nat.pow_add, Nat.mul_mod_mod, arr_get_congr_idx hidx, mul_mod_strip_mid]
  -- Shift-by-`2^s` periodicity of `ω^(2^(k-s))`: `2^(k-s) * 2^s = 2^k`.
  have hper : ∀ (b' : Nat),
      stageVal k ω orig horig s b' (j + 2 ^ s) = stageVal k ω orig horig s b' j := fun b' => by
    unfold stageVal
    apply finSum_congr
    intro t _
    dsimp only
    split
    · congr 1
      rw [Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.mul_mod]
      have h1 : ω.toNat ^ (2 ^ (k - s) * (t * 2 ^ s)) % modulus = 1 := by
        have he : 2 ^ (k - s) * (t * 2 ^ s) = 2 ^ k * t := by
          rw [Nat.mul_left_comm (2 ^ (k - s)) t (2 ^ s), ← Nat.pow_add,
            Nat.sub_add_cancel (Nat.le_of_lt hs), Nat.mul_comm]
        rw [he, Nat.pow_mul, Nat.pow_mod, hω.1, Nat.one_pow,
          Nat.mod_eq_of_lt (by decide : 1 < modulus)]
      rw [h1, Nat.mul_one, Nat.mod_mod]
    · rfl
  constructor
  · rw [hsplit j]
    conv => rhs; rw [Nat.add_mod, hE j, hO j]
    rw [hsubEq, ← Nat.pow_mul]
    unfold stageVal
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod]
  · rw [hsplit (j + 2 ^ s)]
    have hE' : finSum (2 ^ s) (fun t =>
          let idx := bitRev (k - s) (2 * b) + t * 2 ^ (k - s)
          if h : idx < 2 ^ k then
            (orig[idx]'(horig ▸ h)).toNat *
              (ω.toNat ^ (2 ^ (k - s) * (t * (j + 2 ^ s))) % modulus)
          else 0) % modulus = stageVal k ω orig horig s (2 * b) j := by
      have := hper (2 * b)
      unfold stageVal at this
      exact this
    have hO' : finSum (2 ^ s) (fun t =>
          let idx := bitRev (k - s) (2 * b + 1) + t * 2 ^ (k - s)
          if h : idx < 2 ^ k then
            (orig[idx]'(horig ▸ h)).toNat *
              (ω.toNat ^ (2 ^ (k - s) * (t * (j + 2 ^ s))) % modulus)
          else 0) % modulus = stageVal k ω orig horig s (2 * b + 1) j := by
      have := hper (2 * b + 1)
      unfold stageVal at this
      exact this
    have hO'' : (finSum (2 ^ s) (fun t =>
          let idx := bitRev (k - s) (2 * b + 1) + t * 2 ^ (k - s)
          if h : idx < 2 ^ k then
            (orig[idx]'(horig ▸ h)).toNat *
              (ω.toNat ^ (2 ^ (k - s) * (t * (j + 2 ^ s))) % modulus)
          else 0) * ω.toNat ^ (2 ^ (k - (s + 1)) * (j + 2 ^ s))) % modulus =
        (stageVal k ω orig horig s (2 * b + 1) j *
          ω.toNat ^ (2 ^ (k - (s + 1)) * (j + 2 ^ s))) % modulus := by
      rw [Nat.mul_mod, hO', Nat.mul_mod_mod]
    conv => rhs; rw [Nat.add_mod, hE (j + 2 ^ s), hO (j + 2 ^ s), hE', hO'']
    rw [hsubEq, ← Nat.pow_mul]
    have hneg : ω.toNat ^ (2 ^ (k - (s + 1)) * (j + 2 ^ s)) % modulus =
        (ω.toNat ^ (2 ^ (k - (s + 1)) * j) * (modulus - 1)) % modulus := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_mod, ← Nat.pow_add,
        show k - (s + 1) + s = k - 1 by omega, hω.2 (by omega)]
      exact Nat.mod_mul_mod _ _ _
    conv => rhs; rw [Nat.mul_mod _ (ω.toNat ^ _), hneg, ← Nat.mul_mod, ← Nat.mul_assoc]
    let A := stageVal k ω orig horig s (2 * b) j
    let B := stageVal k ω orig horig s (2 * b + 1) j * ω.toNat ^ (2 ^ (k - (s + 1)) * j)
    have hBm : (B * (modulus - 1)) % modulus = (modulus - B % modulus) % modulus := by
      have hltB := Nat.mod_lt B (by decide : 0 < modulus)
      have heq : B * (modulus - 1) + B = B * modulus := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by decide : 1 ≤ modulus)]
      have h0 : (B * (modulus - 1) + B) % modulus = 0 := by rw [heq, Nat.mul_mod_left]
      have hA1 := Nat.mod_lt (B * (modulus - 1)) (by decide : 0 < modulus)
      rw [Nat.add_mod] at h0
      dsimp only [modulus, goldilocksMod] at hltB hA1 h0 ⊢
      omega
    change (A + modulus - B % modulus) % modulus = (A + (B * (modulus - 1)) % modulus) % modulus
    rw [hBm, Nat.add_mod_mod]
    have hltB := Nat.mod_lt B (by decide : 0 < modulus)
    rw [show A + modulus - B % modulus = A + (modulus - B % modulus) by omega]

private theorem nttStages_zero (k : Nat) (ω : Goldilocks) (a : Array Goldilocks)
    (hsz : a.size = 2 ^ k) (s : Nat) :
    nttStages k ω a hsz 0 s = a := rfl

private theorem nttStages_succ (k : Nat) (ω : Goldilocks) (a : Array Goldilocks)
    (hsz : a.size = 2 ^ k) (rem s : Nat) :
    nttStages k ω a hsz (rem + 1) s =
      nttStages k ω
        (butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0)
        (butterflyBlocks_size (2 ^ k) (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0 a hsz)
        rem (s + 1) := rfl

private theorem nttStages_spec (k : Nat) (ω : Goldilocks) (hω : IsPrimPow2Root k ω)
    (orig : Array Goldilocks) (horig : orig.size = 2 ^ k) :
    ∀ (rem s : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k),
      s + rem = k →
      (∀ (b j : Nat), b < 2 ^ (k - s) → j < 2 ^ s → ∀ (hidx : b * 2 ^ s + j < a.size),
        (a[b * 2 ^ s + j]'hidx).toNat = stageVal k ω orig horig s b j) →
      (∀ (i : Nat) (hi : i < 2 ^ k),
        (rem > 0 →
          ((nttStages k ω a hsz rem s)[i]'(by rw [nttStages_size]; exact hi)).Canonical) ∧
        ((nttStages k ω a hsz rem s)[i]'(by rw [nttStages_size]; exact hi)).toNat =
          stageVal k ω orig horig k 0 i)
  | 0, s, a, hsz, hsum, hinv, i, hi => by
    have hsk : s = k := by omega
    subst s
    rw [arr_get_congr_coll (nttStages_zero k ω a hsz k)]
    refine ⟨fun h => by omega, ?_⟩
    have h0 : 0 < 2 ^ (k - k) := by simp
    have hidx : 0 * 2 ^ k + i < a.size := by rw [hsz, Nat.zero_mul, Nat.zero_add]; exact hi
    have hval := hinv 0 i h0 hi hidx
    rw [arr_get_congr_idx (show 0 * 2 ^ k + i = i by simp)] at hval
    exact hval
  | rem + 1, s, a, hsz, hsum, hinv, i, hi => by
    rw [arr_get_congr_coll (nttStages_succ k ω a hsz rem s)]
    have hprod : 0 + 2 ^ (k - 1 - s) * (2 * 2 ^ s) = 2 ^ k := by
      rw [Nat.zero_add, ← Nat.pow_succ', ← Nat.pow_add, show k - 1 - s + (s + 1) = k by omega]
    have hblkSpec := butterflyBlocks_spec (2 ^ k) (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
      (2 ^ (k - 1 - s)) 0 a hsz hprod
    have hnext : ∀ (b j : Nat) (hb : b < 2 ^ (k - (s + 1))) (hj : j < 2 ^ (s + 1))
        (hidx : b * 2 ^ (s + 1) + j <
          (butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
            (2 ^ (k - 1 - s)) 0).size),
        ((butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0)[b * 2 ^ (s + 1) + j]'hidx).Canonical ∧
        ((butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0)[b * 2 ^ (s + 1) + j]'hidx).toNat =
          stageVal k ω orig horig (s + 1) b j := by
      intro b j hb hj hidx
      have hidxLt : b * 2 ^ (s + 1) + j < 2 ^ k := by
        rw [butterflyBlocks_size] at hidx; exact hidx
      have hbs := hblkSpec (b * 2 ^ (s + 1) + j) hidxLt
      rw [dite_eq_left (Nat.zero_le _)] at hbs
      simp only [Nat.sub_zero] at hbs
      have hoff : (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) = j := by
        rw [← Nat.pow_succ', Nat.mul_comm b (2 ^ (s + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hblkEq : b * 2 ^ (s + 1) + j - (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) =
          b * 2 ^ (s + 1) := by
        rw [hoff]; omega
      have h2bLt : 2 * b < 2 ^ (k - s) := by
        rw [show k - s = (k - (s + 1)) + 1 by omega, Nat.pow_succ']; omega
      have h2b1Lt : 2 * b + 1 < 2 ^ (k - s) := by
        rw [show k - s = (k - (s + 1)) + 1 by omega, Nat.pow_succ']; omega
      have hwStep : (Goldilocks.sqrN (k - 1 - s) ω).toNat =
          ω.toNat ^ (2 ^ (k - 1 - s)) % modulus := Goldilocks.toNat_sqrN _ _
      by_cases hjlow : j < 2 ^ s
      · have hjlow' : (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) < 2 ^ s := by omega
        rw [dite_eq_left hjlow'] at hbs
        obtain ⟨hcan, hto⟩ := hbs
        refine ⟨hcan, ?_⟩
        rw [hto]
        have huEq : (b * 2 ^ (s + 1) + j - (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s)) +
            (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) = (2 * b) * 2 ^ s + j := by
          rw [hblkEq, hoff, Nat.pow_succ', Nat.mul_left_comm b 2, Nat.mul_assoc]
        have hvEq : (b * 2 ^ (s + 1) + j - (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s)) +
            (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) + 2 ^ s = (2 * b + 1) * 2 ^ s + j := by
          rw [huEq, Nat.add_mul, Nat.one_mul]; omega
        rw [mod_add_mul_congr
          (congrArg Goldilocks.toNat (arr_get_congr_idx huEq _))
          (congrArg Goldilocks.toNat (arr_get_congr_idx hvEq _))
          hoff,
          hinv (2 * b) j h2bLt hjlow _, hinv (2 * b + 1) j h2b1Lt hjlow _,
          hwStep, Nat.add_mod, Nat.mul_mod _ (_ ^ j), ← Nat.pow_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
        exact (stageVal_step horig hω (by omega) hb hjlow).1
      · have hnotLow : ¬ ((b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) < 2 ^ s) := by omega
        rw [dite_eq_right hnotLow] at hbs
        obtain ⟨hcan, hto⟩ := hbs
        refine ⟨hcan, ?_⟩
        rw [hto]
        let t := j - 2 ^ s
        have htLt : t < 2 ^ s := by rw [Nat.pow_succ'] at hj; omega
        have hjEq : j = t + 2 ^ s := by omega
        have htEq : (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) - 2 ^ s = t := by
          dsimp only [t]; rw [hoff]
        have huEq : (b * 2 ^ (s + 1) + j - (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s)) +
            ((b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) - 2 ^ s) = (2 * b) * 2 ^ s + t := by
          rw [hblkEq, htEq, Nat.pow_succ', Nat.mul_left_comm b 2, Nat.mul_assoc]
        have hvEq : (b * 2 ^ (s + 1) + j - (b * 2 ^ (s + 1) + j) % (2 * 2 ^ s)) +
            ((b * 2 ^ (s + 1) + j) % (2 * 2 ^ s) - 2 ^ s) + 2 ^ s =
            (2 * b + 1) * 2 ^ s + t := by
          rw [huEq, Nat.add_mul, Nat.one_mul]; omega
        rw [mod_sub_mul_congr
          (congrArg Goldilocks.toNat (arr_get_congr_idx huEq _))
          (congrArg Goldilocks.toNat (arr_get_congr_idx hvEq _))
          htEq,
          hinv (2 * b) t h2bLt htLt _, hinv (2 * b + 1) t h2b1Lt htLt _,
          hwStep, Nat.mul_mod _ (_ ^ t), ← Nat.pow_mod, ← Nat.mul_mod, hjEq]
        exact (stageVal_step horig hω (by omega) hb htLt).2
    cases rem with
    | zero =>
      have hsk : s + 1 = k := by omega
      have hidx0 : 0 * 2 ^ (s + 1) + i <
          (butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
            (2 ^ (k - 1 - s)) 0).size := by
        rw [butterflyBlocks_size, Nat.zero_mul, Nat.zero_add]; exact hi
      have hcanVal := hnext 0 i (by rw [hsk]; simp) (by rw [hsk]; exact hi) hidx0
      rw [arr_get_congr_coll (nttStages_zero k ω _ _ (s + 1))]
      rw [arr_get_congr_idx (show 0 * 2 ^ (s + 1) + i = i by simp)] at hcanVal
      exact ⟨fun _ => hcanVal.1,
        hcanVal.2.trans (congrArg (fun x => stageVal k ω orig horig x 0 i) hsk)⟩
    | succ rem' =>
      have ih := nttStages_spec k ω hω orig horig (rem' + 1) (s + 1)
        (butterflyBlocks a (2 ^ k) hsz (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0)
        (butterflyBlocks_size (2 ^ k) (2 ^ s) (Goldilocks.sqrN (k - 1 - s) ω)
          (2 ^ (k - 1 - s)) 0 a hsz)
        (by omega) (fun b j hb hj hidx => (hnext b j hb hj hidx).2) i hi
      exact ⟨fun _ => ih.1 (Nat.succ_pos rem'), ih.2⟩

private theorem nttCore_zero (ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ 0) :
    nttCore 0 ω a hsz =
      a.set 0 (a[0]'(by rw [hsz]; decide)).canonicalize (by rw [hsz]; decide) := rfl

private theorem nttCore_succ (k' : Nat) (ω : Goldilocks) (a : Array Goldilocks)
    (hsz : a.size = 2 ^ (k' + 1)) :
    nttCore (k' + 1) ω a hsz =
      nttStages (k' + 1) ω (bitRevPerm (k' + 1) a hsz) (bitRevPerm_size (k' + 1) a hsz)
        (k' + 1) 0 := rfl

private theorem bitRevPerm_stage0 (k : Nat) (ω : Goldilocks) (a : Array Goldilocks)
    (hsz : a.size = 2 ^ k) :
    ∀ (b j : Nat), b < 2 ^ (k - 0) → j < 2 ^ 0 →
      ∀ (hidx : b * 2 ^ 0 + j < (bitRevPerm k a hsz).size),
      ((bitRevPerm k a hsz)[b * 2 ^ 0 + j]'hidx).toNat = stageVal k ω a hsz 0 b j := by
  intro b j hb hj hidx
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  rw [arr_get_congr_idx (show b * 2 ^ 0 + 0 = b by simp)]
  rw [bitRevPerm_get k a hsz b (by simpa using hb)]
  unfold stageVal
  rw [Nat.pow_zero, finSum_succ, finSum_zero, Nat.zero_add]
  simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero, bitRev_lt k b, ↓reduceDIte]
  rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_eq_of_lt (by decide : 1 < modulus), Nat.mul_one,
    Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

theorem nttCore_canonical (k : Nat) (ω : Goldilocks) (hω : IsPrimPow2Root k ω)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ k)
    (i : Nat) (hi : i < (nttCore k ω a hsz).size) :
    ((nttCore k ω a hsz)[i]'hi).Canonical := by
  cases k with
  | zero =>
    have hi0 : i = 0 := by rw [nttCore_size] at hi; simp at hi; omega
    subst hi0
    rw [arr_get_congr_coll (nttCore_zero ω a hsz), arr_get_set_self]
    exact canonical_canonicalize _
  | succ k' =>
    have hi' : i < 2 ^ (k' + 1) := by rw [nttCore_size] at hi; exact hi
    rw [arr_get_congr_coll (nttCore_succ k' ω a hsz)]
    exact (nttStages_spec (k' + 1) ω hω a hsz (k' + 1) 0 (bitRevPerm (k' + 1) a hsz)
      (bitRevPerm_size (k' + 1) a hsz) (Nat.zero_add _)
      (bitRevPerm_stage0 (k' + 1) ω a hsz) i hi').1 (Nat.succ_pos k')

theorem nttCore_eq_dft (k : Nat) (ω : Goldilocks) (hω : IsPrimPow2Root k ω)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    nttCore k ω a hsz = dft ω a := by
  apply Array.ext
  · rw [nttCore_size, dft_size, hsz]
  · intro i hi1 hi2
    have hcan1 := nttCore_canonical k ω hω a hsz i hi1
    have hcan2 := dft_canonical ω a i hi2
    apply eq_of_toNat_eq hcan1 hcan2
    rw [dft_get_toNat]
    cases k with
    | zero =>
      have hi0 : i = 0 := by rw [nttCore_size] at hi1; simp at hi1; omega
      subst hi0
      have hsz1 : a.size = 1 := by simpa using hsz
      rw [arr_get_congr_coll (nttCore_zero ω a hsz), arr_get_set_self, toNat_canonicalize,
        dftVal_eq_of_size hsz1, finSum_succ, finSum_zero, Nat.zero_add]
      have h0 : 0 < 1 := by decide
      simp only [h0, ↓reduceDIte, Nat.zero_mul, Nat.pow_zero]
      rw [Nat.mod_eq_of_lt (by decide : 1 < modulus), Nat.mul_one,
        Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]
    | succ k' =>
      have hi' : i < 2 ^ (k' + 1) := by rw [nttCore_size] at hi1; exact hi1
      have hst := (nttStages_spec (k' + 1) ω hω a hsz (k' + 1) 0 (bitRevPerm (k' + 1) a hsz)
        (bitRevPerm_size (k' + 1) a hsz) (Nat.zero_add _)
        (bitRevPerm_stage0 (k' + 1) ω a hsz) i hi').2
      rw [arr_get_congr_coll (nttCore_succ k' ω a hsz), hst, dftVal_eq_of_size hsz]
      unfold stageVal
      apply finSum_congr
      intro t ht
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.one_mul, bitRev_zero, Nat.zero_add,
        ht, ↓reduceDIte]

theorem nttInPlace_canonical (k : Nat) (hk : k ≤ 32) (a : Array Goldilocks) (hsz : a.size = 2 ^ k)
    (i : Nat) (hi : i < (nttInPlace k a hsz).size) :
    ((nttInPlace k a hsz)[i]'hi).Canonical := by
  unfold nttInPlace at hi ⊢
  exact nttCore_canonical k (rootOfUnity k) (rootOfUnity_isPrim k hk) a hsz i hi

/-- **Main NTT soundness theorem**: proof-indexed in-place radix-2 `nttInPlace` equals the
reference DFT `dft (rootOfUnity k) a` for every power-of-2 array (`k ≤ 32`). -/
theorem nttInPlace_eq_dft (k : Nat) (hk : k ≤ 32) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    nttInPlace k a hsz = dft (rootOfUnity k) a := by
  unfold nttInPlace
  exact nttCore_eq_dft k (rootOfUnity k) (rootOfUnity_isPrim k hk) a hsz

private theorem scaleInPlaceLoop_zero (s : Goldilocks) (a : Array Goldilocks) (n : Nat)
    (hsz : a.size = n) (i : Nat) :
    scaleInPlaceLoop s a n hsz 0 i = a := rfl

private theorem scaleInPlaceLoop_get (s : Goldilocks) (n : Nat) :
    ∀ (rem i : Nat) (a : Array Goldilocks) (hsz : a.size = n),
      i + rem = n →
      ∀ (idx : Nat) (hidx : idx < n),
        if i ≤ idx then
          (scaleInPlaceLoop s a n hsz rem i)[idx]'(by rw [scaleInPlaceLoop_size]; exact hidx) =
            Goldilocks.mul (a[idx]'(hsz ▸ hidx)) s
        else
          (scaleInPlaceLoop s a n hsz rem i)[idx]'(by rw [scaleInPlaceLoop_size]; exact hidx) =
            a[idx]'(hsz ▸ hidx)
  | 0, i, a, hsz, hsum, idx, hidx => by
    rw [ite_eq_right (by omega)]
    exact arr_get_congr_coll (scaleInPlaceLoop_zero s a n hsz i) _
  | rem + 1, i, a, hsz, hsum, idx, hidx => by
    have hi : i < n := by omega
    have hi' : i < a.size := hsz ▸ hi
    obtain ⟨a', ha'⟩ : ∃ v, v = a.set i (Goldilocks.mul (a[i]'hi') s) hi' := ⟨_, rfl⟩
    have hsz' : a'.size = n := by rw [ha', Array.size_set, hsz]
    have hstep : scaleInPlaceLoop s a n hsz (rem + 1) i =
        scaleInPlaceLoop s a' n hsz' rem (i + 1) := by
      conv => lhs; unfold scaleInPlaceLoop
      simp only [hi, ↓reduceDIte]
      subst ha'; rfl
    have ha'_eq : a'[i]'(hsz' ▸ hi) = Goldilocks.mul (a[i]'hi') s := by
      rw [arr_get_congr_coll ha', arr_get_set_self]
    have ha'_ne : ∀ (p : Nat) (hp : p < n), p ≠ i → a'[p]'(hsz' ▸ hp) = a[p]'(hsz ▸ hp) :=
      fun p hp hne => by rw [arr_get_congr_coll ha', arr_get_set_ne (Ne.symm hne)]
    have ih := scaleInPlaceLoop_get s n rem (i + 1) a' hsz' (by omega) idx hidx
    by_cases hge : i ≤ idx
    · rw [ite_eq_left hge, arr_get_congr_coll hstep]
      by_cases heq : idx = i
      · subst idx
        rw [ite_eq_right (by omega)] at ih
        rw [ih, ha'_eq]
      · rw [ite_eq_left (by omega)] at ih
        rw [ih, ha'_ne idx hidx heq]
    · rw [ite_eq_right hge, arr_get_congr_coll hstep]
      rw [ite_eq_right (by omega)] at ih
      rw [ih, ha'_ne idx hidx (by omega)]

theorem scaleInPlace_get (s : Goldilocks) (a : Array Goldilocks) (i : Nat)
    (hi : i < (scaleInPlace s a).size) :
    (scaleInPlace s a)[i]'hi = Goldilocks.mul (a[i]'(scaleInPlace_size s a ▸ hi)) s := by
  have h := scaleInPlaceLoop_get s a.size a.size 0 a rfl (Nat.zero_add _) i
    (scaleInPlace_size s a ▸ hi)
  rw [ite_eq_left (Nat.zero_le _)] at h
  exact h

private theorem scale_nttCore_nttCore (k : Nat) (ω ωInv invN : Goldilocks)
    (hω : IsPrimPow2Root k ω) (hωInv : IsPrimPow2Root k ωInv)
    (hωMul : (ω.toNat * ωInv.toNat) % modulus = 1)
    (hNinv : (2 ^ k * invN.toNat) % modulus = 1)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    scaleInPlace invN (nttCore k ωInv (nttCore k ω a hsz) (nttCore_size k ω a hsz)) =
      a.map Goldilocks.canonicalize := by
  apply Array.ext
  · rw [scaleInPlace_size, nttCore_size, Array.size_map, hsz]
  · intro m hm1 hm2
    have hmLt : m < 2 ^ k := by rw [scaleInPlace_size, nttCore_size] at hm1; exact hm1
    rw [scaleInPlace_get, Array.getElem_map]
    apply eq_of_toNat_eq (canonical_mul _ _) (canonical_canonicalize _)
    rw [Goldilocks.toNat_mul, toNat_canonicalize]
    have hcoreEq : nttCore k ωInv (nttCore k ω a hsz) (nttCore_size k ω a hsz) =
        dft ωInv (dft ω a) := by
      rw [nttCore_eq_dft k ωInv hωInv, nttCore_eq_dft k ω hω a hsz]
    rw [arr_get_congr_coll hcoreEq, dft_get_toNat, dftVal_eq_of_size (by rw [dft_size, hsz])]
    -- Expand `∑_{j} dftVal ω a j * ωInv^(j*m)` and swap sums.
    have hinner : (finSum (2 ^ k) fun j =>
          if h : j < 2 ^ k then
            ((dft ω a)[j]'(by rw [dft_size, hsz]; exact h)).toNat *
              (ωInv.toNat ^ (j * m) % modulus)
          else 0) % modulus =
        (finSum (2 ^ k) fun i =>
          if hi : i < 2 ^ k then
            (a[i]'(hsz ▸ hi)).toNat *
              finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
          else 0) % modulus := by
      have h1 : (finSum (2 ^ k) fun j =>
            if h : j < 2 ^ k then
              ((dft ω a)[j]'(by rw [dft_size, hsz]; exact h)).toNat *
                (ωInv.toNat ^ (j * m) % modulus)
            else 0) % modulus =
          (finSum (2 ^ k) fun j =>
            finSum (2 ^ k) fun i =>
              if hi : i < 2 ^ k then
                (a[i]'(hsz ▸ hi)).toNat * (ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
              else 0) % modulus := by
        apply finSum_congr
        intro j hj
        simp only [hj, ↓reduceDIte]
        rw [dft_get_toNat, dftVal_eq_of_size hsz, Nat.mod_mul_mod, Nat.mul_mod_mod,
          ← finSum_mul_right]
        apply finSum_congr
        intro i hi
        simp only [hi, ↓reduceDIte]
        exact mul_mod_strip_mid _ _ _ _
      rw [h1, finSum_swap]
      apply finSum_congr
      intro i hi
      simp only [hi, ↓reduceDIte]
      rw [finSum_mul_left]
    rw [hinner]
    -- Orthogonality: `∑_j ω^(i*j) * ωInv^(j*m) ≡ 2^k` if `i = m`, else `0 (mod p)`.
    have horth : ∀ i, i < 2 ^ k →
        finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m)) % modulus =
          if i = m then 2 ^ k % modulus else 0 := by
      intro i hi
      have hprod : ∀ j, (ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m)) % modulus =
          ω.toNat ^ (((i + 2 ^ k - m) % 2 ^ k) * j) % modulus := fun j => by
        let d := (i + 2 ^ k - m) % 2 ^ k
        have hmod : (d * j + m * j) % 2 ^ k = (i * j) % 2 ^ k := by
          rw [← Nat.add_mul, Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : (i + 2 ^ k - m + m) % 2 ^ k = i % 2 ^ k := by
            rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right]
          rw [heq, ← Nat.mul_mod]
        have hpowEq : ω.toNat ^ (i * j) % modulus =
            (ω.toNat ^ (d * j) * ω.toNat ^ (m * j)) % modulus := by
          rw [← Nat.pow_add, isPrimPow2Root_pow_mod hω (i * j),
            isPrimPow2Root_pow_mod hω (d * j + m * j), hmod]
        rw [Nat.mul_mod, hpowEq, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm j m]
        have hcancel : (ω.toNat ^ (m * j) * ωInv.toNat ^ (m * j)) % modulus = 1 := by
          rw [← Nat.mul_pow, Nat.pow_mod, hωMul, Nat.one_pow,
            Nat.mod_eq_of_lt (by decide : 1 < modulus)]
        rw [Nat.mul_mod (ω.toNat ^ (d * j)), hcancel, Nat.mul_one, Nat.mod_mod]
      rw [finSum_congr (fun j _ => hprod j)]
      by_cases him : i = m
      · subst him
        rw [ite_eq_left rfl]
        have hd0 : (i + 2 ^ k - i) % 2 ^ k = 0 := by
          rw [show i + 2 ^ k - i = 2 ^ k by omega, Nat.mod_self]
        rw [hd0]
        have hones : finSum (2 ^ k) (fun j => ω.toNat ^ (0 * j)) = 2 ^ k := by
          have : ∀ t, finSum t (fun _ => 1) = t := fun t => by
            induction t with
            | zero => rfl
            | succ t iht => rw [finSum_succ, iht]
          rw [finSum_eq_of_eq (g := fun _ => 1) (fun j _ => by simp), this]
        rw [hones]
      · rw [ite_eq_right him]
        have hd0 : 0 < (i + 2 ^ k - m) % 2 ^ k := by
          by_cases hgt : m < i
          · rw [show i + 2 ^ k - m = (i - m) + 2 ^ k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact geom_sum_mod hω hd0 (Nat.mod_lt _ (Nat.two_pow_pos k))
    have hsingle : (finSum (2 ^ k) fun i =>
          if hi : i < 2 ^ k then
            (a[i]'(hsz ▸ hi)).toNat *
              finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
          else 0) % modulus =
        ((a[m]'(hsz ▸ hmLt)).toNat * 2 ^ k) % modulus := by
      rw [finSum_single (k := m) hmLt]
      · simp only [hmLt, ↓reduceDIte]
        rw [Nat.mul_mod, horth m hmLt, ite_eq_left rfl, Nat.mod_mul_mod, Nat.mul_mod_mod]
      · intro i hi hne
        simp only [hi, ↓reduceDIte]
        rw [Nat.mul_mod, horth i hi, ite_eq_right hne, Nat.mul_zero, Nat.zero_mod]
    rw [hsingle, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod (a[m]'(hsz ▸ hmLt)).toNat,
      hNinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

/-- **Exact NTT/INTT round-trip theorem**: `inttInPlace (nttInPlace a) = a.map canonicalize`
for every array `a` of length `2^k` (`k ≤ 32`). -/
theorem inttInPlace_nttInPlace (k : Nat) (hk : k ≤ 32) (a : Array Goldilocks)
    (hsz : a.size = 2 ^ k) :
    inttInPlace k (nttInPlace k a hsz) (nttInPlace_size k a hsz) =
      a.map Goldilocks.canonicalize := by
  have hω : IsPrimPow2Root k (rootOfUnity k) := rootOfUnity_isPrim k hk
  have hωInv : IsPrimPow2Root k (Goldilocks.inv (rootOfUnity k)) := isPrimPow2Root_inv hω
  have hNlt : 2 ^ k < modulus := by
    have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    exact Nat.lt_of_le_of_lt hle (by decide)
  have hNne : (Goldilocks.ofNat (2 ^ k)).toNat ≠ 0 := by
    rw [toNat_ofNat, Nat.mod_eq_of_lt hNlt]
    exact Nat.ne_of_gt (Nat.two_pow_pos k)
  have hNinv : (2 ^ k * (Goldilocks.inv (Goldilocks.ofNat (2 ^ k))).toNat) % modulus = 1 := by
    have hc := congrArg Goldilocks.toNat (Goldilocks.mul_inv_cancel hNne)
    rw [Goldilocks.toNat_mul, toNat_ofNat, Nat.mod_eq_of_lt hNlt, toNat_one] at hc
    exact hc
  have hωMul :
      ((rootOfUnity k).toNat * (Goldilocks.inv (rootOfUnity k)).toNat) % modulus = 1 := by
    have hc := congrArg Goldilocks.toNat (Goldilocks.mul_inv_cancel (isPrimPow2Root_ne_zero hω))
    rwa [Goldilocks.toNat_mul, toNat_one] at hc
  unfold inttInPlace nttInPlace
  exact scale_nttCore_nttCore k (rootOfUnity k) (Goldilocks.inv (rootOfUnity k))
    (Goldilocks.inv (Goldilocks.ofNat (2 ^ k))) hω hωInv hωMul hNinv a hsz

/-! ## Section 6: Cyclic Convolution Theorem (`dft_pointwise_mul`, `cyclicConv_ntt`) -/

private theorem pointMulLoop_zero (a b : Array Goldilocks) (n : Nat) (ha : a.size = n)
    (hb : b.size = n) (i : Nat) :
    pointMulLoop a b n ha hb 0 i = a := rfl

private theorem pointMulLoop_get (b : Array Goldilocks) (n : Nat) (hb : b.size = n) :
    ∀ (rem i : Nat) (a : Array Goldilocks) (ha : a.size = n),
      i + rem = n →
      ∀ (idx : Nat) (hidx : idx < n),
        if i ≤ idx then
          (pointMulLoop a b n ha hb rem i)[idx]'(by rw [pointMulLoop_size]; exact hidx) =
            Goldilocks.mul (a[idx]'(ha ▸ hidx)) (b[idx]'(hb ▸ hidx))
        else
          (pointMulLoop a b n ha hb rem i)[idx]'(by rw [pointMulLoop_size]; exact hidx) =
            a[idx]'(ha ▸ hidx)
  | 0, i, a, ha, hsum, idx, hidx => by
    rw [ite_eq_right (by omega)]
    exact arr_get_congr_coll (pointMulLoop_zero a b n ha hb i) _
  | rem + 1, i, a, ha, hsum, idx, hidx => by
    have hi : i < n := by omega
    have hia : i < a.size := ha ▸ hi
    have hib : i < b.size := hb ▸ hi
    obtain ⟨a', ha'Eq⟩ : ∃ v, v = a.set i (Goldilocks.mul (a[i]'hia) (b[i]'hib)) hia := ⟨_, rfl⟩
    have ha' : a'.size = n := by rw [ha'Eq, Array.size_set, ha]
    have hstep : pointMulLoop a b n ha hb (rem + 1) i =
        pointMulLoop a' b n ha' hb rem (i + 1) := by
      conv => lhs; unfold pointMulLoop
      simp only [hi, ↓reduceDIte]
      subst ha'Eq; rfl
    have ha'_eq : a'[i]'(ha' ▸ hi) = Goldilocks.mul (a[i]'hia) (b[i]'hib) := by
      rw [arr_get_congr_coll ha'Eq, arr_get_set_self]
    have ha'_ne : ∀ (p : Nat) (hp : p < n), p ≠ i → a'[p]'(ha' ▸ hp) = a[p]'(ha ▸ hp) :=
      fun p hp hne => by rw [arr_get_congr_coll ha'Eq, arr_get_set_ne (Ne.symm hne)]
    have ih := pointMulLoop_get b n hb rem (i + 1) a' ha' (by omega) idx hidx
    by_cases hge : i ≤ idx
    · rw [ite_eq_left hge, arr_get_congr_coll hstep]
      by_cases heq : idx = i
      · subst idx
        rw [ite_eq_right (by omega)] at ih
        rw [ih, ha'_eq]
      · rw [ite_eq_left (by omega)] at ih
        rw [ih, ha'_ne idx hidx heq]
    · rw [ite_eq_right hge, arr_get_congr_coll hstep]
      rw [ite_eq_right (by omega)] at ih
      rw [ih, ha'_ne idx hidx (by omega)]

theorem pointwiseMul_get (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n)
    (i : Nat) (hi : i < (pointwiseMul a b n ha hb).size) :
    (pointwiseMul a b n ha hb)[i]'hi =
      Goldilocks.mul (a[i]'(ha ▸ (pointwiseMul_size a b n ha hb ▸ hi)))
        (b[i]'(hb ▸ (pointwiseMul_size a b n ha hb ▸ hi))) := by
  have h := pointMulLoop_get b n hb n 0 a ha (Nat.zero_add _) i (pointwiseMul_size a b n ha hb ▸ hi)
  rw [ite_eq_left (Nat.zero_le _)] at h
  exact h

/-- **Convolution theorem in DFT domain**: pointwise multiplication of DFTs equals the DFT of
cyclic convolution. -/
theorem dft_pointwise_mul (k : Nat) (ω : Goldilocks) (hω : IsPrimPow2Root k ω)
    (a b : Array Goldilocks) (ha : a.size = 2 ^ k) (hb : b.size = 2 ^ k) :
    pointwiseMul (dft ω a) (dft ω b) (2 ^ k) (by rw [dft_size, ha]) (by rw [dft_size, hb]) =
      dft ω (cyclicConv a b (2 ^ k) ha hb) := by
  let N := 2 ^ k
  apply Array.ext
  · rw [pointwiseMul_size, dft_size, cyclicConv_size]
  · intro j hj1 hj2
    have hjLt : j < N := by rw [pointwiseMul_size] at hj1; exact hj1
    rw [pointwiseMul_get]
    apply eq_of_toNat_eq (canonical_mul _ _) (dft_canonical _ _ _ hj2)
    rw [Goldilocks.toNat_mul, dft_get_toNat, dft_get_toNat, dft_get_toNat,
      dftVal_eq_of_size ha, dftVal_eq_of_size hb,
      dftVal_eq_of_size (cyclicConv_size a b N ha hb)]
    -- Expand product of two sums into double sum, then reindex `r ↦ (m + N - i) % N`.
    have hL : ((finSum N fun i =>
          if h : i < N then (a[i]'(ha ▸ h)).toNat * (ω.toNat ^ (i * j) % modulus) else 0) %
          modulus *
        ((finSum N fun r =>
          if h : r < N then (b[r]'(hb ▸ h)).toNat * (ω.toNat ^ (r * j) % modulus) else 0) %
          modulus)) % modulus =
        (finSum N fun i =>
          finSum N fun r =>
            if hi : i < N then
              if hr : r < N then
                (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat * ω.toNat ^ ((i + r) * j)
              else 0
            else 0) % modulus := by
      rw [← Nat.mul_mod, ← finSum_mul_right]
      apply finSum_congr
      intro i hi
      simp only [hi, ↓reduceDIte]
      rw [← finSum_mul_left]
      apply finSum_congr
      intro r hr
      simp only [hr, ↓reduceDIte]
      rw [Nat.add_mul, Nat.pow_add]
      have hrearr : ∀ u v x y : Nat,
          (u * (x % modulus)) * (v * (y % modulus)) % modulus = (u * v * (x * y)) % modulus :=
        fun u v x y => by
          rw [Nat.mul_mod (u * _), Nat.mul_mod u, Nat.mul_mod v, Nat.mod_mod, Nat.mod_mod,
            ← Nat.mul_mod u, ← Nat.mul_mod v, ← Nat.mul_mod]
          congr 1
          rw [Nat.mul_assoc u, Nat.mul_left_comm x v, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact hrearr _ _ _ _
    rw [hL]
    have hReidx : (finSum N fun i =>
          finSum N fun r =>
            if hi : i < N then
              if hr : r < N then
                (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat * ω.toNat ^ ((i + r) * j)
              else 0
            else 0) % modulus =
        (finSum N fun m =>
          finSum N fun i =>
            if hi : i < N then
              let r := (m + N - i) % N
              have hr : r < N := Nat.mod_lt _ (by omega)
              (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat * ω.toNat ^ (m * j)
            else 0) % modulus := by
      have hshift : (finSum N fun i =>
            finSum N fun r =>
              if hi : i < N then
                if hr : r < N then
                  (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat * ω.toNat ^ ((i + r) * j)
                else 0
              else 0) % modulus =
          (finSum N fun i =>
            finSum N fun m =>
              if hi : i < N then
                let r := (m + N - i) % N
                have hr : r < N := Nat.mod_lt _ (by omega)
                (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat * ω.toNat ^ (m * j)
              else 0) % modulus := by
        apply finSum_congr
        intro i hi
        rw [finSum_shift_mod hi]
        apply finSum_congr
        intro m hm
        have hr : (m + N - i) % N < N := Nat.mod_lt _ (Nat.two_pow_pos k)
        simp only [hi, hr, ↓reduceDIte]
        have hexp : (i + (m + N - i) % N) % N = m % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i + (m + N - i) = m + N by omega, Nat.add_mod_right]
        have hpow : ω.toNat ^ ((i + (m + N - i) % N) * j) % modulus =
            ω.toNat ^ (m * j) % modulus := by
          rw [isPrimPow2Root_pow_mod hω, isPrimPow2Root_pow_mod hω (m * j),
            Nat.mul_mod (i + _), hexp, ← Nat.mul_mod]
        rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      rw [hshift, finSum_swap]
    rw [hReidx]
    apply finSum_congr
    intro m hm
    simp only [hm, ↓reduceDIte]
    rw [cyclicConv_get_toNat, Nat.mod_mul_mod, Nat.mul_mod_mod, ← finSum_mul_right]
    apply finSum_congr
    intro i hi
    simp only [hi, ↓reduceDIte]

private theorem pointwiseMul_congr {a a' b b' : Array Goldilocks} {n : Nat}
    (ha : a.size = n) (ha' : a'.size = n) (hb : b.size = n) (hb' : b'.size = n)
    (h1 : a = a') (h2 : b = b') :
    pointwiseMul a b n ha hb = pointwiseMul a' b' n ha' hb' := by
  subst h1; subst h2; rfl

private theorem inttInPlace_congr {k : Nat} {a a' : Array Goldilocks}
    (ha : a.size = 2 ^ k) (ha' : a'.size = 2 ^ k) (h : a = a') :
    inttInPlace k a ha = inttInPlace k a' ha' := by
  subst h; rfl

/-- **Cyclic convolution via NTT**: pointwise multiplication in NTT domain followed by `inttInPlace`
equals exact cyclic convolution `cyclicConv a b` for all power-of-2 arrays (`k ≤ 32`). -/
theorem cyclicConv_ntt (k : Nat) (hk : k ≤ 32) (a b : Array Goldilocks)
    (ha : a.size = 2 ^ k) (hb : b.size = 2 ^ k) :
    let fa := nttInPlace k a ha
    let fb := nttInPlace k b hb
    let fc := pointwiseMul fa fb (2 ^ k) (nttInPlace_size k a ha) (nttInPlace_size k b hb)
    inttInPlace k fc (pointwiseMul_size fa fb (2 ^ k) _ _) = cyclicConv a b (2 ^ k) ha hb := by
  dsimp only
  have hconv : pointwiseMul (nttInPlace k a ha) (nttInPlace k b hb) (2 ^ k)
      (nttInPlace_size k a ha) (nttInPlace_size k b hb) =
      nttInPlace k (cyclicConv a b (2 ^ k) ha hb) (cyclicConv_size a b (2 ^ k) ha hb) := by
    have h1 := dft_pointwise_mul k (rootOfUnity k) (rootOfUnity_isPrim k hk) a b ha hb
    have hfa := nttInPlace_eq_dft k hk a ha
    have hfb := nttInPlace_eq_dft k hk b hb
    have hfc := nttInPlace_eq_dft k hk (cyclicConv a b (2 ^ k) ha hb)
      (cyclicConv_size a b (2 ^ k) ha hb)
    rw [hfc]
    exact (pointwiseMul_congr _ _ _ _ hfa hfb).trans h1
  have hrt := inttInPlace_nttInPlace k hk (cyclicConv a b (2 ^ k) ha hb)
    (cyclicConv_size a b (2 ^ k) ha hb)
  have hmap : (cyclicConv a b (2 ^ k) ha hb).map Goldilocks.canonicalize =
      cyclicConv a b (2 ^ k) ha hb := by
    apply Array.ext
    · rw [Array.size_map]
    · intro i hi1 hi2
      rw [Array.getElem_map]
      have hcan := cyclicConv_canonical a b (2 ^ k) ha hb i hi2
      exact eq_of_toNat_eq (canonical_canonicalize _) hcan (toNat_canonicalize _)
  rw [hmap] at hrt
  exact (inttInPlace_congr _ _ hconv).trans hrt

end IxMP.Field.Ntt

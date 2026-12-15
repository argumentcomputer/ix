import IxMP.Field.CosetNtt
import IxMP.Field.NttProof
import IxMP.Poly.StarkPolyProof

/-!
# Soundness Proofs for Coset-NTT, LDE & FRI-on-Coset (`IxMP.Field.CosetNttProof`)

Unifies `IxMP.Field.NttProof` and `IxMP.Poly.StarkPolyProof`:

- **DFT ↔ Horner bridge**:
  * `dft_eq_evalHorner`: `(dft ω a)[j] = evalHorner a.toList (powGL ω j)`.
- **Coset scaling & Coset-NTT / iNTT**:
  * `cosetScale_canonical`, `cosetScale_get`: `(cosetScale g a)[i] = a[i] · g^i mod p`.
  * `cosetNtt_eq_evalHorner`: `(cosetNtt k g ω a hsz)[j] = evalHorner a.toList (g · ω^j)`.
  * `cosetIntt_cosetNtt`: exact round-trip inverse on coset `g · H`.
- **Reed-Solomon Low-Degree Extension (LDE)**:
  * `evalHorner_zeroPad`, `lde_eq_evalHorner`: zero-padding preserves polynomial evaluation across
    the entire extended coset `g · H'`.
- **FRI-on-Coset Unification**:
  * `evalMixedHorner_split`, `evalMixedHorner_split_neg`, `evalHornerFp5_polyFold`.
  * `antipodal_coset_point`: `g · ω^(j + 2^(k-1)) = -(g · ω^j)`.
  * `friFold_on_coset`: folding antipodal Coset-NTT evaluations `(f(x_j), f(-x_j))` recovers
    `evalHornerFp5 (polyFold coeffs.toList alpha) (Fp5.ofBase (x_j²))` exactly.
-/

set_option autoImplicit false

namespace IxMP.Field.CosetNtt

open IxMP.Field
open IxMP.Poly.StarkPoly

/-! ## Modular Arithmetic & `finSum` Helpers -/

private theorem finSum_congr_len {n m : Nat} {f g : Nat → Nat} (hnm : n = m)
    (h : ∀ i, i < m → f i % Goldilocks.modulus = g i % Goldilocks.modulus) :
    Ntt.finSum n f % Goldilocks.modulus = Ntt.finSum m g % Goldilocks.modulus := by
  subst hnm
  exact Ntt.finSum_congr h

private theorem finSum_cons_split {n : Nat} (f : Nat → Nat) :
    Ntt.finSum (n + 1) f = f 0 + Ntt.finSum n (fun i => f (i + 1)) := by
  have h := Ntt.finSum_add_split 1 n f
  have h1 : Ntt.finSum 1 f = f 0 := by
    rw [show (1 : Nat) = 0 + 1 from rfl, Ntt.finSum_succ, Ntt.finSum_zero, Nat.zero_add]
  rw [Nat.add_comm 1 n, h1] at h
  rw [h]
  congr 1
  apply Ntt.finSum_eq_of_eq
  intro i _
  rw [Nat.add_comm 1 i]

private theorem mul_mod_strip_mid (a x y p : Nat) :
    a * (x % p) * y % p = a * (x * y) % p := by
  rw [Nat.mul_assoc, Nat.mul_mod a, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem evalPolySumFrom_eq_finSum (x : Nat) :
    ∀ (k : Nat) (l : List Nat),
      evalPolySumFrom x k l =
        (Ntt.finSum l.length fun i =>
          if h : i < l.length then l[i]'h * x ^ (k + i) else 0) % Goldilocks.modulus
  | _, [] => rfl
  | k, c :: rest => by
    unfold evalPolySumFrom
    rw [evalPolySumFrom_eq_finSum x (k + 1) rest, Nat.add_mod_mod]
    have hsplit := finSum_cons_split (n := rest.length) (fun i =>
      if h : i < (c :: rest).length then (c :: rest)[i]'h * x ^ (k + i) else 0)
    change _ = (Ntt.finSum (rest.length + 1) _) % Goldilocks.modulus
    rw [hsplit]
    have h0 : 0 < (c :: rest).length := Nat.succ_pos _
    simp only [h0, ↓reduceDIte, List.getElem_cons_zero, Nat.add_zero]
    rw [Nat.add_mod (c * x ^ k), Nat.add_mod (c * x ^ k)]
    congr 1
    congr 1
    apply Ntt.finSum_congr
    intro i hi
    have hi' : i + 1 < (c :: rest).length := Nat.succ_lt_succ hi
    simp only [hi, hi', ↓reduceDIte, List.getElem_cons_succ]
    rw [show k + (i + 1) = k + 1 + i by omega]

private theorem evalHorner_array_toNat (a : Array Goldilocks) (x : Goldilocks) :
    (evalHorner a.toList x).toNat =
      (Ntt.finSum a.size fun i =>
        if h : i < a.size then (a[i]'h).toNat * x.toNat ^ i else 0) % Goldilocks.modulus := by
  rw [evalHorner_toNat, evalPolyDirect, evalPolySumFrom_eq_finSum]
  apply finSum_congr_len (by simp)
  intro i hi
  have hi' : i < (a.toList.map Goldilocks.toNat).length := by simp; exact hi
  simp only [hi, hi', ↓reduceDIte, List.getElem_map, Array.getElem_toList, Nat.zero_add]

/-! ## DFT ↔ `evalHorner` Bridge -/

/-- The `j`-th entry of `dft ω a` equals the Horner evaluation of polynomial `a` at `ω^j`. -/
theorem dft_eq_evalHorner (ω : Goldilocks) (a : Array Goldilocks)
    (j : Nat) (hj : j < (Ntt.dft ω a).size) :
    (Ntt.dft ω a)[j]'hj = evalHorner a.toList (powGL ω j) := by
  apply Goldilocks.eq_of_toNat_eq (Ntt.dft_canonical ω a j hj) (evalHorner_canonical _ _)
  rw [Ntt.dft_get_toNat, evalHorner_array_toNat]
  unfold Ntt.dftVal
  apply Ntt.finSum_congr
  intro i hi
  simp only [hi, ↓reduceDIte, powGL, Goldilocks.toNat_pow]
  rw [Nat.mul_mod_mod]
  symm
  rw [Nat.mul_mod (a[i]'hi).toNat, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm j i,
    ← Nat.mul_mod]

/-! ## Coset Scaling Soundness -/

private theorem cosetScaleLoop_zero (g : Goldilocks) (a : Array Goldilocks) (n : Nat)
    (hsz : a.size = n) (i : Nat) (cur : Goldilocks) :
    cosetScaleLoop g a n hsz 0 i cur = a := rfl

private theorem cosetScaleLoop_get (g : Goldilocks) (n : Nat) :
    ∀ (rem i : Nat) (cur : Goldilocks) (a : Array Goldilocks) (hsz : a.size = n),
      i + rem = n →
      cur.toNat = g.toNat ^ i % Goldilocks.modulus →
      ∀ (idx : Nat) (hidx : idx < n),
        if i ≤ idx then
          ((cosetScaleLoop g a n hsz rem i cur)[idx]'(by
              rw [cosetScaleLoop_size]; exact hidx)).Canonical ∧
          ((cosetScaleLoop g a n hsz rem i cur)[idx]'(by
              rw [cosetScaleLoop_size]; exact hidx)).toNat =
            (a[idx]'(hsz ▸ hidx)).toNat * g.toNat ^ idx % Goldilocks.modulus
        else
          (cosetScaleLoop g a n hsz rem i cur)[idx]'(by
              rw [cosetScaleLoop_size]; exact hidx) =
            a[idx]'(hsz ▸ hidx)
  | 0, i, cur, a, hsz, hsum, _, idx, hidx => by
    rw [ite_eq_right (by omega)]
    exact Ntt.arr_get_congr_coll (cosetScaleLoop_zero g a n hsz i cur) _
  | rem + 1, i, cur, a, hsz, hsum, hcur, idx, hidx => by
    have hi : i < n := by omega
    have hi' : i < a.size := hsz ▸ hi
    obtain ⟨a', ha'⟩ : ∃ v, v = a.set i (Goldilocks.mul (a[i]'hi') cur) hi' := ⟨_, rfl⟩
    obtain ⟨cur', hcur'⟩ : ∃ v, v = Goldilocks.mul cur g := ⟨_, rfl⟩
    have hsz' : a'.size = n := by rw [ha', Array.size_set, hsz]
    have hstep : cosetScaleLoop g a n hsz (rem + 1) i cur =
        cosetScaleLoop g a' n hsz' rem (i + 1) cur' := by
      conv => lhs; unfold cosetScaleLoop
      simp only [hi, ↓reduceDIte]
      subst hcur'; subst ha'; rfl
    have ha'_eq : a'[i]'(hsz' ▸ hi) = Goldilocks.mul (a[i]'hi') cur := by
      rw [Ntt.arr_get_congr_coll ha', Ntt.arr_get_set_self]
    have ha'_ne : ∀ (p : Nat) (hp : p < n), p ≠ i → a'[p]'(hsz' ▸ hp) = a[p]'(hsz ▸ hp) :=
      fun p hp hne => by rw [Ntt.arr_get_congr_coll ha', Ntt.arr_get_set_ne (Ne.symm hne)]
    have hcur'Nat : cur'.toNat = g.toNat ^ (i + 1) % Goldilocks.modulus := by
      rw [hcur', Goldilocks.toNat_mul, hcur, Nat.mod_mul_mod, ← Nat.pow_succ]
    have ih := cosetScaleLoop_get g n rem (i + 1) cur' a' hsz' (by omega) hcur'Nat idx hidx
    by_cases hge : i ≤ idx
    · rw [ite_eq_left hge, Ntt.arr_get_congr_coll hstep]
      by_cases heq : idx = i
      · subst idx
        rw [ite_eq_right (by omega)] at ih
        rw [ih, ha'_eq]
        refine ⟨Goldilocks.canonical_mul _ _, ?_⟩
        rw [Goldilocks.toNat_mul, hcur, Nat.mul_mod_mod]
      · rw [ite_eq_left (by omega)] at ih
        rw [ha'_ne idx hidx heq] at ih
        exact ih
    · rw [ite_eq_right hge, Ntt.arr_get_congr_coll hstep]
      rw [ite_eq_right (by omega)] at ih
      rw [ih, ha'_ne idx hidx (by omega)]

theorem cosetScale_canonical (g : Goldilocks) (a : Array Goldilocks)
    (i : Nat) (hi : i < (cosetScale g a).size) :
    ((cosetScale g a)[i]'hi).Canonical := by
  have h1 : Goldilocks.one.toNat = g.toNat ^ 0 % Goldilocks.modulus := by
    rw [Goldilocks.toNat_one, Nat.pow_zero, Nat.mod_eq_of_lt (by decide : 1 < Goldilocks.modulus)]
  have h := cosetScaleLoop_get g a.size a.size 0 Goldilocks.one a rfl (Nat.zero_add _)
    h1 i (cosetScale_size g a ▸ hi)
  rw [ite_eq_left (Nat.zero_le _)] at h
  exact h.1

theorem cosetScale_get (g : Goldilocks) (a : Array Goldilocks)
    (i : Nat) (hi : i < (cosetScale g a).size) :
    ((cosetScale g a)[i]'hi).toNat =
      (a[i]'(cosetScale_size g a ▸ hi)).toNat * g.toNat ^ i % Goldilocks.modulus := by
  have h1 : Goldilocks.one.toNat = g.toNat ^ 0 % Goldilocks.modulus := by
    rw [Goldilocks.toNat_one, Nat.pow_zero, Nat.mod_eq_of_lt (by decide : 1 < Goldilocks.modulus)]
  have h := cosetScaleLoop_get g a.size a.size 0 Goldilocks.one a rfl (Nat.zero_add _)
    h1 i (cosetScale_size g a ▸ hi)
  rw [ite_eq_left (Nat.zero_le _)] at h
  exact h.2

/-! ## Coset-NTT Evaluation & Round-Trip Inversion -/

/-- **Coset-NTT evaluation theorem**: for a primitive `2^k`-th root `ω`, `(cosetNtt k g ω a)[j]`
equals the exact Horner evaluation of polynomial `a` at the coset point `g · ω^j`. -/
theorem cosetNtt_eq_evalHorner (k : Nat) (g ω : Goldilocks) (hω : Ntt.IsPrimPow2Root k ω)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ k)
    (j : Nat) (hj : j < (cosetNtt k g ω a hsz).size) :
    (cosetNtt k g ω a hsz)[j]'hj = evalHorner a.toList (Goldilocks.mul g (powGL ω j)) := by
  have hcore : cosetNtt k g ω a hsz = Ntt.dft ω (cosetScale g a) :=
    Ntt.nttCore_eq_dft k ω hω (cosetScale g a) (by rw [cosetScale_size, hsz])
  rw [Ntt.arr_get_congr_coll hcore]
  apply Goldilocks.eq_of_toNat_eq (Ntt.dft_canonical _ _ _ _) (evalHorner_canonical _ _)
  rw [Ntt.dft_get_toNat, evalHorner_array_toNat]
  unfold Ntt.dftVal
  apply finSum_congr_len (cosetScale_size g a)
  intro i hi
  have hi' : i < (cosetScale g a).size := by rw [cosetScale_size]; exact hi
  simp only [hi, hi', ↓reduceDIte]
  rw [cosetScale_get g a i hi', Goldilocks.toNat_mul, powGL, Goldilocks.toNat_pow]
  rw [← Nat.mul_mod, Nat.mul_assoc]
  symm
  rw [Nat.mul_mod (a[i]'hi).toNat, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod (g.toNat ^ i),
    ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm j i, ← Nat.mul_mod (g.toNat ^ i),
    ← Nat.mul_mod (a[i]'hi).toNat]

private theorem toNat_eq_inv_of_mul_mod {a b : Goldilocks}
    (hab : (a.toNat * b.toNat) % Goldilocks.modulus = 1) :
    b.toNat = (Goldilocks.inv a).toNat := by
  have haNe : a.toNat ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul, Nat.zero_mod] at hab; cases hab
  have hinv : ((Goldilocks.inv a).toNat * a.toNat) % Goldilocks.modulus = 1 := by
    have h := congrArg Goldilocks.toNat (Goldilocks.inv_mul_cancel haNe)
    rwa [Goldilocks.toNat_mul, Goldilocks.toNat_one] at h
  calc b.toNat
    _ = (1 * b.toNat) % Goldilocks.modulus := by
        rw [Nat.one_mul, Nat.mod_eq_of_lt (Goldilocks.toNat_lt b)]
    _ = (((Goldilocks.inv a).toNat * a.toNat) % Goldilocks.modulus * b.toNat) %
          Goldilocks.modulus := by rw [hinv]
    _ = ((Goldilocks.inv a).toNat * (a.toNat * b.toNat)) % Goldilocks.modulus := by
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
    _ = ((Goldilocks.inv a).toNat * ((a.toNat * b.toNat) % Goldilocks.modulus)) %
          Goldilocks.modulus := by rw [Nat.mul_mod_mod]
    _ = (Goldilocks.inv a).toNat := by
        rw [hab, Nat.mul_one, Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

private theorem isPrimPow2Root_of_mul_inv {k : Nat} {ω ωInv : Goldilocks}
    (hω : Ntt.IsPrimPow2Root k ω)
    (hωMul : (ω.toNat * ωInv.toNat) % Goldilocks.modulus = 1) :
    Ntt.IsPrimPow2Root k ωInv := by
  have heq := toNat_eq_inv_of_mul_mod hωMul
  have hinv := Ntt.isPrimPow2Root_inv hω
  unfold Ntt.IsPrimPow2Root at hinv ⊢
  rw [heq]
  exact hinv

private theorem inttCore_nttCore (k : Nat) (ω ωInv invN : Goldilocks)
    (hω : Ntt.IsPrimPow2Root k ω)
    (hωMul : (ω.toNat * ωInv.toNat) % Goldilocks.modulus = 1)
    (hNinv : (2 ^ k * invN.toNat) % Goldilocks.modulus = 1)
    (b : Array Goldilocks) (hsz : b.size = 2 ^ k) :
    Ntt.scaleInPlace invN
      (Ntt.nttCore k ωInv (Ntt.nttCore k ω b hsz) (Ntt.nttCore_size k ω b hsz)) =
      b.map Goldilocks.canonicalize := by
  have hωInv : Ntt.IsPrimPow2Root k ωInv := isPrimPow2Root_of_mul_inv hω hωMul
  apply Array.ext
  · rw [Ntt.scaleInPlace_size, Ntt.nttCore_size, Array.size_map, hsz]
  · intro m hm1 hm2
    have hmLt : m < 2 ^ k := by rw [Ntt.scaleInPlace_size, Ntt.nttCore_size] at hm1; exact hm1
    rw [Ntt.scaleInPlace_get, Array.getElem_map]
    apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul _ _)
      (Goldilocks.canonical_canonicalize _)
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]
    have hcoreEq : Ntt.nttCore k ωInv (Ntt.nttCore k ω b hsz) (Ntt.nttCore_size k ω b hsz) =
        Ntt.dft ωInv (Ntt.dft ω b) := by
      rw [Ntt.nttCore_eq_dft k ωInv hωInv, Ntt.nttCore_eq_dft k ω hω b hsz]
    rw [Ntt.arr_get_congr_coll hcoreEq, Ntt.dft_get_toNat,
      Ntt.dftVal_eq_of_size (by rw [Ntt.dft_size, hsz])]
    have hinner : (Ntt.finSum (2 ^ k) fun j =>
          if h : j < 2 ^ k then
            ((Ntt.dft ω b)[j]'(by rw [Ntt.dft_size, hsz]; exact h)).toNat *
              (ωInv.toNat ^ (j * m) % Goldilocks.modulus)
          else 0) % Goldilocks.modulus =
        (Ntt.finSum (2 ^ k) fun i =>
          if hi : i < 2 ^ k then
            (b[i]'(hsz ▸ hi)).toNat *
              Ntt.finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
          else 0) % Goldilocks.modulus := by
      have h1 : (Ntt.finSum (2 ^ k) fun j =>
            if h : j < 2 ^ k then
              ((Ntt.dft ω b)[j]'(by rw [Ntt.dft_size, hsz]; exact h)).toNat *
                (ωInv.toNat ^ (j * m) % Goldilocks.modulus)
            else 0) % Goldilocks.modulus =
          (Ntt.finSum (2 ^ k) fun j =>
            Ntt.finSum (2 ^ k) fun i =>
              if hi : i < 2 ^ k then
                (b[i]'(hsz ▸ hi)).toNat * (ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
              else 0) % Goldilocks.modulus := by
        apply Ntt.finSum_congr
        intro j hj
        simp only [hj, ↓reduceDIte]
        rw [Ntt.dft_get_toNat, Ntt.dftVal_eq_of_size hsz, Nat.mod_mul_mod, Nat.mul_mod_mod,
          ← Ntt.finSum_mul_right]
        apply Ntt.finSum_congr
        intro i hi
        simp only [hi, ↓reduceDIte]
        exact mul_mod_strip_mid _ _ _ _
      rw [h1, Ntt.finSum_swap]
      apply Ntt.finSum_congr
      intro i hi
      simp only [hi, ↓reduceDIte]
      rw [Ntt.finSum_mul_left]
    rw [hinner]
    have horth : ∀ i, i < 2 ^ k →
        Ntt.finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m)) %
            Goldilocks.modulus =
          if i = m then 2 ^ k % Goldilocks.modulus else 0 := by
      intro i hi
      have hprod : ∀ j, (ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m)) % Goldilocks.modulus =
          ω.toNat ^ (((i + 2 ^ k - m) % 2 ^ k) * j) % Goldilocks.modulus := fun j => by
        let d := (i + 2 ^ k - m) % 2 ^ k
        have hmod : (d * j + m * j) % 2 ^ k = (i * j) % 2 ^ k := by
          rw [← Nat.add_mul, Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : (i + 2 ^ k - m + m) % 2 ^ k = i % 2 ^ k := by
            rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right]
          rw [heq, ← Nat.mul_mod]
        have hpowEq : ω.toNat ^ (i * j) % Goldilocks.modulus =
            (ω.toNat ^ (d * j) * ω.toNat ^ (m * j)) % Goldilocks.modulus := by
          rw [← Nat.pow_add, Ntt.isPrimPow2Root_pow_mod hω (i * j),
            Ntt.isPrimPow2Root_pow_mod hω (d * j + m * j), hmod]
        rw [Nat.mul_mod, hpowEq, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm j m]
        have hcancel : (ω.toNat ^ (m * j) * ωInv.toNat ^ (m * j)) % Goldilocks.modulus = 1 := by
          rw [← Nat.mul_pow, Nat.pow_mod, hωMul, Nat.one_pow,
            Nat.mod_eq_of_lt (by decide : 1 < Goldilocks.modulus)]
        rw [Nat.mul_mod (ω.toNat ^ (d * j)), hcancel, Nat.mul_one, Nat.mod_mod]
      rw [Ntt.finSum_congr (fun j _ => hprod j)]
      by_cases him : i = m
      · subst him
        rw [ite_eq_left rfl]
        have hd0 : (i + 2 ^ k - i) % 2 ^ k = 0 := by
          rw [show i + 2 ^ k - i = 2 ^ k by omega, Nat.mod_self]
        rw [hd0]
        have hones : Ntt.finSum (2 ^ k) (fun j => ω.toNat ^ (0 * j)) = 2 ^ k := by
          have : ∀ t, Ntt.finSum t (fun _ => 1) = t := fun t => by
            induction t with
            | zero => rfl
            | succ t iht => rw [Ntt.finSum_succ, iht]
          rw [Ntt.finSum_eq_of_eq (g := fun _ => 1) (fun j _ => by simp), this]
        rw [hones]
      · rw [ite_eq_right him]
        have hd0 : 0 < (i + 2 ^ k - m) % 2 ^ k := by
          by_cases hgt : m < i
          · rw [show i + 2 ^ k - m = (i - m) + 2 ^ k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact Ntt.geom_sum_mod hω hd0 (Nat.mod_lt _ (Nat.two_pow_pos k))
    have hsingle : (Ntt.finSum (2 ^ k) fun i =>
          if hi : i < 2 ^ k then
            (b[i]'(hsz ▸ hi)).toNat *
              Ntt.finSum (2 ^ k) (fun j => ω.toNat ^ (i * j) * ωInv.toNat ^ (j * m))
          else 0) % Goldilocks.modulus =
        ((b[m]'(hsz ▸ hmLt)).toNat * 2 ^ k) % Goldilocks.modulus := by
      rw [Ntt.finSum_single (k := m) hmLt]
      · simp only [hmLt, ↓reduceDIte]
        rw [Nat.mul_mod, horth m hmLt, ite_eq_left rfl, Nat.mod_mul_mod, Nat.mul_mod_mod]
      · intro i hi hne
        simp only [hi, ↓reduceDIte]
        rw [Nat.mul_mod, horth i hi, ite_eq_right hne, Nat.mul_zero, Nat.zero_mod]
    rw [hsingle, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod (b[m]'(hsz ▸ hmLt)).toNat,
      hNinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

/-- **Coset-NTT exact round-trip inverse theorem**: `cosetIntt (cosetNtt a) = a.map canonicalize`
whenever `g · gInv ≡ 1`, `ω · ωInv ≡ 1`, and `2^k · invN ≡ 1 (mod p)`. -/
theorem cosetIntt_cosetNtt (k : Nat) (g gInv ω ωInv invN : Goldilocks)
    (hω : Ntt.IsPrimPow2Root k ω)
    (hgMul : (g.toNat * gInv.toNat) % Goldilocks.modulus = 1)
    (hωMul : (ω.toNat * ωInv.toNat) % Goldilocks.modulus = 1)
    (hNinv : (2 ^ k * invN.toNat) % Goldilocks.modulus = 1)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    cosetIntt k gInv ωInv invN (cosetNtt k g ω a hsz) (cosetNtt_size k g ω a hsz) =
      a.map Goldilocks.canonicalize := by
  unfold cosetIntt cosetNtt
  rw [inttCore_nttCore k ω ωInv invN hω hωMul hNinv (cosetScale g a) (by rw [cosetScale_size, hsz])]
  apply Array.ext
  · rw [cosetScale_size, Array.size_map, cosetScale_size, Array.size_map]
  · intro i hi1 hi2
    have hiA : i < a.size := by rw [Array.size_map] at hi2; exact hi2
    apply Goldilocks.eq_of_toNat_eq (cosetScale_canonical _ _ i hi1)
      (by rw [Array.getElem_map]; exact Goldilocks.canonical_canonicalize _)
    rw [cosetScale_get, Array.getElem_map, Array.getElem_map, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_canonicalize, cosetScale_get, Nat.mod_mul_mod, Nat.mul_assoc,
      ← Nat.mul_pow, Nat.mul_mod (a[i]'hiA).toNat, Nat.pow_mod, hgMul, Nat.one_pow,
      Nat.mod_eq_of_lt (by decide : 1 < Goldilocks.modulus), Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

/-! ## Reed-Solomon Low-Degree Extension (LDE) Soundness -/

/-- Zero-padding a coefficient array to any length `≥ coeffs.size` preserves polynomial evaluation
at every point `x`. -/
theorem evalHorner_zeroPad (coeffs : Array Goldilocks) (targetSize : Nat)
    (hle : coeffs.size ≤ targetSize) (x : Goldilocks) :
    evalHorner (zeroPad coeffs targetSize).toList x = evalHorner coeffs.toList x := by
  apply Goldilocks.eq_of_toNat_eq (evalHorner_canonical _ _) (evalHorner_canonical _ _)
  rw [evalHorner_array_toNat, evalHorner_array_toNat]
  let f : Nat → Nat := fun i =>
    if h : i < (zeroPad coeffs targetSize).size then
      ((zeroPad coeffs targetSize)[i]'h).toNat * x.toNat ^ i
    else 0
  have hsz : (zeroPad coeffs targetSize).size = coeffs.size + (targetSize - coeffs.size) := by
    rw [zeroPad_size]; omega
  change (Ntt.finSum (zeroPad coeffs targetSize).size f) % Goldilocks.modulus = _
  rw [congrArg (fun n => Ntt.finSum n f) hsz, Ntt.finSum_add_split]
  have htail : Ntt.finSum (targetSize - coeffs.size) (fun t => f (coeffs.size + t)) = 0 := by
    rw [← Ntt.finSum_const_zero (targetSize - coeffs.size)]
    apply Ntt.finSum_eq_of_eq
    intro t ht
    have hlt : coeffs.size + t < (zeroPad coeffs targetSize).size := by rw [zeroPad_size]; omega
    have hnot : ¬ (coeffs.size + t < coeffs.size) := by omega
    simp only [f, hlt, ↓reduceDIte, zeroPad_get, hnot, Goldilocks.toNat_zero, Nat.zero_mul]
  rw [htail, Nat.add_zero]
  apply Ntt.finSum_congr
  intro i hi
  have hi' : i < (zeroPad coeffs targetSize).size := by rw [zeroPad_size]; omega
  simp only [f, hi, hi', ↓reduceDIte, zeroPad_get]

/-- **Reed-Solomon Codeword Theorem**: every entry `j < 2^(k + blowupLog)` of
`lowDegreeExtend k blowupLog g ωExt coeffs hsz` equals the exact polynomial evaluation
`evalHorner coeffs.toList (g · ωExt^j)`. -/
theorem lde_eq_evalHorner (k blowupLog : Nat) (g ωExt : Goldilocks)
    (hωExt : Ntt.IsPrimPow2Root (k + blowupLog) ωExt)
    (coeffs : Array Goldilocks) (hsz : coeffs.size = 2 ^ k)
    (j : Nat) (hj : j < (lowDegreeExtend k blowupLog g ωExt coeffs hsz).size) :
    (lowDegreeExtend k blowupLog g ωExt coeffs hsz)[j]'hj =
      evalHorner coeffs.toList (Goldilocks.mul g (powGL ωExt j)) := by
  unfold lowDegreeExtend at hj ⊢
  rw [cosetNtt_eq_evalHorner (k + blowupLog) g ωExt hωExt _ _ j hj]
  have hle : coeffs.size ≤ 2 ^ (k + blowupLog) := by
    rw [hsz]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right k blowupLog)
  exact evalHorner_zeroPad coeffs (2 ^ (k + blowupLog)) hle _

/-! ## Even/Odd Split & Grand Unification (`friFold_on_coset`) -/

private theorem gl_canonicalize_of_canonical {a : Goldilocks} (ha : a.Canonical) :
    a.canonicalize = a :=
  Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_canonicalize a) ha
    (Goldilocks.toNat_canonicalize a)

private theorem fp5_canonicalize_of_canonical {a : Fp5} (ha : a.Canonical) :
    a.canonicalize = a := by
  unfold Fp5.canonicalize
  cases a with | mk c0 c1 c2 c3 c4 =>
    dsimp only
    rw [gl_canonicalize_of_canonical ha.1, gl_canonicalize_of_canonical ha.2.1,
      gl_canonicalize_of_canonical ha.2.2.1, gl_canonicalize_of_canonical ha.2.2.2.1,
      gl_canonicalize_of_canonical ha.2.2.2.2]

private theorem fp5_add_eq_zero_imp_eq_neg {a b : Fp5} (hb : b.Canonical)
    (h : Fp5.add a b = Fp5.zero) : b = Fp5.neg a := by
  calc b
    _ = Fp5.canonicalize b := (fp5_canonicalize_of_canonical hb).symm
    _ = Fp5.add Fp5.zero b := (Fp5.zero_add b).symm
    _ = Fp5.add (Fp5.add (Fp5.neg a) a) b := by
        rw [Fp5.add_comm (Fp5.neg a), Fp5.add_neg_cancel]
    _ = Fp5.add (Fp5.neg a) (Fp5.add a b) := Fp5.add_assoc _ _ _
    _ = Fp5.add (Fp5.neg a) Fp5.zero := by rw [h]
    _ = Fp5.canonicalize (Fp5.neg a) := Fp5.add_zero _
    _ = Fp5.neg a := fp5_canonicalize_of_canonical (Fp5.canonical_neg a)

private theorem fp5_neg_mul (a b : Fp5) : Fp5.mul (Fp5.neg a) b = Fp5.neg (Fp5.mul a b) :=
  fp5_add_eq_zero_imp_eq_neg (Fp5.canonical_mul _ _)
    (by rw [← Fp5.add_mul, Fp5.add_neg_cancel, Fp5.zero_mul])

private theorem fp5_mul_neg (a b : Fp5) : Fp5.mul a (Fp5.neg b) = Fp5.neg (Fp5.mul a b) := by
  rw [Fp5.mul_comm, fp5_neg_mul, Fp5.mul_comm]

private theorem fp5_neg_neg_of_canonical {a : Fp5} (ha : a.Canonical) :
    Fp5.neg (Fp5.neg a) = a :=
  (fp5_add_eq_zero_imp_eq_neg ha (by rw [Fp5.add_comm, Fp5.add_neg_cancel])).symm

private theorem fp5_neg_mul_neg (a b : Fp5) :
    Fp5.mul (Fp5.neg a) (Fp5.neg b) = Fp5.mul a b := by
  rw [fp5_neg_mul, fp5_mul_neg, fp5_neg_neg_of_canonical (Fp5.canonical_mul a b)]

private theorem fp5_ofBase_mul_ofBase (a b : Goldilocks) :
    Fp5.ofBase (Goldilocks.mul a b) = Fp5.mul (Fp5.ofBase a) (Fp5.ofBase b) := by
  rw [Fp5.ofBase_mul]
  apply Fp5.ext_of_toNat (Fp5.canonical_ofBase _) (Fp5.canonical_mulBase _ _)
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_canonicalize]
  all_goals
    unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero]; rfl

private theorem fp5_ofBase_neg (a : Goldilocks) :
    Fp5.ofBase (Goldilocks.neg a) = Fp5.neg (Fp5.ofBase a) := by
  apply Fp5.ext_of_toNat (Fp5.canonical_ofBase _) (Fp5.canonical_neg _)
  · unfold Fp5.ofBase Fp5.neg; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_neg, Goldilocks.toNat_neg,
      Goldilocks.toNat_canonicalize]
  all_goals
    unfold Fp5.ofBase Fp5.neg; dsimp only
    rw [Goldilocks.toNat_neg, Goldilocks.toNat_zero, Nat.sub_zero, Nat.mod_self]

/-- **Even/odd decomposition**: `f(x) = f_even(x²) + x · f_odd(x²)` over `Fp5`. -/
theorem evalMixedHorner_split (cs : List Goldilocks) (x : Fp5) :
    evalMixedHorner cs x =
      Fp5.add (evalMixedHorner (polyEven cs) (Fp5.mul x x))
        (Fp5.mul x (evalMixedHorner (polyOdd cs) (Fp5.mul x x))) := by
  match cs with
  | [] =>
    simp only [polyEven, polyOdd, evalMixedHorner, Fp5.mul_zero, Fp5.add_zero]
    exact (fp5_canonicalize_of_canonical Fp5.canonical_zero).symm
  | [c0] =>
    simp only [polyEven, polyOdd, evalMixedHorner, Fp5.mul_zero, Fp5.add_zero]
    rw [fp5_canonicalize_of_canonical (Fp5.canonical_ofBase c0),
      fp5_canonicalize_of_canonical (Fp5.canonical_ofBase c0)]
  | c0 :: c1 :: rest =>
    simp only [polyEven, polyOdd, evalMixedHorner]
    rw [evalMixedHorner_split rest x]
    obtain ⟨E, hE⟩ : ∃ v, v = evalMixedHorner (polyEven rest) (Fp5.mul x x) := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ v, v = evalMixedHorner (polyOdd rest) (Fp5.mul x x) := ⟨_, rfl⟩
    rw [← hE, ← hO]
    have hcube : Fp5.mul (Fp5.mul x x) (Fp5.mul x O) = Fp5.mul x (Fp5.mul (Fp5.mul x x) O) := by
      rw [← Fp5.mul_assoc (Fp5.mul x x) x O, Fp5.mul_assoc x x x, Fp5.mul_assoc x (Fp5.mul x x) O]
    rw [Fp5.mul_add x (Fp5.ofBase c1), ← Fp5.mul_assoc x x (Fp5.add E (Fp5.mul x O)),
      Fp5.mul_add (Fp5.mul x x) E (Fp5.mul x O), hcube, Fp5.mul_add x (Fp5.ofBase c1),
      Fp5.add_assoc (Fp5.ofBase c0), ← Fp5.add_assoc (Fp5.mul x (Fp5.ofBase c1)),
      Fp5.add_comm (Fp5.mul x (Fp5.ofBase c1)) (Fp5.mul (Fp5.mul x x) E),
      Fp5.add_assoc (Fp5.mul (Fp5.mul x x) E), ← Fp5.add_assoc (Fp5.ofBase c0)]

/-- **Antipodal even/odd decomposition**: `f(-x) = f_even(x²) - x · f_odd(x²)` over `Fp5`. -/
theorem evalMixedHorner_split_neg (cs : List Goldilocks) (x : Fp5) :
    evalMixedHorner cs (Fp5.neg x) =
      Fp5.sub (evalMixedHorner (polyEven cs) (Fp5.mul x x))
        (Fp5.mul x (evalMixedHorner (polyOdd cs) (Fp5.mul x x))) := by
  rw [evalMixedHorner_split cs (Fp5.neg x), fp5_neg_mul_neg, fp5_neg_mul, Fp5.sub_eq_add_neg]

/-- **Folded polynomial evaluation**:
`evalHornerFp5 (polyFold cs α) y = f_even(y) + α · f_odd(y)`. -/
theorem evalHornerFp5_polyFold (cs : List Goldilocks) (alpha y : Fp5) :
    evalHornerFp5 (polyFold cs alpha) y =
      Fp5.add (evalMixedHorner (polyEven cs) y)
        (Fp5.mul alpha (evalMixedHorner (polyOdd cs) y)) := by
  match cs with
  | [] =>
    simp only [polyFold, polyEven, polyOdd, evalHornerFp5, evalMixedHorner, Fp5.mul_zero,
      Fp5.add_zero]
    exact (fp5_canonicalize_of_canonical Fp5.canonical_zero).symm
  | [c0] =>
    simp only [polyFold, polyEven, polyOdd, evalHornerFp5, evalMixedHorner, Fp5.mul_zero,
      Fp5.add_zero]
    rw [fp5_canonicalize_of_canonical (Fp5.canonical_ofBase c0),
      fp5_canonicalize_of_canonical (Fp5.canonical_ofBase c0)]
  | c0 :: c1 :: rest =>
    simp only [polyFold, polyEven, polyOdd, evalHornerFp5, evalMixedHorner]
    rw [evalHornerFp5_polyFold rest alpha y]
    obtain ⟨E, hE⟩ : ∃ v, v = evalMixedHorner (polyEven rest) y := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ v, v = evalMixedHorner (polyOdd rest) y := ⟨_, rfl⟩
    rw [← hE, ← hO]
    have hcomm : Fp5.mul y (Fp5.mul alpha O) = Fp5.mul alpha (Fp5.mul y O) := by
      rw [← Fp5.mul_assoc y alpha O, Fp5.mul_comm y alpha, Fp5.mul_assoc]
    rw [Fp5.mul_add y E (Fp5.mul alpha O), hcomm, Fp5.mul_add alpha (Fp5.ofBase c1),
      Fp5.add_assoc (Fp5.ofBase c0), ← Fp5.add_assoc (Fp5.mul alpha (Fp5.ofBase c1)),
      Fp5.add_comm (Fp5.mul alpha (Fp5.ofBase c1)) (Fp5.mul y E),
      Fp5.add_assoc (Fp5.mul y E), ← Fp5.add_assoc (Fp5.ofBase c0)]

private theorem mul_mod_sub_one (x : Nat) :
    (x * (Goldilocks.modulus - 1)) % Goldilocks.modulus =
      (Goldilocks.modulus - x % Goldilocks.modulus) % Goldilocks.modulus := by
  have heq : x * (Goldilocks.modulus - 1) + x = x * Goldilocks.modulus := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by decide : 1 ≤ Goldilocks.modulus)]
  have h0 : (x * (Goldilocks.modulus - 1) + x) % Goldilocks.modulus = 0 := by
    rw [heq, Nat.mul_mod_left]
  have hlt1 := Nat.mod_lt (x * (Goldilocks.modulus - 1)) (by decide : 0 < Goldilocks.modulus)
  have hlt2 := Nat.mod_lt x (by decide : 0 < Goldilocks.modulus)
  rw [Nat.add_mod] at h0
  dsimp only [Goldilocks.modulus, goldilocksMod] at hlt1 hlt2 h0 ⊢
  omega

/-- **Antipodal coset symmetry**: for a primitive `2^k`-th root `ω` (`k ≥ 1`), shifting index `j`
by half the domain `2^(k-1)` negates the coset point: `g · ω^(j + 2^(k-1)) = -(g · ω^j)`. -/
theorem antipodal_coset_point {k : Nat} (hk : 1 ≤ k) {g ω : Goldilocks}
    (hω : Ntt.IsPrimPow2Root k ω) (j : Nat) :
    Goldilocks.mul g (powGL ω (j + 2 ^ (k - 1))) =
      Goldilocks.neg (Goldilocks.mul g (powGL ω j)) := by
  apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul _ _) (Goldilocks.canonical_neg _)
  rw [Goldilocks.toNat_mul, Goldilocks.toNat_neg, Goldilocks.toNat_mul, powGL,
    Goldilocks.toNat_pow, Goldilocks.toNat_pow, Nat.pow_add, Nat.mul_mod (ω.toNat ^ j),
    hω.2 hk, Nat.mul_mod_mod, ← Nat.mul_assoc]
  exact mul_mod_sub_one (g.toNat * (ω.toNat ^ j % Goldilocks.modulus))

/-- **Grand Unification Theorem (`friFold_on_coset`)**: applying `friFoldPair` to antipodal
`cosetNtt` evaluations `(evals[j], evals[j + 2^(k-1)])` with `(2·x_j)⁻¹` and challenge `α`
produces the exact evaluation of the degree-halved polynomial `polyFold coeffs.toList α` at
`x_j² = (g · ω^j)²`. -/
theorem friFold_on_coset (k : Nat) (hk : 1 ≤ k) (g ω : Goldilocks)
    (hω : Ntt.IsPrimPow2Root k ω)
    (coeffs : Array Goldilocks) (hsz : coeffs.size = 2 ^ k)
    (j : Nat) (hj : j < 2 ^ (k - 1))
    (inv2x alpha : Fp5)
    (hinv :
      Fp5.mul (Fp5.mul (Fp5.ofBase ⟨2⟩) (Fp5.ofBase (Goldilocks.mul g (powGL ω j)))) inv2x =
        Fp5.one) :
    let evals := cosetNtt k g ω coeffs hsz
    have hj1 : j < evals.size := by
      rw [cosetNtt_size]
      exact Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
    have hj2 : j + 2 ^ (k - 1) < evals.size := by
      rw [cosetNtt_size, show 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) by
        rw [← Nat.two_mul, ← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)]
      omega
    let xj := Goldilocks.mul g (powGL ω j)
    friFoldPair (Fp5.ofBase (evals[j]'hj1)) (Fp5.ofBase (evals[j + 2 ^ (k - 1)]'hj2))
      inv2x alpha =
      evalHornerFp5 (polyFold coeffs.toList alpha) (Fp5.ofBase (Goldilocks.mul xj xj)) := by
  dsimp only
  let xj := Goldilocks.mul g (powGL ω j)
  have h1 : Fp5.ofBase ((cosetNtt k g ω coeffs hsz)[j]'(by
        rw [cosetNtt_size]
        exact Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))) =
      evalMixedHorner coeffs.toList (Fp5.ofBase xj) := by
    rw [cosetNtt_eq_evalHorner k g ω hω coeffs hsz j _, evalMixedHorner_embed]
  have h2 : Fp5.ofBase ((cosetNtt k g ω coeffs hsz)[j + 2 ^ (k - 1)]'(by
        rw [cosetNtt_size, show 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) by
          rw [← Nat.two_mul, ← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)]
        omega)) =
      evalMixedHorner coeffs.toList (Fp5.neg (Fp5.ofBase xj)) := by
    rw [cosetNtt_eq_evalHorner k g ω hω coeffs hsz (j + 2 ^ (k - 1)) _,
      antipodal_coset_point hk hω j, ← fp5_ofBase_neg, evalMixedHorner_embed]
  rw [h1, h2, evalMixedHorner_split coeffs.toList (Fp5.ofBase xj),
    evalMixedHorner_split_neg coeffs.toList (Fp5.ofBase xj)]
  rw [friFoldPair_correct (evalMixedHorner_canonical _ _) (evalMixedHorner_canonical _ _) hinv]
  rw [fp5_ofBase_mul_ofBase xj xj, evalHornerFp5_polyFold]

end IxMP.Field.CosetNtt

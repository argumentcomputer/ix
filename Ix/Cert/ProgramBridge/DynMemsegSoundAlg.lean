import Ix.Cert.ProgramBridge.DynMemsegBase

set_option autoImplicit false

/-! # Row Semantics of `AdmissionSpec.Affine` (Tier C algebra layer)

Evaluation of the canonical affine normal form on a single `Main` current row `ρ` (next-row
columns read as `0`), and its homomorphism laws for every `Affine` operation used by
`BoolAnalysis`: `constant`, `mainCur`, `neg`, `add` (`addMerge`), `sub` (`subMerge`), term
filtering (`dropZeroVarsOpt`, rule 2b `qRed`), plus the shape lemmas for `isSingleVar?`,
`isOneMinusVar?` and uniform-coefficient sums.

All statements are modulo `GOLDILOCKS_P_NAT`; `ev ρ a < GOLDILOCKS_P_NAT` always, so products
`ev ρ a * ev ρ b ≡ 0` collapse to `ev ρ a = 0 ∨ ev ρ b = 0` by primality. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open Ix.Cert.MultiStark.AdmissionSpec.BoolAnalysis

/-- Value of one affine term `(k, v)` on the row `ρ` (next-row keys read as `0`). -/
def termVal (ρ : Nat → Nat) (t : Nat × Nat) : Nat :=
  t.2 * (if t.1 % 2 = 0 then ρ (t.1 / 2) else 0)

/-- Row evaluation of an affine: `evalAffine` with next-row columns fixed to `0`. -/
def ev (ρ : Nat → Nat) (a : Affine) : Nat :=
  evalAffine ρ (fun _ => 0) a

private theorem P_lit : GOLDILOCKS_P_NAT = 18446744069414584321 := rfl

private theorem P1_lit : GOLDILOCKS_P_MINUS_1 = 18446744069414584320 := rfl

theorem ev_lt (ρ : Nat → Nat) (a : Affine) : ev ρ a < GOLDILOCKS_P_NAT :=
  Nat.mod_lt _ (by decide)

theorem ev_eq_sum (ρ : Nat → Nat) (a : Affine) :
    ev ρ a = (a.c + (a.terms.toList.map (termVal ρ)).sum) % GOLDILOCKS_P_NAT := by
  unfold ev evalAffine
  rw [← Array.foldl_toList]
  congr 1
  generalize a.terms.toList = l
  generalize a.c = c
  induction l generalizing c with
  | nil => simp
  | cons t l ih =>
    obtain ⟨k, v⟩ := t
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    simp only [termVal, beq_iff_eq]
    omega

theorem ev_constant (ρ : Nat → Nat) (c : Nat) :
    ev ρ (Affine.constant c) = c % GOLDILOCKS_P_NAT :=
  evalAffine_constant ρ (fun _ => 0) c

theorem ev_mainCur (ρ : Nat → Nat) (col : Nat) :
    ev ρ (Affine.mainCur col) = ρ col % GOLDILOCKS_P_NAT :=
  evalAffine_mainCur ρ (fun _ => 0) col
/-- `omega` after unfolding the Goldilocks modulus to its literal. -/
local macro "pomega" : tactic => `(tactic| ((try simp only [P_lit] at *); omega))

/-- Sum of term values of a term list. -/
private def S (ρ : Nat → Nat) (l : List (Nat × Nat)) : Nat := (l.map (termVal ρ)).sum

private theorem S_nil (ρ : Nat → Nat) : S ρ [] = 0 := rfl

private theorem S_cons (ρ : Nat → Nat) (t : Nat × Nat) (l : List (Nat × Nat)) :
    S ρ (t :: l) = termVal ρ t + S ρ l := by
  simp [S]

private theorem gfNeg_add_mod (v : Nat) : (gfNeg v + v) % GOLDILOCKS_P_NAT = 0 := by
  unfold gfNeg
  simp only [beq_iff_eq, P_lit]
  split <;> omega

private theorem gfNeg_lt (v : Nat) : gfNeg v < GOLDILOCKS_P_NAT := by
  unfold gfNeg
  simp only [beq_iff_eq, P_lit]
  split <;> omega

private theorem termVal_neg (ρ : Nat → Nat) (k v : Nat) :
    (termVal ρ (k, gfNeg v) + termVal ρ (k, v)) % GOLDILOCKS_P_NAT = 0 := by
  simp only [termVal]
  rw [← Nat.add_mul, Nat.mul_mod, gfNeg_add_mod, Nat.zero_mul, Nat.zero_mod]

private theorem termVal_add (ρ : Nat → Nat) (k va vb : Nat) :
    termVal ρ (k, gfAdd va vb) % GOLDILOCKS_P_NAT =
      (termVal ρ (k, va) + termVal ρ (k, vb)) % GOLDILOCKS_P_NAT := by
  simp only [termVal, gfAdd]
  rw [← Nat.add_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem termVal_zero (ρ : Nat → Nat) (k : Nat) : termVal ρ (k, 0) = 0 := by
  simp [termVal]

private theorem S_push (ρ : Nat → Nat) (out : Array (Nat × Nat)) (t : Nat × Nat) :
    S ρ (out.push t).toList = S ρ out.toList + termVal ρ t := by
  simp [S, Array.toList_push, List.map_append, List.sum_append]

private theorem drop_cons_arr (as : Array (Nat × Nat)) (i : Nat) (h : i < as.size) :
    as.toList.drop i = as[i] :: as.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

private theorem drop_nil_arr (as : Array (Nat × Nat)) (i : Nat) (h : ¬ i < as.size) :
    as.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by simp; omega)

private theorem addMerge_inv (ρ : Nat → Nat) (as bs : Array (Nat × Nat)) :
    ∀ (fuel i j : Nat) (out : Array (Nat × Nat)), (as.size - i) + (bs.size - j) ≤ fuel →
      S ρ (Affine.addMerge as bs fuel i j out).toList % GOLDILOCKS_P_NAT =
        (S ρ out.toList + S ρ (as.toList.drop i) + S ρ (bs.toList.drop j)) %
          GOLDILOCKS_P_NAT := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j out hf
    rw [drop_nil_arr as i (by omega), drop_nil_arr bs j (by omega)]
    simp [Affine.addMerge, S_nil]
  | succ fuel ih =>
    intro i j out hf
    by_cases h1 : i < as.size
    · by_cases h2 : j < bs.size
      · have ihA := fun out' => ih (i + 1) j out' (by omega)
        have ihB := fun out' => ih i (j + 1) out' (by omega)
        have ihC := fun out' => ih (i + 1) (j + 1) out' (by omega)
        rw [drop_cons_arr bs j h2] at ihA
        rw [drop_cons_arr as i h1] at ihB
        rw [Affine.addMerge, dite_eq_left h1, dite_eq_left h2, drop_cons_arr as i h1,
          drop_cons_arr bs j h2]
        generalize as[i] = pa at *
        generalize bs[j] = pb at *
        obtain ⟨ka, va⟩ := pa
        obtain ⟨kb, vb⟩ := pb
        dsimp only
        simp only [S_cons] at ihA ihB ⊢
        by_cases hlt : ka < kb
        · rw [ite_eq_left hlt]
          have := ihA (out.push (ka, va))
          rw [S_push] at this
          pomega
        · rw [ite_eq_right hlt]
          by_cases hgt : kb < ka
          · rw [ite_eq_left hgt]
            have := ihB (out.push (kb, vb))
            rw [S_push] at this
            pomega
          · rw [ite_eq_right hgt]
            have hk : kb = ka := by omega
            subst hk
            have hadd := termVal_add ρ kb va vb
            split
            · have := ihC (out.push (kb, gfAdd va vb))
              rw [S_push] at this
              pomega
            · rename_i hs
              have := ihC out
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hs
              rw [hs, termVal_zero] at hadd
              pomega
      · rw [Affine.addMerge, dite_eq_left h1, dite_eq_right h2,
          ih (i + 1) j (out.push as[i]) (by omega), S_push,
          drop_cons_arr as i h1, drop_nil_arr bs j h2, S_cons]
        pomega
    · by_cases h2 : j < bs.size
      · rw [Affine.addMerge, dite_eq_right h1, dite_eq_left h2,
          ih i (j + 1) (out.push bs[j]) (by omega), S_push,
          drop_cons_arr bs j h2, drop_nil_arr as i h1, S_cons]
        pomega
      · rw [Affine.addMerge, dite_eq_right h1, dite_eq_right h2, drop_nil_arr as i h1,
          drop_nil_arr bs j h2]
        simp [S_nil]

private theorem subMerge_inv (ρ : Nat → Nat) (as bs : Array (Nat × Nat)) :
    ∀ (fuel i j : Nat) (out : Array (Nat × Nat)), (as.size - i) + (bs.size - j) ≤ fuel →
      (S ρ (Affine.subMerge as bs fuel i j out).toList + S ρ (bs.toList.drop j)) %
          GOLDILOCKS_P_NAT =
        (S ρ out.toList + S ρ (as.toList.drop i)) % GOLDILOCKS_P_NAT := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j out hf
    rw [drop_nil_arr as i (by omega), drop_nil_arr bs j (by omega)]
    simp [Affine.subMerge, S_nil]
  | succ fuel ih =>
    intro i j out hf
    by_cases h1 : i < as.size
    · by_cases h2 : j < bs.size
      · have ihA := fun out' => ih (i + 1) j out' (by omega)
        have ihB := fun out' => ih i (j + 1) out' (by omega)
        have ihC := fun out' => ih (i + 1) (j + 1) out' (by omega)
        rw [drop_cons_arr bs j h2] at ihA
        rw [drop_cons_arr as i h1] at ihB
        rw [Affine.subMerge, dite_eq_left h1, dite_eq_left h2, drop_cons_arr as i h1,
          drop_cons_arr bs j h2]
        generalize as[i] = pa at *
        generalize bs[j] = pb at *
        obtain ⟨ka, va⟩ := pa
        obtain ⟨kb, vb⟩ := pb
        dsimp only
        simp only [S_cons] at ihA ihB ⊢
        by_cases hlt : ka < kb
        · rw [ite_eq_left hlt]
          have := ihA (out.push (ka, va))
          rw [S_push] at this
          pomega
        · rw [ite_eq_right hlt]
          by_cases hgt : kb < ka
          · rw [ite_eq_left hgt]
            have := ihB (out.push (kb, gfNeg vb))
            rw [S_push] at this
            have hn := termVal_neg ρ kb vb
            pomega
          · rw [ite_eq_right hgt]
            have hk : kb = ka := by omega
            subst hk
            have hadd := termVal_add ρ kb va (gfNeg vb)
            have hn := termVal_neg ρ kb vb
            split
            · have := ihC (out.push (kb, gfAdd va (gfNeg vb)))
              rw [S_push] at this
              pomega
            · rename_i hs
              have := ihC out
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hs
              rw [hs, termVal_zero] at hadd
              pomega
      · have := ih (i + 1) j (out.push as[i]) (by omega)
        rw [S_push, drop_nil_arr bs j h2] at this
        rw [Affine.subMerge, dite_eq_left h1, dite_eq_right h2, drop_cons_arr as i h1,
          drop_nil_arr bs j h2, S_cons]
        pomega
    · by_cases h2 : j < bs.size
      · have := ih i (j + 1) (out.push (bs[j].1, gfNeg bs[j].2)) (by omega)
        rw [S_push, drop_nil_arr as i h1] at this
        rw [Affine.subMerge, dite_eq_right h1, dite_eq_left h2, drop_cons_arr bs j h2,
          drop_nil_arr as i h1]
        generalize bs[j] = pb at this ⊢
        obtain ⟨kb, vb⟩ := pb
        dsimp only at this ⊢
        have hn := termVal_neg ρ kb vb
        rw [S_cons]
        pomega
      · rw [Affine.subMerge, dite_eq_right h1, dite_eq_right h2, drop_nil_arr as i h1,
          drop_nil_arr bs j h2]

private theorem S_neg (ρ : Nat → Nat) (f : Nat × Nat → Nat × Nat)
    (hf : ∀ t, (termVal ρ (f t) + termVal ρ t) % GOLDILOCKS_P_NAT = 0) (l : List (Nat × Nat)) :
    ((l.map f).map (termVal ρ)).sum % GOLDILOCKS_P_NAT =
      (GOLDILOCKS_P_NAT - (l.map (termVal ρ)).sum % GOLDILOCKS_P_NAT) % GOLDILOCKS_P_NAT := by
  induction l with
  | nil => simp [P_lit]
  | cons t l ih =>
    have ht := hf t
    simp only [List.map_cons, List.sum_cons]
    pomega

theorem ev_neg (ρ : Nat → Nat) (a : Affine) :
    ev ρ a.neg = (GOLDILOCKS_P_NAT - ev ρ a) % GOLDILOCKS_P_NAT := by
  have hneg : a.neg.terms = a.terms.map (fun x => (x.1, gfNeg x.2)) := by
    unfold Affine.neg
    dsimp only
  have hc : a.neg.c = gfNeg a.c := rfl
  rw [ev_eq_sum, ev_eq_sum, hneg, hc, Array.toList_map]
  have h := S_neg ρ (fun x => (x.1, gfNeg x.2)) (fun t => termVal_neg ρ t.1 t.2) a.terms.toList
  have hn := gfNeg_add_mod a.c
  pomega

theorem ev_add (ρ : Nat → Nat) (a b : Affine) :
    ev ρ (a.add b) = (ev ρ a + ev ρ b) % GOLDILOCKS_P_NAT := by
  rw [ev_eq_sum, ev_eq_sum, ev_eq_sum]
  have h := addMerge_inv ρ a.terms b.terms (a.terms.size + b.terms.size) 0 0
    (Array.mkEmpty (a.terms.size + b.terms.size)) (by omega)
  have h0 : S ρ (Array.mkEmpty (α := Nat × Nat) (a.terms.size + b.terms.size)).toList = 0 := rfl
  simp only [S, List.drop_zero] at h h0
  simp only [Affine.add, gfAdd]
  pomega

theorem ev_sub (ρ : Nat → Nat) (a b : Affine) :
    ev ρ (a.sub b) = (ev ρ a + (GOLDILOCKS_P_NAT - ev ρ b)) % GOLDILOCKS_P_NAT := by
  rw [ev_eq_sum, ev_eq_sum, ev_eq_sum]
  have h := subMerge_inv ρ a.terms b.terms (a.terms.size + b.terms.size) 0 0
    (Array.mkEmpty (a.terms.size + b.terms.size)) (by omega)
  have h0 : S ρ (Array.mkEmpty (α := Nat × Nat) (a.terms.size + b.terms.size)).toList = 0 := rfl
  simp only [S, List.drop_zero] at h h0
  simp only [Affine.sub, gfAdd]
  have hn := gfNeg_add_mod b.c
  have hl := gfNeg_lt b.c
  pomega

private theorem S_filter (ρ : Nat → Nat) (l : List (Nat × Nat)) (keep : Nat × Nat → Bool)
    (h : ∀ t ∈ l, keep t = false → termVal ρ t % GOLDILOCKS_P_NAT = 0) :
    S ρ (l.filter keep) % GOLDILOCKS_P_NAT = S ρ l % GOLDILOCKS_P_NAT := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ih' := ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    rw [List.filter_cons]
    by_cases hk : keep t = true
    · rw [ite_eq_left hk]
      simp only [S, List.map_cons, List.sum_cons] at ih' ⊢
      pomega
    · rw [ite_eq_right hk]
      have ht := h t List.mem_cons_self (by simpa using hk)
      simp only [S, List.map_cons, List.sum_cons] at ih' ⊢
      pomega

/-- Filtering out terms whose value vanishes mod `p` preserves the row value. -/
theorem ev_filter (ρ : Nat → Nat) (a : Affine) (keep : Nat × Nat → Bool)
    (h : ∀ t ∈ a.terms.toList, keep t = false → termVal ρ t % GOLDILOCKS_P_NAT = 0) :
    ev ρ { c := a.c, terms := a.terms.filter keep } = ev ρ a := by
  rw [ev_eq_sum, ev_eq_sum]
  dsimp only
  rw [Array.toList_filter]
  have := S_filter ρ a.terms.toList keep h
  simp only [S] at this
  rw [Nat.add_mod, this, ← Nat.add_mod]

/-- `dropZeroVarsOpt` preserves the row value when every `zvars` column vanishes. -/
theorem ev_dropZeroVarsOpt (ρ : Nat → Nat) (a : Affine) (zvars : Std.HashSet.Raw Nat)
    (hz : ∀ c, zvars.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0) :
    ev ρ ((dropZeroVarsOpt a zvars).getD a) = ev ρ a := by
  unfold dropZeroVarsOpt
  split
  · rfl
  · simp only [Option.getD_some]
    apply ev_filter
    intro t _ hk
    obtain ⟨k, v⟩ := t
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hk
    simp only [termVal, ite_eq_left hk.1]
    rw [Nat.mul_mod, hz _ hk.2, Nat.mul_zero, Nat.zero_mod]

theorem ev_dropZeroVarsOpt_some (ρ : Nat → Nat) (a d : Affine) (zvars : Std.HashSet.Raw Nat)
    (hz : ∀ c, zvars.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0)
    (h : dropZeroVarsOpt a zvars = some d) : ev ρ d = ev ρ a := by
  have := ev_dropZeroVarsOpt ρ a zvars hz
  rw [h, Option.getD_some] at this
  exact this

/-- `isSingleVar? a = some v`: `a = ± x_v`. -/
theorem ev_isSingleVar (ρ : Nat → Nat) {a : Affine} {v : Nat} (h : isSingleVar? a = some v) :
    ev ρ a = ρ v % GOLDILOCKS_P_NAT ∨
      ev ρ a = (GOLDILOCKS_P_NAT - ρ v % GOLDILOCKS_P_NAT) % GOLDILOCKS_P_NAT := by
  obtain ⟨c, ⟨l⟩⟩ := a
  rw [ev_eq_sum]
  unfold isSingleVar? at h
  match l, h with
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h
  | [(k, w)], h =>
    simp only [P1_lit] at h
    simp at h
    obtain ⟨hc, ⟨hk, hw⟩, hv⟩ := h
    subst hc hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal, ite_eq_left hk,
      Nat.add_zero, Nat.zero_add]
    rcases hw with hw | hw <;> subst hw
    · left
      simp
    · right
      pomega

/-- `isOneMinusVar? a = some s`: `a = 1 - x_s` or `a = x_s - 1`. -/
theorem ev_isOneMinusVar (ρ : Nat → Nat) {a : Affine} {s : Nat} (h : isOneMinusVar? a = some s) :
    ev ρ a = (1 + (GOLDILOCKS_P_NAT - ρ s % GOLDILOCKS_P_NAT)) % GOLDILOCKS_P_NAT ∨
      ev ρ a = (ρ s % GOLDILOCKS_P_NAT + (GOLDILOCKS_P_NAT - 1)) % GOLDILOCKS_P_NAT := by
  obtain ⟨c, ⟨l⟩⟩ := a
  rw [ev_eq_sum]
  unfold isOneMinusVar? at h
  match l, h with
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h
  | [(k, w)], h =>
    simp only [P1_lit] at h
    simp at h
    obtain ⟨⟨hk, hcw⟩, hv⟩ := h
    subst hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal, ite_eq_left hk,
      Nat.add_zero]
    rcases hcw with ⟨hc, hw⟩ | ⟨hc, hw⟩ <;> subst hc hw
    · left
      pomega
    · right
      pomega

/-- Uniform-coefficient current-row sum: `c = 0`, every term `(2·col, c0)`. -/
theorem ev_uniform_sum (ρ : Nat → Nat) (a : Affine) (c0 : Nat) (hc : a.c = 0)
    (h : ∀ t ∈ a.terms.toList, t.1 % 2 = 0 ∧ t.2 = c0) :
    ev ρ a = (c0 * (a.terms.toList.map (fun t => ρ (t.1 / 2) % GOLDILOCKS_P_NAT)).sum) %
      GOLDILOCKS_P_NAT := by
  rw [ev_eq_sum, hc, Nat.zero_add]
  generalize a.terms.toList = l at h ⊢
  induction l with
  | nil => simp
  | cons t l ih =>
    have ih' := ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨k, w⟩ := t
    dsimp only at h1 h2
    subst h2
    simp only [List.map_cons, List.sum_cons, termVal, ite_eq_left h1, Nat.mul_add]
    have hm : (w * ρ (k / 2)) % GOLDILOCKS_P_NAT = (w * (ρ (k / 2) % GOLDILOCKS_P_NAT)) %
        GOLDILOCKS_P_NAT := by
      rw [Nat.mul_mod, Nat.mul_mod w, Nat.mod_mod]
    pomega

/-- Primality: a vanishing product of two row values has a vanishing factor. -/
theorem ev_mul_zero (ρ : Nat → Nat) {a b : Affine}
    (h : (ev ρ a * ev ρ b) % GOLDILOCKS_P_NAT = 0) : ev ρ a = 0 ∨ ev ρ b = 0 := by
  rcases goldilocks_p_dvd_mul h with ha | hb
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt (ev_lt ρ a)] at ha)
  · exact Or.inr (by rwa [Nat.mod_eq_of_lt (ev_lt ρ b)] at hb)

/-! ## Axiom Fences -/

section SoundAlgAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_add

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_sub

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_neg

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_filter

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_dropZeroVarsOpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_dropZeroVarsOpt

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_isSingleVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_isSingleVar

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.ev_isOneMinusVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ev_isOneMinusVar

end SoundAlgAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert

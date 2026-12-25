import IxCCAiur.Compression.WireBridge.OodAlg

/-! # The lookup constraints of a circuit (`WireBridge.OodLogup`)

The lookups of a circuit are taken in groups of `k`; each group contributes the three
coordinates of `(∏_j m_j) * (acc' - acc) - ∑_j c_j * ∏_{i ≠ j} m_i` to the values folded with
`α`, where `acc` is the group's own column triple of the lookup trace and `acc'` the next
group's, or for the last group the next row's first triple plus the last-row term.

`runFromF` states this group by group in the field model, one lookup at a time, as the mirror
computes it (`logupStepsFold_sim`); `runFromF_groups` regroups it into CertiFRI's order, one
group at a time with the product and the sum of the group (`incrN`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-- Fold the three coordinates of a triple with `α`, first coordinate first. -/
def emit3 (alpha a : Fp3Model) (t : T3) : Fp3Model := ((a * alpha + t.y0) * alpha + t.y1) * alpha + t.y2

/-- A mirror triple in the model. -/
def tOf (t : ExtTriple) : T3 := ⟨toF3 t.e0, toF3 t.e1, toF3 t.e2⟩

theorem tOf_tripleMul (a b : ExtTriple) : tOf (tripleMul a b) = tOf a * tOf b := by
  refine T3.ext ?_ ?_ ?_ <;> simp [tOf, tripleMul, toF3_extAdd, toF3_extSub, toF3_extMul] <;> ring

/-- The lookup constraints of a circuit with `n` lookups in groups of `k`, as the mirror computes
them: lookup `g * k + t` is the `t`-th of group `g`; `P`, `R` are the running product and sum of
the group; `M`, `C` give the message and the multiplicity of each lookup, `S g` the column
triple of group `g` and `W` the wrapped triple of the last group. -/
def runFromF (n k : Nat) (alpha : Fp3Model) (M C S : Nat → T3) (W : T3) :
    Nat → Nat → Nat → Fp3Model → T3 → T3 → Fp3Model
  | 0, _, _, a, _, _ => a
  | fuel + 1, g, t, a, P, R =>
    if g * k + t + 1 = n then emit3 alpha a (P * M (g * k + t) * (W - S g) -
        (R * M (g * k + t) + C (g * k + t) * P))
    else if t + 1 = k then
      runFromF n k alpha M C S W fuel (g + 1) 0
        (emit3 alpha a (P * M (g * k + t) * (S (g + 1) - S g) -
          (R * M (g * k + t) + C (g * k + t) * P))) 1 0
    else runFromF n k alpha M C S W fuel g (t + 1) a (P * M (g * k + t))
      (R * M (g * k + t) + C (g * k + t) * P)

/-! ## The mirror computes `runFromF` -/

section Mirror

variable (ms : SysNodeList) (ctx : EvalCtx) (F : Nat) (inj bv gv : ExtTriple)

/-- The mirror's message of a lookup: its fingerprint plus `β`. -/
def mvOf (lk : SysLookup) : ExtTriple :=
  let f := logupFingerprint lk.args gv ms ctx F
  { e0 := extAdd f.e0 bv.e0, e1 := extAdd f.e1 bv.e1, e2 := extAdd f.e2 bv.e2 }

/-- The mirror's column triple of group `g`. -/
def sOf (g : Nat) : T3 :=
  ⟨toF3 (extGlListLookup ctx.s2 (g + g + g)), toF3 (extGlListLookup ctx.s2 (g + g + g + 1)),
    toF3 (extGlListLookup ctx.s2 (g + g + g + 2))⟩

/-- The mirror's wrapped triple: the next row's first triple plus the last-row term. -/
def wOf : T3 :=
  ⟨toF3 (extAdd (extGlListLookup ctx.s2Next 0) inj.e0),
    toF3 (extAdd (extGlListLookup ctx.s2Next 1) inj.e1),
    toF3 (extAdd (extGlListLookup ctx.s2Next 2) inj.e2)⟩

end Mirror

theorem toF3_three_folds (acc alpha x0 x1 x2 : ExtGl) :
    toF3 (oodFold (oodFold (oodFold acc alpha x0) alpha x1) alpha x2) =
      emit3 (toF3 alpha) (toF3 acc) ⟨toF3 x0, toF3 x1, toF3 x2⟩ := by
  simp only [emit3, toF3_oodFold]


theorem tOf_one : tOf { e0 := extOne, e1 := extZero, e2 := extZero } = 1 := by
  refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extOne, toF3_extZero]

theorem tOf_zero : tOf { e0 := extZero, e1 := extZero, e2 := extZero } = 0 := by
  refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extZero]

/-- The three folded values of a group end: the coordinates of `c - nr`. -/
theorem emit_sub' (c : ExtTriple) (n0 n1 n2 : ExtGl) :
    (⟨toF3 (extSub c.e0 n0), toF3 (extSub c.e1 n1), toF3 (extSub c.e2 n2)⟩ : T3) =
      tOf c - ⟨toF3 n0, toF3 n1, toF3 n2⟩ := by
  refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extSub]

theorem emit_sub (c nr : ExtTriple) :
    (⟨toF3 (extSub c.e0 nr.e0), toF3 (extSub c.e1 nr.e1), toF3 (extSub c.e2 nr.e2)⟩ : T3) =
      tOf c - tOf nr := by
  refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extSub]

/-- **The mirror's lookup constraints are `runFromF`**, from lookup `j = g * k + t` on. -/
theorem logupStepsFold_sim {ms : SysNodeList} {ctx : EvalCtx} {F n k : Nat}
    {inj bv gv : ExtTriple} {alphaM : ExtGl} {M C : Nat → T3} :
    ∀ (lks : SysLookupList) (fuel g t j rem : Nat) (accM : ExtGl) (pv rv : ExtTriple),
      (sysLookupListToList lks).length = fuel → j = g * k + t → rem = k - t → j + fuel = n →
      t < k →
      (∀ l lk, (sysLookupListToList lks)[l]? = some lk →
        tOf (mvOf ms ctx F bv gv lk) = M (j + l) ∧
          T3.sc (toF3 (evalAtFuel ms ctx F lk.multNode)) = C (j + l)) →
      toF3 (logupStepsFold accM alphaM lks j n g rem k pv rv inj bv gv ms ctx F) =
        runFromF n k (toF3 alphaM) M C (sOf ctx) (wOf ctx inj) fuel g t (toF3 accM) (tOf pv)
          (tOf rv)
  | .nil, fuel, g, t, j, rem, accM, pv, rv, hlen, _, _, _, _, _ => by
    simp only [sysLookupListToList, List.length_nil] at hlen
    subst hlen
    simp [logupStepsFold, runFromF]
  | .cons lk rest, fuel, g, t, j, rem, accM, pv, rv, hlen, hj, hrem, hn, ht, hM => by
    simp only [sysLookupListToList, List.length_cons] at hlen
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := hM 0 lk (by simp [sysLookupListToList])
    simp only [Nat.add_zero] at h0
    obtain ⟨hm0, hc0⟩ := h0
    have hrest : ∀ l lk', (sysLookupListToList rest)[l]? = some lk' →
        tOf (mvOf ms ctx F bv gv lk') = M (j + 1 + l) ∧
          T3.sc (toF3 (evalAtFuel ms ctx F lk'.multNode)) = C (j + 1 + l) := by
      intro l lk' hl
      have := hM (l + 1) lk' (by simpa [sysLookupListToList] using hl)
      rwa [show j + (l + 1) = j + 1 + l by omega] at this
    simp only [mvOf] at hm0
    unfold logupStepsFold
    simp only [runFromF, ← hj]
    generalize logupFingerprint lk.args gv ms ctx F = fp at hm0 ⊢
    generalize hmv : ExtTriple.mk (extAdd fp.e0 bv.e0) (extAdd fp.e1 bv.e1)
      (extAdd fp.e2 bv.e2) = mv at hm0 ⊢
    generalize evalAtFuel ms ctx F lk.multNode = mu at hc0 ⊢
    have hnp : tOf (tripleMul pv mv) = tOf pv * M j := by rw [tOf_tripleMul, hm0]
    generalize tripleMul pv mv = np at hnp ⊢
    have hrm : tOf (tripleMul rv mv) = tOf rv * M j := by rw [tOf_tripleMul, hm0]
    generalize tripleMul rv mv = rm at hrm ⊢
    have hnr : tOf (ExtTriple.mk (extAdd rm.e0 (extMul mu pv.e0)) (extAdd rm.e1 (extMul mu pv.e1))
        (extAdd rm.e2 (extMul mu pv.e2))) = tOf rv * M j + C j * tOf pv := by
      rw [← hrm, ← hc0, T3.sc_mul]
      refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extAdd, toF3_extMul]
    have hnr' : (⟨toF3 (extAdd rm.e0 (extMul mu pv.e0)), toF3 (extAdd rm.e1 (extMul mu pv.e1)),
        toF3 (extAdd rm.e2 (extMul mu pv.e2))⟩ : T3) = tOf rv * M j + C j * tOf pv := hnr
    generalize ExtTriple.mk (extAdd rm.e0 (extMul mu pv.e0)) (extAdd rm.e1 (extMul mu pv.e1))
        (extAdd rm.e2 (extMul mu pv.e2)) = nr at hnr ⊢
    by_cases hlast : j + 1 = n
    · have hb : (j + 1 == n) = true := by simp only [beq_iff_eq]; exact hlast
      rw [ite_eq_left hb, ite_eq_left hlast, toF3_three_folds, emit_sub', tOf_tripleMul, hnp, hnr']
      simp only [tOf, sOf, wOf, toF3_extSub, toF3_extAdd]
      rfl
    · have hb : ¬ (j + 1 == n) = true := by simp only [beq_iff_eq]; exact hlast
      rw [ite_eq_right hb, ite_eq_right hlast]
      by_cases hk : t + 1 = k
      · have hr1 : (rem == 1) = true := by simp only [beq_iff_eq]; omega
        rw [ite_eq_left hr1, ite_eq_left hk]
        rw [logupStepsFold_sim (n := n) (k := k) rest fuel' (g + 1) 0 (j + 1) k _ _ _ (by omega)
          (by rw [Nat.succ_mul]; omega) (by omega) (by omega) (by omega) hrest]
        rw [toF3_three_folds, emit_sub', tOf_tripleMul, hnp, hnr', tOf_one, tOf_zero]
        simp only [tOf, sOf, toF3_extSub, show g + 1 + (g + 1) + (g + 1) = g + g + g + 3 by omega,
          show g + g + g + 3 + 1 = g + g + g + 4 by omega, show g + g + g + 3 + 2 = g + g + g + 5 by omega]
        rfl
      · have hr1 : ¬ (rem == 1) = true := by simp only [beq_iff_eq]; omega
        rw [ite_eq_right hr1, ite_eq_right hk]
        rw [logupStepsFold_sim (n := n) (k := k) rest fuel' g (t + 1) (j + 1) (rem - 1) _ _ _
          (by omega) (by omega)
          (by omega) (by omega) (by omega) hrest, hnp, hnr]

/-! ## Regrouping -/

section Groups

variable (n k : Nat) (alpha : Fp3Model) (M C S : Nat → T3) (W : T3)

/-- The number of lookups of group `g`. -/
def groupSize (g : Nat) : Nat := min k (n - g * k)

/-- CertiFRI's value of group `g`: the group's product times the step, minus the group's sum. -/
def groupVal (g : Nat) : T3 :=
  (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) (groupSize n k g)).1 *
      ((if (g + 1) * k < n then S (g + 1) else W) - S g) -
    (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) (groupSize n k g)).2

end Groups

/-- Inside group `g`: from lookup `t` with the group's running pair, the mirror ends the group
with CertiFRI's value of the group. -/
theorem runFromF_inner {n k : Nat} {alpha : Fp3Model} {M C S : Nat → T3} {W : T3}
    (g : Nat) :
    ∀ (fuel t : Nat) (a : Fp3Model), fuel = n - g * k - t → t < groupSize n k g →
      runFromF n k alpha M C S W fuel g t a
        (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).1
        (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).2 =
      if (g + 1) * k < n then
        runFromF n k alpha M C S W (n - (g + 1) * k) (g + 1) 0
          (emit3 alpha a (groupVal n k M C S W g)) 1 0
      else emit3 alpha a (groupVal n k M C S W g)
  | 0, t, a, hf, ht => by unfold groupSize at ht; omega
  | fuel + 1, t, a, hf, ht => by
    have hmul : (g + 1) * k = g * k + k := Nat.succ_mul g k
    have hgs : groupSize n k g = min k (n - g * k) := rfl
    simp only [runFromF]
    by_cases hlast : g * k + t + 1 = n
    · have hsg : groupSize n k g = t + 1 := by omega
      have hv : (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).1 * M (g * k + t) *
            (W - S g) -
          ((incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).2 * M (g * k + t) +
            C (g * k + t) * (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).1) =
          groupVal n k M C S W g := by
        unfold groupVal
        rw [hsg, ite_eq_right (show ¬ ((g + 1) * k < n) by omega)]
        simp only [incrN]
      rw [ite_eq_left hlast, ite_eq_right (show ¬ ((g + 1) * k < n) by omega), hv]
    · rw [ite_eq_right hlast]
      by_cases htk : t + 1 = k
      · have hsg : groupSize n k g = t + 1 := by omega
        have hv : (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).1 * M (g * k + t) *
              (S (g + 1) - S g) -
            ((incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).2 * M (g * k + t) +
              C (g * k + t) * (incrN (fun l => M (g * k + l)) (fun l => C (g * k + l)) t).1) =
            groupVal n k M C S W g := by
          unfold groupVal
          rw [hsg, ite_eq_left (show (g + 1) * k < n by omega)]
          simp only [incrN]
        rw [ite_eq_left htk, ite_eq_left (show (g + 1) * k < n by omega), hv,
          show fuel = n - (g + 1) * k by omega]
      · rw [ite_eq_right htk]
        have h := runFromF_inner (n := n) (k := k) (alpha := alpha) (M := M) (C := C) (S := S) (W := W) g fuel
          (t + 1) a (by omega) (by omega)
        simp only [incrN] at h
        exact h

/-- **The mirror's lookup constraints in CertiFRI's groups**: from the start of group `g`, the
fold of the values of groups `g, g + 1, …` while they hold lookups. -/
theorem runFromF_groups {n k : Nat} (hk : 1 ≤ k) {alpha : Fp3Model} {M C S : Nat → T3}
    {W : T3} : ∀ (m g : Nat) (a : Fp3Model), m = n - g * k →
      runFromF n k alpha M C S W m g 0 a 1 0 =
        (List.range' g ((n + k - 1) / k - g)).foldl
          (fun a g => emit3 alpha a (groupVal n k M C S W g)) a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g a hm
    have hmul : (g + 1) * k = g * k + k := Nat.succ_mul g k
    have hdiv : ∀ x : Nat, x < (n + k - 1) / k ↔ x * k < n := by
      intro x
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]
      omega
    by_cases hg : g * k < n
    · have hpos : 0 < groupSize n k g := by
        have : groupSize n k g = min k (n - g * k) := rfl
        omega
      have hin := runFromF_inner (alpha := alpha) (M := M) (C := C) (S := S) (W := W) g m 0 a
        (by omega) hpos
      simp only [incrN] at hin
      rw [hin]
      have hgl : g < (n + k - 1) / k := (hdiv g).mpr hg
      obtain ⟨r, hr⟩ : ∃ r, (n + k - 1) / k - g = r + 1 := ⟨(n + k - 1) / k - g - 1, by omega⟩
      rw [hr, List.range'_succ, List.foldl_cons]
      by_cases hg1 : (g + 1) * k < n
      · rw [ite_eq_left hg1]
        have := ih (n - (g + 1) * k) (by omega) (g + 1) (emit3 alpha a (groupVal n k M C S W g)) rfl
        rw [this, show (n + k - 1) / k - (g + 1) = r by omega]
      · rw [ite_eq_right hg1]
        have hr0 : r = 0 := by
          have := (hdiv (g + 1)).not.mpr hg1
          omega
        subst hr0
        rfl
    · have hm0 : m = 0 := by omega
      subst hm0
      have : (n + k - 1) / k - g = 0 := by
        have := (hdiv g).not.mpr hg
        omega
      rw [this]
      rfl

end WireBridge

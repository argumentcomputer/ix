import Ix.Cert.ProgramBridge.DynMemsegBase

set_option autoImplicit false

/-! # Lookup-Level Bounds for Dynamic-Channel `MEMSEG` Certificates (Tier A)

For any `ba : BoolAnalysis`, pure-positive affine channel tags whose columns are all in
`ba.varBool` get a proven bound `< MEMSEG_CHANNEL` from `ba.nonnegBoolAffBound`, either because
`c + Σ coeff < 16`, or by the order-independent greedy-clique bound on `tightCliqueUpperBound`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-! ## Accumulating `forIn` loops that never break -/

theorem forIn_list_acc {α σ : Type} (w : α → Nat) (P : σ → Nat → Prop) :
    ∀ (L : List α) (init : σ) (n : Nat) (f : α → σ → Id (ForInStep σ)),
      P init n →
      (∀ x ∈ L, ∀ s m, P s m → ∃ s', (f x s).run = .yield s' ∧ P s' (m + w x)) →
      P (forIn (m := Id) L init f).run (n + (L.map w).sum)
  | [], init, n, _, h, _ => by simpa using h
  | x :: xs, init, n, f, h, hstep => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨s', hfx, hs'⟩ := hstep x (List.mem_cons_self ..) init n h
    rw [hfx]
    have ih := forIn_list_acc w P xs s' (n + w x) f hs'
      (fun y hy s m hs => hstep y (List.mem_cons_of_mem x hy) s m hs)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← Nat.add_assoc]
    exact ih

/-! ## `dropZeroVars` keeps `c` and a sublist of the terms -/

theorem dropZeroVars_c (ba : BoolAnalysis) (a : Affine) : (ba.dropZeroVars a).c = a.c := by
  unfold dropZeroVars; split <;> rfl

theorem dropZeroVars_terms_sublist (ba : BoolAnalysis) (a : Affine) :
    (ba.dropZeroVars a).terms.toList.Sublist a.terms.toList := by
  unfold dropZeroVars
  split
  · exact List.Sublist.refl _
  · simp only [Array.toList_filter]
    exact List.filter_sublist

/-! ## Pure-positive tags -/

/-- Every term is a current-row column in `varBool` with coefficient in `[1, 64]`. -/
def PosTerms (ba : BoolAnalysis) (ts : List (Nat × Nat)) : Prop :=
  ∀ t ∈ ts, t.1 % 2 = 0 ∧ ba.varBool.contains (t.1 / 2) = true ∧ 1 ≤ t.2 ∧ t.2 ≤ 64

theorem PosTerms.sublist {ba : BoolAnalysis} {ts us : List (Nat × Nat)} (h : PosTerms ba us)
    (hs : ts.Sublist us) : PosTerms ba ts := fun t ht => h t (hs.subset ht)

/-- Sum of the coefficients. -/
def coeffSum (ts : List (Nat × Nat)) : Nat := (ts.map Prod.snd).sum

theorem nat_sum_sublist : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => Nat.le_refl _
  | _, _, .cons a h => by
    have := nat_sum_sublist h
    simp only [List.sum_cons]
    omega
  | _, _, .cons_cons a h => by
    have := nat_sum_sublist h
    simp only [List.sum_cons]
    omega

theorem coeffSum_sublist {ts us : List (Nat × Nat)} (hs : ts.Sublist us) :
    coeffSum ts ≤ coeffSum us :=
  nat_sum_sublist (hs.map Prod.snd)

/-- `nonnegBoolAffBoundUnpeeled` on a pure-positive tag returns `1` or at most `c + Σ coeff`. -/
theorem unpeeled_pos (ba : BoolAnalysis) (a : Affine) (hpos : PosTerms ba a.terms.toList)
    (hc64 : a.c ≤ 64) (hc : a.c + coeffSum a.terms.toList ≤ MAX_NONNEG_SEND_BOUND) :
    ∃ m, ba.nonnegBoolAffBoundUnpeeled a = some m ∧ (m = 1 ∨ m ≤ a.c + coeffSum a.terms.toList) := by
  unfold nonnegBoolAffBoundUnpeeled
  by_cases hpb : ba.isProvenBoolAff a = true
  · simp only [hpb, ↓reduceIte]
    exact ⟨1, rfl, Or.inl rfl⟩
  · have hc64' : ¬ a.c > 64 := by omega
    simp only [hpb, Bool.false_eq_true, hc64', ↓reduceIte]
    rw [Id.run_bind, ← Array.forIn_toList]
    generalize hres : (forIn (m := Id) a.terms.toList ((none : Option (Option Nat)), (#[] : Array Nat), (#[] : Array Nat), (#[] : Array Nat), 0, 0) _).run = res
    have hP : res.1 = none ∧ res.2.2.1 = #[] ∧ res.2.2.2.2.1 = 0 + coeffSum a.terms.toList ∧
        res.2.2.2.2.2 ≤ res.2.2.2.2.1 := by
      rw [← hres]
      refine forIn_list_acc Prod.snd
        (fun (s : Option (Option Nat) × Array Nat × Array Nat × Array Nat × Nat × Nat) n =>
          s.1 = none ∧ s.2.2.1 = #[] ∧ s.2.2.2.2.1 = n ∧ s.2.2.2.2.2 ≤ s.2.2.2.2.1)
        a.terms.toList _ 0 _ ⟨rfl, rfl, rfl, Nat.le_refl _⟩ ?_
      intro x hx s m hs
      obtain ⟨k, coeff⟩ := x
      obtain ⟨hk, hvb, hlo, hhi⟩ := hpos (k, coeff) hx
      obtain ⟨_, hneg, hsum, hmax⟩ := hs
      have h1 : (k % 2 != 0) = false := by simp [hk]
      have h2 : (!ba.varBool.contains (k / 2)) = false := by simp [hvb]
      have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = true := by simp [hlo, hhi]
      dsimp only
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hgt
        exact ⟨_, rfl, rfl, hneg, by dsimp only; omega, by dsimp only; omega⟩
      · rename_i hgt
        exact ⟨_, rfl, rfl, hneg, by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨hr, hneg, hsum, hmax⟩ := hP
    try dsimp only
    rw [hr]
    try dsimp only
    have hub : (if (decide (res.2.2.2.1.size ≥ 2) && ba.allPairsDisjoint res.2.2.2.1) = true
        then res.2.2.2.2.2 else res.2.2.2.2.1) ≤ coeffSum a.terms.toList := by
      split <;> omega
    have hnot : ¬ (a.c + (if (decide (res.2.2.2.1.size ≥ 2) && ba.allPairsDisjoint res.2.2.2.1) = true
        then res.2.2.2.2.2 else res.2.2.2.2.1) > MAX_NONNEG_SEND_BOUND) := by
      omega
    simp only [hnot, ↓reduceIte, hneg, Array.isEmpty_empty]
    exact ⟨_, rfl, Or.inr (by omega)⟩

theorem core_of_unpeeled {ba : BoolAnalysis} {base : Affine} {m : Nat}
    (h : ba.nonnegBoolAffBoundUnpeeled base = some m) : ba.nonnegBoolAffBoundCore base = some m := by
  unfold nonnegBoolAffBoundCore
  simp only [h]
  rfl

theorem bound_of_core {ba : BoolAnalysis} {raw : Affine} {ub : Nat}
    (h : ba.nonnegBoolAffBoundCore (ba.dropZeroVars raw) = some ub) :
    ∃ m, ba.nonnegBoolAffBound raw = some m ∧ m ≤ ub ∧
      ∀ t, ba.tightCliqueUpperBound (ba.dropZeroVars raw) = some t → m ≤ t := by
  unfold nonnegBoolAffBound
  simp only [h]
  refine ⟨_, rfl, Nat.min_le_left _ _, fun t ht => ?_⟩
  rw [ht]
  exact Nat.min_le_right _ _

/-- **Sum bound:** a pure-positive tag with `c + Σ coeff < 16` is bounded below `MEMSEG`. -/
theorem nonnegBoolAffBound_sum (ba : BoolAnalysis) (ca : Affine)
    (hpos : PosTerms ba ca.terms.toList) (hlt : ca.c + coeffSum ca.terms.toList < 16) :
    ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL := by
  have hsub := dropZeroVars_terms_sublist ba ca
  have hc := dropZeroVars_c ba ca
  have hsum := coeffSum_sublist hsub
  obtain ⟨m, hm, hle⟩ := unpeeled_pos ba (ba.dropZeroVars ca) (hpos.sublist hsub) (by omega)
    (by unfold MAX_NONNEG_SEND_BOUND; omega)
  obtain ⟨m', hm', hle', _⟩ := bound_of_core (core_of_unpeeled hm)
  refine ⟨m', hm', ?_⟩
  unfold MEMSEG_CHANNEL
  rcases hle with h1 | h1 <;> omega

/-! ## `provenNonnegUpperBound?` resolves an affine root directly -/

theorem provenNonnegGo_empty (ba : BoolAnalysis) (nodes : Array NodeView) (zeros : Array Nat)
    (nodeAffs : Array (Option Affine)) (fuel : Nat) (cache : Std.HashMap.Raw Nat BoolAnalysis)
    (memo : Array (Option (Option Nat))) :
    ba.provenNonnegGo nodes zeros nodeAffs fuel cache memo #[] = (memo, cache) := by
  cases fuel <;> simp [provenNonnegGo]

theorem provenNonnegUpperBound_of_bound (ba : BoolAnalysis) (nodes : Array NodeView)
    (zeros : Array Nat) (root : Nat) (nodeAffs : Array (Option Affine))
    (cache : Std.HashMap.Raw Nat BoolAnalysis) (hroot : root < nodes.size) (a : Affine)
    (ha : nodeAffs[root]? = some (some a)) (m : Nat) (hm : ba.nonnegBoolAffBound a = some m) :
    (ba.provenNonnegUpperBound? nodes zeros root nodeAffs cache).1 = some m := by
  unfold provenNonnegUpperBound?
  have hnot : ¬ root ≥ nodes.size := by omega
  simp only [hnot, ↓reduceIte]
  rw [show 3 * (root + 1) + 2 = (3 * root + 4) + 1 by omega]
  have hmemo : (Array.replicate (root + 1) (none : Option (Option Nat)))[root]! = none := by
    simp
  have h1 : (#[(root, false)] : Array (Nat × Bool)).isEmpty = false := rfl
  have h2 : (#[(root, false)] : Array (Nat × Bool)).back! = (root, false) := rfl
  have h3 : (#[(root, false)] : Array (Nat × Bool)).pop = #[] := rfl
  rw [provenNonnegGo.eq_2]
  simp only [h1, h2, h3, hmemo, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.not_false,
    ha, hm, Option.isSome_some, Bool.true_or, provenNonnegGo_empty]
  have hlt : root < (Array.replicate (root + 1) (none : Option (Option Nat))).size := by simp
  rw [set!_getElem!_self _ _ hlt]
  rfl

/-! ## The per-circuit lookup loop -/

open Ix.Cert.ProgramBridge.KeyStructuralCert in
/-- Per-lookup obligation of `circuitHasForbiddenMemsegBody` against the analysis `ba`. -/
def LkOK (cv : CircuitView) (affs : Array (Option Affine)) (ba : BoolAnalysis) (lk : LookupView) :
    Prop :=
  ((affs[lk.multiplicity]?.join).bind Affine.asConst? = some 0) ∨
  (lk.args.isEmpty = false ∧ ∃ v, (affs[lk.args[0]!]?.join).bind Affine.asConst? = some v ∧
    v ≠ MEMSEG_CHANNEL) ∨
  (lk.args.isEmpty = false ∧ lk.args[0]! < cv.nodes.size ∧ ∃ ca, affs[lk.args[0]!]? = some (some ca) ∧
    ca.asConst? = none ∧ ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL)

open Ix.Cert.ProgramBridge.KeyStructuralCert in
theorem circuitHasForbiddenMemsegBody_false (cv : CircuitView) (affs : Array (Option Affine))
    (hall : ∀ lk ∈ cv.lookups.toList, LkOK cv affs (BoolAnalysis.build cv.nodes cv.zeros affs) lk) :
    circuitHasForbiddenMemsegBody cv affs = false := by
  unfold circuitHasForbiddenMemsegBody
  extract_lets baOpt0 gCache0 built baOpt1
  have hb : built = BoolAnalysis.build cv.nodes cv.zeros affs := rfl
  have hb1 : baOpt1 = some built := rfl
  clear_value baOpt1 built
  subst hb1 hb
  rw [Id.run_bind]
  generalize hres : (forIn (m := Id) cv.lookups (none, baOpt0, gCache0) _).run = res
  have hP : res.1 = none ∧ (res.2.1 = none ∨ res.2.1 = some (BoolAnalysis.build cv.nodes cv.zeros affs)) := by
    rw [← hres]
    refine forIn_array_inv
      (fun s : Option Bool × Option BoolAnalysis × Std.HashMap.Raw Nat BoolAnalysis =>
        s.1 = none ∧ (s.2.1 = none ∨ s.2.1 = some (BoolAnalysis.build cv.nodes cv.zeros affs)))
      _ _ _ ⟨rfl, Or.inl rfl⟩ ?_
    intro lk hlk s hs
    obtain ⟨_, hba⟩ := hs
    rcases hall lk hlk with h0 | ⟨hne, v, hv, hv16⟩ | ⟨hne, hlt, ca, hca, hnc, m, hm, hm16⟩
    · dsimp only
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact ⟨rfl, hba⟩
    · dsimp only
      have h0 : ((affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0) = false ∨
          ((affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0) = true := by
        cases (affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0 <;> simp
      rcases h0 with h0 | h0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, hne, hv]
        have : (v == MEMSEG_CHANNEL) = false := beq_false_of_ne hv16
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hba⟩
      · simp only [h0, ↓reduceIte]
        exact ⟨rfl, hba⟩
    · dsimp only
      have hchA : affs[lk.args[0]!]?.join = some ca := by rw [hca]; rfl
      have hbnd := provenNonnegUpperBound_of_bound (BoolAnalysis.build cv.nodes cv.zeros affs)
        cv.nodes cv.zeros (lk.args[0]!) affs s.2.2 hlt ca hca m hm
      have h0 : ((affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0) = false ∨
          ((affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0) = true := by
        cases (affs[lk.multiplicity]?.join).bind Affine.asConst? == some 0 <;> simp
      rcases h0 with h0 | h0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, hne, hchA, Option.bind_some, hnc]
        rcases hba with hba | hba <;> rw [hba] <;> dsimp only <;>
        · simp only [pure_bind]
          by_cases hpb : (BoolAnalysis.build cv.nodes cv.zeros affs).isProvenBoolAff ca = true
          · simp only [hpb, ↓reduceIte]
            exact ⟨rfl, Or.inr rfl⟩
          · simp only [hpb, ↓reduceIte, hbnd, hm16]
            exact ⟨rfl, Or.inr rfl⟩
      · simp only [h0, ↓reduceIte]
        exact ⟨rfl, hba⟩
  obtain ⟨hr, _⟩ := hP
  dsimp only
  rw [hr]
  rfl

end Ix.Cert.ProgramBridge.DynamicMemsegCert

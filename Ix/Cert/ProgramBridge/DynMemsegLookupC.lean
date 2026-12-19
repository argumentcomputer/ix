import Ix.Cert.ProgramBridge.DynMemsegClique

set_option autoImplicit false

/-! # Lookup-Level Bounds with Negative Boolean Terms (Tier C)

Extends `DynMemsegLookup` and `DynMemsegClique` to affine channel tags that contain negative
boolean terms (`coeff ≥ GOLDILOCKS_P_MINUS_1 - 63`), covering the two non-negativity rules in
`BoolAnalysis.nonnegBoolAffBoundUnpeeled` used across the shipped dynamic-channel circuits:

1. **Bucket dominance (`unpeeled_buckets` / `nonnegBoolAffBound_buckets`):** every negative term
   column `n` is dominated (`n = p ∨ p ∈ ba.varLe[n]`) by a non-dropped positive column `p`, and
   the negative terms are pairwise disjoint (`varsDisjoint`).
2. **Sum-ancestor dominance (`unpeeled_sum_anc` / `nonnegBoolAffBound_sumAnc`):** `a.c = 0`, at
   least one positive column survives `dropZeroVars`, the negative terms are pairwise disjoint
   (forming a single clique), and each negative column `n` has an ancestor `aid ∈ ba.varAnc[n]`
   whose affine `ba.affs[aid]!` is a pure `+1` sum of columns that are either surviving positives
   or disjoint from `n`.

Both compose with `tight_bound_signed`, the signed generalization of `tight_bound` that skips
negative terms just as `tightCliqueUpperBound` does.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-! ## Signed Terms and `dropZeroVars` Survival -/

/-- Whether a Goldilocks term coefficient lies in the positive range `[1, 64]`. -/
def isPosCoeff (c : Nat) : Bool := decide (1 ≤ c) && decide (c ≤ 64)

/-- Every term is a current-row boolean column with positive (`[1, 64]`) or negative
(`≥ GOLDILOCKS_P_MINUS_1 - 63`) coefficient. -/
def SignedTerms (ba : BoolAnalysis) (ts : List (Nat × Nat)) : Prop :=
  ∀ t ∈ ts, t.1 % 2 = 0 ∧ ba.varBool.contains (t.1 / 2) = true ∧
    ((1 ≤ t.2 ∧ t.2 ≤ 64) ∨ GOLDILOCKS_P_MINUS_1 - 63 ≤ t.2)

theorem SignedTerms.sublist {ba : BoolAnalysis} {ts us : List (Nat × Nat)} (h : SignedTerms ba us)
    (hs : ts.Sublist us) : SignedTerms ba ts := fun t ht => h t (hs.subset ht)

/-- Positive terms of an affine term list. -/
def posTermsOf (ts : List (Nat × Nat)) : List (Nat × Nat) :=
  ts.filter (fun t => isPosCoeff t.2)

/-- Negative terms of an affine term list. -/
def negTermsOf (ts : List (Nat × Nat)) : List (Nat × Nat) :=
  ts.filter (fun t => !isPosCoeff t.2)

/-- Multiplicity-expanded positive column list matching `nonnegBoolAffBoundUnpeeled`'s `pos`. -/
def posColsOf (ts : List (Nat × Nat)) : List Nat :=
  (posTermsOf ts).flatMap (fun t => List.replicate t.2 (t.1 / 2))

/-- Multiplicity-expanded negative column list matching `nonnegBoolAffBoundUnpeeled`'s `neg`. -/
def negColsOf (ts : List (Nat × Nat)) : List Nat :=
  (negTermsOf ts).flatMap (fun t => List.replicate ((GOLDILOCKS_P_MINUS_1 - t.2) + 1) (t.1 / 2))

theorem isPosCoeff_of_neg {c : Nat} (h : GOLDILOCKS_P_MINUS_1 - 63 ≤ c) :
    isPosCoeff c = false := by
  unfold isPosCoeff
  unfold GOLDILOCKS_P_MINUS_1 at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (by omega)

theorem posTermsOf_sublist {ts us : List (Nat × Nat)} (hs : ts.Sublist us) :
    (posTermsOf ts).Sublist (posTermsOf us) := hs.filter _

theorem negTermsOf_sublist {ts us : List (Nat × Nat)} (hs : ts.Sublist us) :
    (negTermsOf ts).Sublist (negTermsOf us) := hs.filter _

private theorem flatMap_sublist {α β : Type} (f : α → List β) :
    ∀ {l1 l2 : List α}, l1.Sublist l2 → (l1.flatMap f).Sublist (l2.flatMap f)
  | _, _, .slnil => .slnil
  | _, _, .cons _ h => List.Sublist.trans (flatMap_sublist f h) (List.sublist_append_right _ _)
  | _, _, .cons_cons _ h => List.Sublist.append (List.Sublist.refl _) (flatMap_sublist f h)

theorem posColsOf_sublist {ts us : List (Nat × Nat)} (hs : ts.Sublist us) :
    (posColsOf ts).Sublist (posColsOf us) :=
  flatMap_sublist _ (posTermsOf_sublist hs)

theorem negColsOf_sublist {ts us : List (Nat × Nat)} (hs : ts.Sublist us) :
    (negColsOf ts).Sublist (negColsOf us) :=
  flatMap_sublist _ (negTermsOf_sublist hs)

theorem dropZeroVars_keep_mem (ba : BoolAnalysis) (a : Affine) {k c : Nat}
    (hmem : (k, c) ∈ a.terms.toList) (hk : k % 2 = 0)
    (hnz : ba.zeroVars.contains (k / 2) = false) :
    (k, c) ∈ (ba.dropZeroVars a).terms.toList := by
  unfold dropZeroVars
  split
  · exact hmem
  · simp only [Array.toList_filter, List.mem_filter]
    exact ⟨hmem, by simp [hk, hnz]⟩

theorem mem_posColsOf_dropZeroVars (ba : BoolAnalysis) (a : Affine)
    (hs : SignedTerms ba a.terms.toList) {p : Nat} (hp : p ∈ posColsOf a.terms.toList)
    (hnz : ba.zeroVars.contains p = false) :
    p ∈ posColsOf (ba.dropZeroVars a).terms.toList := by
  unfold posColsOf posTermsOf at hp ⊢
  rw [List.mem_flatMap] at hp ⊢
  obtain ⟨t, ht, hrep⟩ := hp
  rw [List.mem_filter] at ht
  obtain ⟨hmem, hpc⟩ := ht
  have hk := (hs t hmem).1
  have hcol : p = t.1 / 2 := (List.mem_replicate.mp hrep).2
  have hmem' : t ∈ (ba.dropZeroVars a).terms.toList := by
    obtain ⟨k, c⟩ := t
    exact dropZeroVars_keep_mem ba a hmem hk (hcol ▸ hnz)
  exact ⟨t, List.mem_filter.mpr ⟨hmem', hpc⟩, hrep⟩

/-! ## Signed `tightCliqueUpperBound` -/

theorem tc1_list_signed (ba : BoolAnalysis) :
    ∀ (L : List (Nat × Nat)) (acc : Array (Nat × Nat)), SignedTerms ba L →
      (forIn (m := Id) L (none, acc) (TC.loop1 ba)).run =
        (none, ⟨acc.toList ++ (posTermsOf L).map fun t => (t.1 / 2, t.2)⟩)
  | [], acc, _ => by simp [posTermsOf]
  | x :: L, acc, hs => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨hk, hvb, hc⟩ := hs x (List.mem_cons_self ..)
    have htail : SignedTerms ba L := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    obtain ⟨k, coeff⟩ := x
    dsimp only at hk hvb hc
    have h1 : (k % 2 != 0) = false := by simp [hk]
    have h2 : (!ba.varBool.contains (k / 2)) = false := by simp [hvb]
    rcases hc with ⟨hlo, hhi⟩ | hneg
    · have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = true := by simp [hlo, hhi]
      have hstep : (TC.loop1 ba (k, coeff) (none, acc)).run = .yield (none, acc.push (k / 2, coeff)) := by
        unfold TC.loop1
        dsimp only
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hstep, tc1_list_signed ba L _ htail]
      simp [posTermsOf, isPosCoeff, hlo, hhi]
    · have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = false := isPosCoeff_of_neg hneg
      have h4 : decide (coeff ≥ GOLDILOCKS_P_MINUS_1 - 63) = true := decide_eq_true hneg
      have hstep : (TC.loop1 ba (k, coeff) (none, acc)).run = .yield (none, acc) := by
        unfold TC.loop1
        dsimp only
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hneg]
        rfl
      rw [hstep, tc1_list_signed ba L _ htail]
      simp [posTermsOf, isPosCoeff, h3]

/-- **Signed greedy-clique bound:** generalizes `tight_bound` to tags with negative boolean terms
(which `tightCliqueUpperBound` ignores). -/
theorem tight_bound_signed (ba : BoolAnalysis) (a : Affine) (B : List Nat) (M : Nat)
    (hs : SignedTerms ba a.terms.toList) (hM : ∀ t ∈ posTermsOf a.terms.toList, t.2 ≤ M)
    (hpw : (posTermsOf a.terms.toList).Pairwise (OutRel ba B))
    (hb : a.c + (((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M ≤
      MAX_NONNEG_SEND_BOUND) :
    ∃ t, ba.tightCliqueUpperBound a = some t ∧
      t ≤ a.c + (((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M := by
  have hnot : ¬ (a.c > MAX_NONNEG_SEND_BOUND) := by
    have : a.c ≤ a.c + (((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
      Nat.le_add_right _ _
    omega
  unfold tightCliqueUpperBound
  rw [ite_eq_right hnot]
  prog_step
  rw [Id.run_bind]
  generalize hp : (forIn (m := Id) a.terms _ _).run = p
  replace hp : (forIn a.terms (none, #[]) (TC.loop1 ba)).run = p := hp
  rw [← Array.forIn_toList, tc1_list_signed ba a.terms.toList #[] hs] at hp
  subst hp
  prog_step 3
  rw [Id.run_bind]
  generalize hc : (forIn (m := Id) (Array.qsort _ _) _ _).run = cl
  generalize hpt : (⟨(#[] : Array (Nat × Nat)).toList ++ (posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2)⟩ :
    Array (Nat × Nat)) = pt at hc
  generalize hlt : (fun x y : Nat × Nat =>
    if (x.snd != y.snd) = true then decide (x.snd > y.snd) else decide (x.fst < y.fst)) = lt at hc
  replace hc : (forIn (pt.qsort lt) #[] (TC.loop2 ba)).run = cl := hc
  rw [← Array.forIn_toList] at hc
  have hptl : pt.toList = (posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2) := by
    rw [← hpt]; simp
  have hperm : (pt.qsort lt).toList.Perm ((posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2)) := by
    rw [← hptl]
    exact (Array.perm_iff_toList_perm.mp (Ix.CompileCert.Canon.qsort_perm pt lt))
  have hpw' : (pt.qsort lt).toList.Pairwise
      (fun e x => e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true) := by
    have hsym : ∀ {x y : Nat × Nat}, (x.1 ∈ B ∨ y.1 ∈ B ∨
        (ba.varsDisjoint x.1 y.1 = true ∧ ba.varsDisjoint y.1 x.1 = true)) →
        (y.1 ∈ B ∨ x.1 ∈ B ∨ (ba.varsDisjoint y.1 x.1 = true ∧ ba.varsDisjoint x.1 y.1 = true)) := by
      intro x y h
      rcases h with h | h | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    have hmap : ((posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2)).Pairwise
        (fun x y : Nat × Nat => x.1 ∈ B ∨ y.1 ∈ B ∨
          (ba.varsDisjoint x.1 y.1 = true ∧ ba.varsDisjoint y.1 x.1 = true)) := by
      rw [List.pairwise_map]
      exact hpw
    have := (hperm.pairwise_iff (fun h => hsym h)).mpr hmap
    exact this.imp fun h => by
      rcases h with h | h | ⟨_, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h2)
  have hMs : ∀ x ∈ (pt.qsort lt).toList, x.2 ≤ M := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hperm.subset hx)
    exact hM t ht
  have hI0 : CliqueInv ba B M [] (#[] : Array (Array Nat × Nat)) :=
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, Or.inl (by simp)⟩
  have hI := cliqueInv_list ba B M (pt.qsort lt).toList [] #[] hI0 hMs (by simpa using hpw')
  rw [hc] at hI
  simp only [List.nil_append] at hI
  have hcnt : ((pt.qsort lt).toList.filter (fun e => decide (e.1 ∈ B))).length =
      ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length := by
    rw [(hperm.filter _).length_eq, List.filter_map, List.length_map]
    rfl
  have hsize : cl.size ≤ ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 := by
    rw [← hcnt]
    rcases hI.count with h | ⟨h, _⟩ <;> omega
  have hclM : ∀ q ∈ cl.toList, q.2 ≤ M := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have := hI.maxC j (by simpa using hj)
    rw [getElem!_pos cl j (by simpa using hj)] at this
    simpa using this
  prog_step 2
  rw [Id.run_bind]
  generalize hs3 : (forIn (m := Id) cl _ _).run = s
  replace hs3 : (forIn cl (none, a.c) TC.loop3).run = s := hs3
  rw [← Array.forIn_toList] at hs3
  have hb2 : a.c + cl.toList.length * M ≤ MAX_NONNEG_SEND_BOUND := by
    have : cl.toList.length * M ≤
        (((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
      Nat.mul_le_mul_right M (by simpa using hsize)
    omega
  obtain ⟨sv, hsv, hle⟩ := tc3_list M cl.toList a.c hclM hb2
  rw [hsv] at hs3
  subst hs3
  prog_step 3
  refine ⟨sv, rfl, ?_⟩
  have : cl.toList.length * M ≤
      (((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
    Nat.mul_le_mul_right M (by simpa using hsize)
  omega

/-! ## Loop Decomposition of `nonnegBoolAffBoundUnpeeled` -/

split_forIn_bodies BoolAnalysis.nonnegBoolAffBoundUnpeeled as UN
split_forIn_bodies UN.loop2 as UNB
split_forIn_bodies UN.loop3 as UNC
split_forIn_bodies UN.loop5 as UNS

private theorem forIn_range'_push (col : Nat) :
    ∀ (s k : Nat) (arr : Array Nat),
      (forIn (m := Id) (List.range' s k 1) arr (fun _ a => pure (.yield (a.push col)))).run.toList =
        arr.toList ++ List.replicate k col
  | _, 0, arr => by simp
  | s, k + 1, arr => by
    rw [List.range'_succ, List.forIn_cons, Id.run_bind]
    have ih := forIn_range'_push col (s + 1) k (arr.push col)
    simpa [List.replicate_succ, List.append_assoc] using ih

private theorem forIn_range_push (col k : Nat) (arr : Array Nat) :
    (forIn (m := Id) [:k] arr (fun _ a => pure (.yield (a.push col)))).run.toList =
      arr.toList ++ List.replicate k col := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrng : List.range' [:k].start [:k].size [:k].step = List.range' 0 k 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrng]
  exact forIn_range'_push col 0 k arr

/-- Loop 1 of `nonnegBoolAffBoundUnpeeled` on signed terms extracts exact `pos` and `neg`
lists and sums positive coefficients. -/
theorem un1_list (ba : BoolAnalysis) :
    ∀ (L : List (Nat × Nat)) (pos neg posCols : Array Nat) (pSum pMax : Nat),
      SignedTerms ba L → pMax ≤ pSum →
      let r := (forIn (m := Id) L ((none : Option (Option Nat)), pos, neg, posCols, pSum, pMax)
        (UN.loop1 ba)).run
      r.1 = none ∧
      r.2.1.toList = pos.toList ++ posColsOf L ∧
      r.2.2.1.toList = neg.toList ++ negColsOf L ∧
      r.2.2.2.2.1 = pSum + coeffSum (posTermsOf L) ∧
      r.2.2.2.2.2 ≤ r.2.2.2.2.1
  | [], pos, neg, posCols, pSum, pMax, _, hle => by
    simp [posColsOf, negColsOf, posTermsOf, negTermsOf, coeffSum, hle]
  | x :: L, pos, neg, posCols, pSum, pMax, hs, hle => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨hk, hvb, hc⟩ := hs x (List.mem_cons_self ..)
    have htail : SignedTerms ba L := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    obtain ⟨k, coeff⟩ := x
    dsimp only at hk hvb hc
    have h1 : (k % 2 != 0) = false := by simp [hk]
    have h2 : (!ba.varBool.contains (k / 2)) = false := by simp [hvb]
    rcases hc with ⟨hlo, hhi⟩ | hneg
    · have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = true := by simp [hlo, hhi]
      let pos' := (forIn (m := Id) [:coeff] pos (fun _ a => pure (.yield (a.push (k / 2))))).run
      let pMax' := if coeff > pMax then coeff else pMax
      have hstep : (UN.loop1 ba (k, coeff) (none, pos, neg, posCols, pSum, pMax)).run =
          .yield (none, pos', neg, posCols.push (k / 2), pSum + coeff, pMax') := by
        unfold UN.loop1
        dsimp only
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : coeff > pMax <;> simp only [hgt, ↓reduceIte, pMax', pos'] <;> rfl
      rw [hstep]
      have hle' : pMax' ≤ pSum + coeff := by
        dsimp only [pMax']; split <;> omega
      have ih := un1_list ba L pos' neg (posCols.push (k / 2)) (pSum + coeff) pMax' htail hle'
      obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := ih
      refine ⟨hI1, ?_, ?_, ?_, hI5⟩
      · rw [hI2, forIn_range_push]
        simp [posColsOf, posTermsOf, isPosCoeff, hlo, hhi, List.append_assoc]
      · rw [hI3]
        simp [negColsOf, negTermsOf, isPosCoeff, hlo, hhi]
      · rw [hI4]
        simp [posTermsOf, isPosCoeff, hlo, hhi, coeffSum]
        omega
    · have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = false := isPosCoeff_of_neg hneg
      let d := (GOLDILOCKS_P_MINUS_1 - coeff) + 1
      let neg' := (forIn (m := Id) [:d] neg (fun _ a => pure (.yield (a.push (k / 2))))).run
      have hstep : (UN.loop1 ba (k, coeff) (none, pos, neg, posCols, pSum, pMax)).run =
          .yield (none, pos, neg', posCols, pSum, pMax) := by
        unfold UN.loop1
        dsimp only
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hneg]
        rfl
      rw [hstep]
      have ih := un1_list ba L pos neg' posCols pSum pMax htail hle
      obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := ih
      refine ⟨hI1, ?_, ?_, ?_, hI5⟩
      · rw [hI2]
        unfold posColsOf posTermsOf
        rw [List.filter_cons_of_neg (by simp [isPosCoeff_of_neg hneg])]
      · rw [hI3, forIn_range_push]
        unfold negColsOf negTermsOf
        rw [List.filter_cons_of_pos (by simp [isPosCoeff_of_neg hneg])]
        simp [d, List.append_assoc]
      · rw [hI4]
        unfold posTermsOf
        rw [List.filter_cons_of_neg (by simp [isPosCoeff_of_neg hneg])]

/-! ## Path 1: Bucket Dominance (`BUCKETS`) -/

private theorem unb_list (ba : BoolAnalysis) (pos : Array Nat) (n : Nat) (bkts : Array (Array Nat)) :
    ∀ L : List Nat,
      (∀ pi ∈ L, (bkts[pi]!.all fun m => ba.varsDisjoint n m) = true) →
      (∃ pi ∈ L, (n == pos[pi]! || (ba.varLe.getD n rawSetEmpty).contains pos[pi]!) = true) →
      ∃ pi ∈ L, (forIn (m := Id) L (bkts, false) (UNB.loop1 ba pos n)).run =
        (bkts.set! pi (bkts[pi]!.push n), true)
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | pi :: L, hall, ⟨pw, hpw, hdom⟩ => by
    rw [List.forIn_cons, Id.run_bind]
    have hdisj := hall pi (List.mem_cons_self ..)
    unfold UNB.loop1
    dsimp only
    by_cases hd : (n == pos[pi]! || (ba.varLe.getD n rawSetEmpty).contains pos[pi]!) = true
    · simp only [hd, hdisj, Bool.and_self, ↓reduceIte]
      exact ⟨pi, List.mem_cons_self .., rfl⟩
    · have hdf : (n == pos[pi]! || (ba.varLe.getD n rawSetEmpty).contains pos[pi]!) = false := by
        simpa using hd
      simp only [hdf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hpwL : pw ∈ L := by
        rcases List.mem_cons.mp hpw with rfl | h
        · rw [hdom] at hdf; cases hdf
        · exact h
      obtain ⟨pi', hpi', hrun⟩ := unb_list ba pos n bkts L
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨pw, hpwL, hdom⟩
      exact ⟨pi', List.mem_cons_of_mem _ hpi', hrun⟩

private def BktInv (sz : Nat) (pre : List Nat) (bkts : Array (Array Nat)) : Prop :=
  bkts.size = sz ∧ ∀ pi < sz, ∀ m ∈ bkts[pi]!.toList, m ∈ pre

private theorem un2_list (ba : BoolAnalysis) (pos : Array Nat) :
    ∀ (L pre : List Nat) (bkts : Array (Array Nat)),
      BktInv pos.size pre bkts →
      (pre ++ L).Pairwise (fun m n => ba.varsDisjoint n m = true) →
      (∀ n ∈ L, ∃ p ∈ pos.toList, n = p ∨ (ba.varLe.getD n rawSetEmpty).contains p = true) →
      (forIn (m := Id) L (bkts, true) (UN.loop2 ba pos)).run.2 = true
  | [], _, _, _, _, _ => rfl
  | n :: L, pre, bkts, hI, hpw, hdom => by
    rw [List.forIn_cons, Id.run_bind]
    have hdisj : ∀ m ∈ pre, ba.varsDisjoint n m = true := by
      intro m hm
      rw [List.pairwise_append] at hpw
      exact hpw.2.2 m hm n (List.mem_cons_self ..)
    have hall : ∀ pi ∈ List.range' 0 pos.size 1,
        (bkts[pi]!.all fun m => ba.varsDisjoint n m) = true := by
      intro pi hpi
      rw [mem_range'_iff] at hpi
      rw [Array.all_eq_true_iff_forall_mem]
      intro m hm
      exact hdisj m (hI.2 pi (by omega) m (Array.mem_toList_iff.mpr hm))
    obtain ⟨p, hp, hnp⟩ := hdom n (List.mem_cons_self ..)
    obtain ⟨pw, hpwlt, hpweq⟩ := List.getElem_of_mem hp
    have hpwlt' : pw < pos.size := by simpa using hpwlt
    have hppos : pos[pw]! = p := by rw [getElem!_pos pos pw hpwlt']; simpa using hpweq
    have hpw_mem : pw ∈ List.range' 0 pos.size 1 := by rw [mem_range'_iff]; omega
    have hpw_dom : (n == pos[pw]! || (ba.varLe.getD n rawSetEmpty).contains pos[pw]!) = true := by
      rw [hppos]
      rcases hnp with rfl | hle
      · simp
      · simp [hle]
    obtain ⟨pi, hpi, hrun⟩ := unb_list ba pos n bkts (List.range' 0 pos.size 1) hall
      ⟨pw, hpw_mem, hpw_dom⟩
    have hpilt : pi < pos.size := by rw [mem_range'_iff] at hpi; omega
    have hstep : (UN.loop2 ba pos n (bkts, true)).run =
        .yield (bkts.set! pi (bkts[pi]!.push n), true) := by
      unfold UN.loop2
      dsimp only
      rw [Id.run_bind]
      generalize hr' : (forIn (m := Id) [:pos.size] (bkts, false) _).run = r'
      replace hr' : (forIn [:pos.size] (bkts, false) (UNB.loop1 ba pos n)).run = r' := hr'
      have hr : (forIn (m := Id) [:pos.size] (bkts, false) (UNB.loop1 ba pos n)).run =
          (bkts.set! pi (bkts[pi]!.push n), true) := by
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have hrng : List.range' [:pos.size].start [:pos.size].size [:pos.size].step =
            List.range' 0 pos.size 1 := by simp [Std.Legacy.Range.size]
        rw [hrng]
        exact hrun
      rw [hr] at hr'
      subst hr'
      rfl
    rw [hstep]
    have hI' : BktInv pos.size (pre ++ [n]) (bkts.set! pi (bkts[pi]!.push n)) := by
      refine ⟨by simp [hI.1], fun j hj m hm => ?_⟩
      by_cases hji : pi = j
      · subst hji
        have hpib : pi < bkts.size := by rw [hI.1]; exact hpilt
        rw [set!_getElem!_self bkts _ hpib, Array.toList_push, List.mem_append,
          List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact List.mem_append_left _ (hI.2 pi hj m hm)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [set!_getElem!_ne bkts _ hji] at hm
        exact List.mem_append_left _ (hI.2 j hj m hm)
    exact un2_list ba pos L (pre ++ [n]) _ hI' (by simpa using hpw)
      (fun x hx => hdom x (List.mem_cons_of_mem _ hx))

/-- **Unpeeled bucket bound:** `nonnegBoolAffBoundUnpeeled` returns `some m` (with `m = 1` or
`m ≤ c + coeffSum (posTermsOf a.terms)`) when negative terms are pairwise disjoint and each is
dominated by a positive term. -/
theorem unpeeled_buckets (ba : BoolAnalysis) (a : Affine) (hs : SignedTerms ba a.terms.toList)
    (hc64 : a.c ≤ 64)
    (hsum : a.c + coeffSum (posTermsOf a.terms.toList) ≤ MAX_NONNEG_SEND_BOUND)
    (hnegDisj : (negColsOf a.terms.toList).Pairwise
      (fun u v => ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true))
    (hdom : ∀ n ∈ negColsOf a.terms.toList, ∃ p ∈ posColsOf a.terms.toList,
      n = p ∨ (ba.varLe.getD n rawSetEmpty).contains p = true) :
    ∃ m, ba.nonnegBoolAffBoundUnpeeled a = some m ∧
      (m = 1 ∨ m ≤ a.c + coeffSum (posTermsOf a.terms.toList)) := by
  unfold nonnegBoolAffBoundUnpeeled
  by_cases hpb : ba.isProvenBoolAff a = true
  · simp only [hpb, ↓reduceIte]
    exact ⟨1, rfl, Or.inl rfl⟩
  · have hc64' : ¬ a.c > 64 := by omega
    simp only [hpb, Bool.false_eq_true, hc64', ↓reduceIte]
    rw [Id.run_bind]
    generalize hr1 : (forIn (m := Id) a.terms _ _).run = r1
    replace hr1 : (forIn a.terms ((none : Option (Option Nat)), #[], #[], #[], 0, 0)
        (UN.loop1 ba)).run = r1 := hr1
    rw [← Array.forIn_toList] at hr1
    have h1 := un1_list ba a.terms.toList #[] #[] #[] 0 0 hs (Nat.le_refl 0)
    rw [hr1] at h1
    obtain ⟨h1ret, h1pos, h1neg, h1sum, h1max⟩ := h1
    simp only [List.nil_append, Nat.zero_add] at h1pos h1neg h1sum
    obtain ⟨ret, pos, neg, posCols, pSum, pMax⟩ := r1
    dsimp only at h1ret h1pos h1neg h1sum h1max
    subst h1ret
    dsimp only
    have hub : (if (decide (posCols.size ≥ 2) && ba.allPairsDisjoint posCols) = true
        then pMax else pSum) ≤ coeffSum (posTermsOf a.terms.toList) := by
      split <;> omega
    have hnot : ¬ (a.c + (if (decide (posCols.size ≥ 2) && ba.allPairsDisjoint posCols) = true
        then pMax else pSum) > MAX_NONNEG_SEND_BOUND) := by omega
    rw [ite_eq_right hnot]
    by_cases hne : neg.isEmpty = true
    · simp only [hne, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (by omega)⟩
    · have hnef : neg.isEmpty = false := by simpa using hne
      simp only [hnef, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : (decide (a.c ≥ 1) && (decide (neg.size ≤ a.c) || ba.allPairsDisjoint neg)) = true
      · simp only [hge, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (by omega)⟩
      · have hgef : (decide (a.c ≥ 1) && (decide (neg.size ≤ a.c) || ba.allPairsDisjoint neg)) = false := by
          simpa using hge
        simp only [hgef, Bool.false_eq_true, ↓reduceIte]
        rw [Id.run_bind]
        generalize hr2 : (forIn (m := Id) neg _ _).run = r2
        replace hr2 : (forIn neg (Array.replicate pos.size #[], true) (UN.loop2 ba pos)).run = r2 := hr2
        rw [← Array.forIn_toList] at hr2
        have hI0 : BktInv pos.size [] (Array.replicate pos.size #[]) := by
          refine ⟨by simp, fun pi hpi m hm => ?_⟩
          have : (Array.replicate pos.size (#[] : Array Nat))[pi]! = #[] := by
            rw [getElem!_pos _ pi (by simp [hpi])]; simp
          rw [this] at hm; cases hm
        have hpw' : ([] ++ neg.toList).Pairwise (fun m n => ba.varsDisjoint n m = true) := by
          rw [List.nil_append, h1neg]
          exact hnegDisj.imp fun h => h.2
        have hdom' : ∀ n ∈ neg.toList, ∃ p ∈ pos.toList,
            n = p ∨ (ba.varLe.getD n rawSetEmpty).contains p = true := by
          rw [h1neg, h1pos]; exact hdom
        have hallP : r2.2 = true := by
          rw [← hr2]
          exact un2_list ba pos neg.toList [] _ hI0 hpw' hdom'
        obtain ⟨bkts, allP⟩ := r2
        dsimp only at hallP
        subst hallP
        dsimp only
        exact ⟨_, rfl, Or.inr (by omega)⟩

/-! ## Path 2: Sum-Ancestor Dominance (`SUM_ANC`) -/

private theorem un3_step_single (ba : BoolAnalysis) (pre : Array Nat) (x : Nat)
    (hdisj : ∀ m ∈ pre.toList, ba.varsDisjoint x m = true) :
    (UN.loop3 ba x #[pre]).run = .yield #[pre.push x] := by
  unfold UN.loop3
  dsimp only
  rw [Id.run_bind]
  generalize hr' : (forIn (m := Id) [:1] (#[pre], false) _).run = r'
  replace hr' : (forIn [:1] (#[pre], false) (UNC.loop1 ba x)).run = r' := hr'
  have h0 : (forIn (m := Id) [:1] (#[pre], false) (UNC.loop1 ba x)).run = (#[pre.push x], true) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrng : List.range' [:1].start [:1].size [:1].step = [0] := rfl
    rw [hrng, List.forIn_cons, Id.run_bind]
    have hall : (pre.all fun m => ba.varsDisjoint x m) = true := by
      rw [Array.all_eq_true_iff_forall_mem]
      intro m hm
      exact hdisj m (Array.mem_toList_iff.mpr hm)
    have h1 : (UNC.loop1 ba x 0 (#[pre], false)).run = .done (#[pre.push x], true) := by
      unfold UNC.loop1
      dsimp only
      have hget : (#[pre] : Array (Array Nat))[0]! = pre := rfl
      rw [hget, ite_eq_left hall]
      rfl
    rw [h1]
    rfl
  rw [h0] at hr'
  subst hr'
  rfl

private theorem un3_list_single (ba : BoolAnalysis) :
    ∀ (L : List Nat) (pre : Array Nat),
      (pre.toList ++ L).Pairwise (fun m n => ba.varsDisjoint n m = true) →
      (forIn (m := Id) L #[pre] (UN.loop3 ba)).run = #[⟨pre.toList ++ L⟩]
  | [], pre, _ => by simp
  | x :: L, pre, hpw => by
    rw [List.forIn_cons, Id.run_bind]
    have hdisj : ∀ m ∈ pre.toList, ba.varsDisjoint x m = true := by
      intro m hm
      rw [List.pairwise_append] at hpw
      exact hpw.2.2 m hm x (List.mem_cons_self ..)
    rw [un3_step_single ba pre x hdisj]
    have hpw' : ((pre.push x).toList ++ L).Pairwise (fun m n => ba.varsDisjoint n m = true) := by
      simpa [Array.toList_push, List.append_assoc] using hpw
    have ih := un3_list_single ba L (pre.push x) hpw'
    simpa [Array.toList_push, List.append_assoc] using ih

private theorem un3_single_clique (ba : BoolAnalysis) (neg : Array Nat)
    (hne : neg.isEmpty = false)
    (hpw : neg.toList.Pairwise (fun m n => ba.varsDisjoint n m = true)) :
    (forIn (m := Id) neg #[] (UN.loop3 ba)).run = #[neg] := by
  cases neg with
  | mk xs =>
    rw [← Array.forIn_toList]
    cases xs with
    | nil =>
      have : (#[] : Array Nat).isEmpty = true := rfl
      rw [this] at hne; cases hne
    | cons x xs =>
      rw [List.forIn_cons, Id.run_bind]
      have hfirst : (UN.loop3 ba x #[]).run = .yield #[#[x]] := by
        unfold UN.loop3
        dsimp only
        rw [Id.run_bind]
        have h0 : (forIn (m := Id) [:0] ((#[] : Array (Array Nat)), false) (UNC.loop1 ba x)).run = (#[], false) := by
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          have hrng : List.range' [:0].start [:0].size [:0].step = [] := rfl
          rw [hrng]; rfl
        generalize hr' : (forIn (m := Id) [:0] ((#[] : Array (Array Nat)), false) _).run = r'
        replace hr' : (forIn [:0] ((#[] : Array (Array Nat)), false) (UNC.loop1 ba x)).run = r' := hr'
        rw [h0] at hr'; subst hr'; rfl
      rw [hfirst]
      have ih := un3_list_single ba xs #[x] (by simpa using hpw)
      simpa using ih

private theorem un4_list :
    ∀ (L : List Nat) (s : Std.HashSet.Raw Nat), s.WF →
      let s' := (forIn (m := Id) L s UN.loop4).run
      s'.WF ∧ ∀ p, (s.contains p = true ∨ p ∈ L) → s'.contains p = true
  | [], s, hw => ⟨hw, fun _ h => h.elim id (fun hm => by cases hm)⟩
  | x :: L, s, hw => by
    rw [List.forIn_cons, Id.run_bind]
    have hstep : (UN.loop4 x s).run = .yield (s.insert x) := rfl
    rw [hstep]
    have ih := un4_list L (s.insert x) hw.insert
    refine ⟨ih.1, fun p hp => ih.2 p ?_⟩
    rcases hp with h | h
    · exact Or.inl (by rw [Std.HashSet.Raw.contains_insert hw]; simp [h])
    · rcases List.mem_cons.mp h with rfl | hL
      · exact Or.inl (by rw [Std.HashSet.Raw.contains_insert hw]; simp)
      · exact Or.inr hL

private theorem array_find?_isSome_of_exists {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∃ x ∈ xs.toList, p x = true) : ∃ x, xs.find? p = some x := by
  cases hf : xs.find? p with
  | some x => exact ⟨x, rfl⟩
  | none =>
    exfalso
    obtain ⟨x, hx, hpx⟩ := h
    have hnone := Array.find?_eq_none.mp hf x (Array.mem_toList_iff.mp hx)
    rw [hpx] at hnone
    exact hnone rfl

private theorem uns1_step_true (ba : BoolAnalysis) (availPos : Std.HashSet.Raw Nat) (n : Nat)
    (u : Std.HashSet.Raw Nat)
    (hanc : ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
      let sAff := ba.affs[aid]!
      sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
        ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
          (availPos.contains (t.1 / 2) = true ∨ ba.varsDisjoint n (t.1 / 2) = true)) :
    ∃ u', (UNS.loop1 ba availPos n (true, u)).run = .yield (true, u') := by
  obtain ⟨aid, haid, hc, hne, hts⟩ := hanc
  let pred : Nat → Bool := fun id =>
    let sAff := ba.affs[id]!
    sAff.c == 0 && !sAff.terms.isEmpty &&
      sAff.terms.all fun x =>
        x.1 % 2 == 0 && x.2 == 1 && (availPos.contains (x.1 / 2) || ba.varsDisjoint n (x.1 / 2))
  have hok : pred aid = true := by
    dsimp only [pred]
    have hall : (ba.affs[aid]!.terms.all fun x =>
        x.1 % 2 == 0 && x.2 == 1 && (availPos.contains (x.1 / 2) || ba.varsDisjoint n (x.1 / 2))) = true := by
      rw [Array.all_eq_true_iff_forall_mem]
      intro t ht
      obtain ⟨h1, h2, h3⟩ := hts t (Array.mem_toList_iff.mpr ht)
      rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
    simp [hc, hne, hall]
  obtain ⟨aid', haid'⟩ := array_find?_isSome_of_exists (ba.varAnc.getD n #[]) pred ⟨aid, haid, hok⟩
  unfold UNS.loop1
  dsimp only
  have haid'' : Array.find? (fun aid =>
      ba.affs[aid]!.c == 0 && !ba.affs[aid]!.terms.isEmpty &&
        ba.affs[aid]!.terms.all fun x =>
          x.fst % 2 == 0 && x.snd == 1 && (availPos.contains (x.fst / 2) || ba.varsDisjoint n (x.fst / 2)))
      (ba.varAnc.getD n #[]) = some aid' := haid'
  rw [haid'']
  exact ⟨_, rfl⟩

private theorem uns1_list_true (ba : BoolAnalysis) (availPos : Std.HashSet.Raw Nat) :
    ∀ (L : List Nat) (u : Std.HashSet.Raw Nat),
      (∀ n ∈ L, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
        let sAff := ba.affs[aid]!
        sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
          ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
            (availPos.contains (t.1 / 2) = true ∨ ba.varsDisjoint n (t.1 / 2) = true)) →
      (forIn (m := Id) L (true, u) (UNS.loop1 ba availPos)).run.1 = true
  | [], _, _ => rfl
  | n :: L, u, hanc => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨u', hst⟩ := uns1_step_true ba availPos n u (hanc n (List.mem_cons_self ..))
    rw [hst]
    exact uns1_list_true ba availPos L u' (fun x hx => hanc x (List.mem_cons_of_mem _ hx))

private theorem un5_single_true (ba : BoolAnalysis) (availPos : Std.HashSet.Raw Nat)
    (neg : Array Nat)
    (hanc : ∀ n ∈ neg.toList, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
      let sAff := ba.affs[aid]!
      sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
        ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
          (availPos.contains (t.1 / 2) = true ∨ ba.varsDisjoint n (t.1 / 2) = true)) :
    (forIn (m := Id) #[neg] (availPos, true) (UN.loop5 ba)).run.2 = true := by
  rw [← Array.forIn_toList]
  change (forIn (m := Id) [neg] (availPos, true) (UN.loop5 ba)).run.2 = true
  rw [List.forIn_cons, Id.run_bind]
  have hstep : ∃ ap', (UN.loop5 ba neg (availPos, true)).run = .yield (ap', true) := by
    unfold UN.loop5
    dsimp only
    rw [Id.run_bind]
    generalize hr : (forIn (m := Id) neg (true, rawSetEmpty) _).run = r
    replace hr : (forIn neg (true, rawSetEmpty) (UNS.loop1 ba availPos)).run = r := hr
    rw [← Array.forIn_toList] at hr
    have hr1 : r.1 = true := by rw [← hr]; exact uns1_list_true ba availPos neg.toList rawSetEmpty hanc
    obtain ⟨ok, used⟩ := r
    dsimp only at hr1
    subst hr1
    exact ⟨_, rfl⟩
  obtain ⟨ap', hst⟩ := hstep
  rw [hst]
  rfl

/-- **Unpeeled sum-ancestor bound:** `nonnegBoolAffBoundUnpeeled` returns `some m` (with `m = 1`
or `m ≤ coeffSum (posTermsOf a.terms)`) when `a.c = 0`, `pos` is nonempty, negative terms are
pairwise disjoint, and each negative term has a covering ancestor in `ba.varAnc`. -/
theorem unpeeled_sum_anc (ba : BoolAnalysis) (a : Affine) (hs : SignedTerms ba a.terms.toList)
    (hc0 : a.c = 0)
    (hsum : coeffSum (posTermsOf a.terms.toList) ≤ MAX_NONNEG_SEND_BOUND)
    (hposNe : posColsOf a.terms.toList ≠ [])
    (hnegDisj : (negColsOf a.terms.toList).Pairwise
      (fun u v => ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true))
    (hanc : ∀ n ∈ negColsOf a.terms.toList, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
      let sAff := ba.affs[aid]!
      sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
        ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
          (t.1 / 2 ∈ posColsOf a.terms.toList ∨ ba.varsDisjoint n (t.1 / 2) = true)) :
    ∃ m, ba.nonnegBoolAffBoundUnpeeled a = some m ∧
      (m = 1 ∨ m ≤ coeffSum (posTermsOf a.terms.toList)) := by
  unfold nonnegBoolAffBoundUnpeeled
  by_cases hpb : ba.isProvenBoolAff a = true
  · simp only [hpb, ↓reduceIte]
    exact ⟨1, rfl, Or.inl rfl⟩
  · have hc64' : ¬ a.c > 64 := by omega
    simp only [hpb, Bool.false_eq_true, hc64', ↓reduceIte]
    rw [Id.run_bind]
    generalize hr1 : (forIn (m := Id) a.terms _ _).run = r1
    replace hr1 : (forIn a.terms ((none : Option (Option Nat)), #[], #[], #[], 0, 0)
        (UN.loop1 ba)).run = r1 := hr1
    rw [← Array.forIn_toList] at hr1
    have h1 := un1_list ba a.terms.toList #[] #[] #[] 0 0 hs (Nat.le_refl 0)
    rw [hr1] at h1
    obtain ⟨h1ret, h1pos, h1neg, h1sum, h1max⟩ := h1
    simp only [List.nil_append, Nat.zero_add] at h1pos h1neg h1sum
    obtain ⟨ret, pos, neg, posCols, pSum, pMax⟩ := r1
    dsimp only at h1ret h1pos h1neg h1sum h1max
    subst h1ret
    dsimp only
    have hub : (if (decide (posCols.size ≥ 2) && ba.allPairsDisjoint posCols) = true
        then pMax else pSum) ≤ coeffSum (posTermsOf a.terms.toList) := by
      split <;> omega
    have hnot : ¬ (a.c + (if (decide (posCols.size ≥ 2) && ba.allPairsDisjoint posCols) = true
        then pMax else pSum) > MAX_NONNEG_SEND_BOUND) := by omega
    rw [ite_eq_right hnot]
    by_cases hne : neg.isEmpty = true
    · simp only [hne, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (by omega)⟩
    · have hnef : neg.isEmpty = false := by simpa using hne
      simp only [hnef, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : (decide (a.c ≥ 1) && (decide (neg.size ≤ a.c) || ba.allPairsDisjoint neg)) = true
      · simp only [hge, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (by omega)⟩
      · have hgef : (decide (a.c ≥ 1) && (decide (neg.size ≤ a.c) || ba.allPairsDisjoint neg)) = false := by
          simpa using hge
        simp only [hgef, Bool.false_eq_true, ↓reduceIte]
        rw [Id.run_bind]
        generalize hr2 : (forIn (m := Id) neg _ _).run = r2
        obtain ⟨bkts, allP⟩ := r2
        dsimp only
        by_cases hap : allP = true
        · simp only [hap, ↓reduceIte]
          exact ⟨_, rfl, Or.inr (by omega)⟩
        · have hapf : allP = false := by simpa using hap
          simp only [hapf, Bool.false_eq_true, ↓reduceIte]
          have hposEmpty : pos.isEmpty = false := by
            cases hpe : pos.isEmpty with
            | false => rfl
            | true =>
              exfalso
              have hpeq : pos = #[] := Array.isEmpty_iff.mp hpe
              rw [hpeq] at h1pos
              exact hposNe h1pos.symm
          have hcond : (a.c == 0 && !pos.isEmpty) = true := by simp [hc0, hposEmpty]
          have hsumAnc : ∃ m, (if (a.c == 0 && !pos.isEmpty) = true then do
              let __s ← forIn neg #[] (UN.loop3 ba)
              let __s_1 ← forIn pos rawSetEmpty UN.loop4
              let __s ← forIn __s (__s_1, true) (UN.loop5 ba)
              if __s.snd = true then
                pure (some (a.c + if (decide (posCols.size ≥ 2) && ba.allPairsDisjoint posCols) = true
                  then pMax else pSum))
              else pure none
            else pure none).run = some m ∧ (m = 1 ∨ m ≤ coeffSum (posTermsOf a.terms.toList)) := by
            simp only [hcond, ↓reduceIte]
            rw [Id.run_bind]
            rw [un3_single_clique ba neg hnef (h1neg ▸ hnegDisj.imp fun h => h.2)]
            rw [Id.run_bind]
            generalize hr4 : (forIn (m := Id) pos rawSetEmpty UN.loop4).run = r4
            rw [← Array.forIn_toList] at hr4
            have h4 := un4_list pos.toList rawSetEmpty rawSetEmpty_wf
            rw [hr4] at h4
            rw [Id.run_bind]
            generalize hr5 : (forIn (m := Id) #[neg] (r4, true) (UN.loop5 ba)).run = r5
            have hanc' : ∀ n ∈ neg.toList, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
                let sAff := ba.affs[aid]!
                sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
                  ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
                    (r4.contains (t.1 / 2) = true ∨ ba.varsDisjoint n (t.1 / 2) = true) := by
              intro n hn
              rw [h1neg] at hn
              obtain ⟨aid, haid, hsc, hsne, hst⟩ := hanc n hn
              refine ⟨aid, haid, hsc, hsne, fun t ht => ?_⟩
              obtain ⟨h1, h2, h3⟩ := hst t ht
              refine ⟨h1, h2, h3.elim (fun hp => Or.inl (h4.2 _ (Or.inr (h1pos ▸ hp)))) Or.inr⟩
            have hr5t : r5.2 = true := by rw [← hr5]; exact un5_single_true ba r4 neg hanc'
            obtain ⟨ap5, ok5⟩ := r5
            dsimp only at hr5t
            subst hr5t
            dsimp only
            exact ⟨_, rfl, Or.inr (by omega)⟩
          by_cases h1p : (a.c == 0 && pos.size == 1) = true
          · simp only [h1p, ↓reduceIte]
            by_cases hcprod : (ba.containsProdUpToSign ((Affine.constant 1).sub (Affine.mainCur pos[0]!)) a &&
                ba.allPairsDisjoint neg) = true
            · simp only [hcprod, ↓reduceIte]
              exact ⟨1, rfl, Or.inl rfl⟩
            · have hcprodf : (ba.containsProdUpToSign ((Affine.constant 1).sub (Affine.mainCur pos[0]!)) a &&
                  ba.allPairsDisjoint neg) = false := by simpa using hcprod
              simp only [hcprodf, Bool.false_eq_true, ↓reduceIte]
              exact hsumAnc
          · have h1pf : (a.c == 0 && pos.size == 1) = false := by simpa using h1p
            simp only [h1pf, Bool.false_eq_true, ↓reduceIte]
            exact hsumAnc

/-! ## Capstones Combining `dropZeroVars`, `unpeeled`, and `tight_bound_signed` -/

/-- From an unpeeled bound on `dropZeroVars ca` plus either a positive sum bound or an outlier
bound `< 16`, obtain `ba.nonnegBoolAffBound ca = some m` with `m < MEMSEG_CHANNEL`. -/
theorem nonnegBoolAffBound_of_unpeeled_signed (ba : BoolAnalysis) (ca : Affine)
    (hs : SignedTerms ba ca.terms.toList)
    (hub : ∃ u, ba.nonnegBoolAffBoundUnpeeled (ba.dropZeroVars ca) = some u ∧
      (u = 1 ∨ u ≤ ca.c + coeffSum (posTermsOf ca.terms.toList)))
    (hbnd : ca.c + coeffSum (posTermsOf ca.terms.toList) < 16 ∨
      ∃ (B : List Nat) (M : Nat),
        (∀ t ∈ posTermsOf ca.terms.toList, t.2 ≤ M) ∧
        (posTermsOf ca.terms.toList).Pairwise (OutRel ba B) ∧
        ca.c + (((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16) :
    ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL := by
  have hsub := dropZeroVars_terms_sublist ba ca
  have hpsub := posTermsOf_sublist hsub
  have hc := dropZeroVars_c ba ca
  obtain ⟨ub, hub_eq, hub_le⟩ := hub
  obtain ⟨m, hm, hm_le, hmt⟩ := bound_of_core (core_of_unpeeled hub_eq)
  refine ⟨m, hm, ?_⟩
  unfold MEMSEG_CHANNEL
  rcases hbnd with hsum16 | ⟨B, M, hM, hpw, hlt16⟩
  · rcases hub_le with rfl | hle <;> omega
  · have hcnt : ((posTermsOf (ba.dropZeroVars ca).terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length ≤
        ((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length :=
      (hpsub.filter _).length_le
    have hmul : ((posTermsOf (ba.dropZeroVars ca).terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 ≤
        ((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 := by omega
    have hmulM := Nat.mul_le_mul_right M hmul
    have hb : (ba.dropZeroVars ca).c +
        (((posTermsOf (ba.dropZeroVars ca).terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M ≤
        MAX_NONNEG_SEND_BOUND := by
      unfold MAX_NONNEG_SEND_BOUND; omega
    obtain ⟨t, ht, htle⟩ := tight_bound_signed ba (ba.dropZeroVars ca) B M (hs.sublist hsub)
      (fun x hx => hM x (hpsub.subset hx)) (hpw.sublist hpsub) hb
    have := hmt t ht
    omega

/-- **Tier C Bucket-Dominance Capstone:** bounds a signed channel tag `< MEMSEG` when every
negative column is dominated by a non-dropped positive column (`zeroVars.contains p = false`). -/
theorem nonnegBoolAffBound_buckets (ba : BoolAnalysis) (ca : Affine)
    (hs : SignedTerms ba ca.terms.toList) (hc64 : ca.c ≤ 64)
    (hsum : ca.c + coeffSum (posTermsOf ca.terms.toList) ≤ MAX_NONNEG_SEND_BOUND)
    (hnegDisj : (negColsOf ca.terms.toList).Pairwise
      (fun u v => ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true))
    (hdom : ∀ n ∈ negColsOf ca.terms.toList, ∃ p ∈ posColsOf ca.terms.toList,
      ba.zeroVars.contains p = false ∧ (n = p ∨ (ba.varLe.getD n rawSetEmpty).contains p = true))
    (hbnd : ca.c + coeffSum (posTermsOf ca.terms.toList) < 16 ∨
      ∃ (B : List Nat) (M : Nat),
        (∀ t ∈ posTermsOf ca.terms.toList, t.2 ≤ M) ∧
        (posTermsOf ca.terms.toList).Pairwise (OutRel ba B) ∧
        ca.c + (((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16) :
    ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL := by
  have hsub := dropZeroVars_terms_sublist ba ca
  have hpsub := posTermsOf_sublist hsub
  have hnsub := negColsOf_sublist hsub
  have hc := dropZeroVars_c ba ca
  have hcs := coeffSum_sublist hpsub
  obtain ⟨u, hu, hule⟩ := unpeeled_buckets ba (ba.dropZeroVars ca) (hs.sublist hsub)
    (by omega) (by omega) (hnegDisj.sublist hnsub) fun n hn => by
      obtain ⟨p, hp, hnz, hle⟩ := hdom n (hnsub.subset hn)
      exact ⟨p, mem_posColsOf_dropZeroVars ba ca hs hp hnz, hle⟩
  exact nonnegBoolAffBound_of_unpeeled_signed ba ca hs
    ⟨u, hu, hule.imp id fun h => by omega⟩ hbnd

/-- **Tier C Sum-Ancestor Capstone:** bounds a signed channel tag `< MEMSEG` when `ca.c = 0`, at
least one positive column survives `dropZeroVars`, and every negative column has a covering
ancestor in `ba.varAnc` whose terms are either surviving positives or disjoint from `n`. -/
theorem nonnegBoolAffBound_sumAnc (ba : BoolAnalysis) (ca : Affine)
    (hs : SignedTerms ba ca.terms.toList) (hc0 : ca.c = 0)
    (hsum : coeffSum (posTermsOf ca.terms.toList) ≤ MAX_NONNEG_SEND_BOUND)
    (hposNe : ∃ p ∈ posColsOf ca.terms.toList, ba.zeroVars.contains p = false)
    (hnegDisj : (negColsOf ca.terms.toList).Pairwise
      (fun u v => ba.varsDisjoint u v = true ∧ ba.varsDisjoint v u = true))
    (hanc : ∀ n ∈ negColsOf ca.terms.toList, ∃ aid ∈ (ba.varAnc.getD n #[]).toList,
      let sAff := ba.affs[aid]!
      sAff.c = 0 ∧ sAff.terms.isEmpty = false ∧
        ∀ t ∈ sAff.terms.toList, t.1 % 2 = 0 ∧ t.2 = 1 ∧
          ((t.1 / 2 ∈ posColsOf ca.terms.toList ∧ ba.zeroVars.contains (t.1 / 2) = false) ∨
            ba.varsDisjoint n (t.1 / 2) = true))
    (hbnd : ca.c + coeffSum (posTermsOf ca.terms.toList) < 16 ∨
      ∃ (B : List Nat) (M : Nat),
        (∀ t ∈ posTermsOf ca.terms.toList, t.2 ≤ M) ∧
        (posTermsOf ca.terms.toList).Pairwise (OutRel ba B) ∧
        ca.c + (((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16) :
    ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL := by
  have hsub := dropZeroVars_terms_sublist ba ca
  have hpsub := posTermsOf_sublist hsub
  have hnsub := negColsOf_sublist hsub
  have hc := dropZeroVars_c ba ca
  have hcs := coeffSum_sublist hpsub
  have hposNe' : posColsOf (ba.dropZeroVars ca).terms.toList ≠ [] := by
    obtain ⟨p, hp, hnz⟩ := hposNe
    have hmem := mem_posColsOf_dropZeroVars ba ca hs hp hnz
    intro h; rw [h] at hmem; cases hmem
  obtain ⟨u, hu, hule⟩ := unpeeled_sum_anc ba (ba.dropZeroVars ca) (hs.sublist hsub)
    (by omega) (by omega) hposNe' (hnegDisj.sublist hnsub) fun n hn => by
      obtain ⟨aid, haid, hsc, hsne, hst⟩ := hanc n (hnsub.subset hn)
      refine ⟨aid, haid, hsc, hsne, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hst t ht
      refine ⟨h1, h2, h3.elim (fun ⟨hp, hnz⟩ => Or.inl (mem_posColsOf_dropZeroVars ba ca hs hp hnz)) Or.inr⟩
  exact nonnegBoolAffBound_of_unpeeled_signed ba ca hs
    ⟨u, hu, hule.imp id fun h => by omega⟩ hbnd

/-! ## Axiom Fences -/

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.nonnegBoolAffBound_buckets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonnegBoolAffBound_buckets

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.nonnegBoolAffBound_sumAnc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonnegBoolAffBound_sumAnc

end Ix.Cert.ProgramBridge.DynamicMemsegCert

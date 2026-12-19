import Ix.Cert.ProgramBridge.DynMemsegLookupC
import Ix.CompileCert.Canon.QSortSorted

set_option autoImplicit false

/-! # Weighted Greedy-Clique Bound for `tightCliqueUpperBound`

Refines `DynMemsegClique` using the descending coefficient order produced by `Array.qsort` inside
`tightCliqueUpperBound`: when every pair of positive terms outside outlier set `B` is disjoint
(`OutRel ba B`) and every positive term has coefficient `≤ M`, the sum of clique maxima is bounded
by `a.c + coeffSum (filter B (posTermsOf a.terms)) + M` (strictly sharper than `a.c + (#B + 1) * M`
whenever some outliers have coefficients strictly below `M`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-! ## Descending-Coefficient `qsort` Order -/

private def tcLt (x y : Nat × Nat) : Bool :=
  if (x.2 != y.2) = true then decide (x.2 > y.2) else decide (x.1 < y.1)

private theorem tcLt_irrefl (a : Nat × Nat) : tcLt a a = false := by
  unfold tcLt
  simp

private theorem tcLt_trans (a b c : Nat × Nat) (hab : tcLt a b = true) (hbc : tcLt b c = true) :
    tcLt a c = true := by
  unfold tcLt at hab hbc ⊢
  by_cases h1 : a.2 = b.2
  · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
    by_cases h2 : b.2 = c.2
    · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbc
      have h3 : a.2 = c.2 := h1.trans h2
      simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      omega
    · have h2' : (b.2 != c.2) = true := bne_iff_ne.mpr h2
      simp only [h2', ↓reduceIte, decide_eq_true_eq] at hbc
      have h3 : (a.2 != c.2) = true := bne_iff_ne.mpr (by omega)
      simp only [h3, ↓reduceIte, decide_eq_true_eq]
      omega
  · have h1' : (a.2 != b.2) = true := bne_iff_ne.mpr h1
    simp only [h1', ↓reduceIte, decide_eq_true_eq] at hab
    by_cases h2 : b.2 = c.2
    · have h3 : (a.2 != c.2) = true := bne_iff_ne.mpr (by omega)
      simp only [h3, ↓reduceIte, decide_eq_true_eq]
      omega
    · have h2' : (b.2 != c.2) = true := bne_iff_ne.mpr h2
      simp only [h2', ↓reduceIte, decide_eq_true_eq] at hbc
      have h3 : (a.2 != c.2) = true := bne_iff_ne.mpr (by omega)
      simp only [h3, ↓reduceIte, decide_eq_true_eq]
      omega

private theorem ge_of_tcLt_false {a b : Nat × Nat} (h : tcLt b a = false) : b.2 ≤ a.2 := by
  rcases Nat.lt_or_ge a.2 b.2 with hgt | hle
  · exfalso
    have hne : (b.2 != a.2) = true := bne_iff_ne.mpr (by omega)
    have hlt : tcLt b a = true := by
      unfold tcLt
      simp only [hne, ↓reduceIte, decide_eq_true_eq]
      omega
    rw [hlt] at h
    cases h
  · exact hle

private theorem qsort_tcLt_desc (pt : Array (Nat × Nat)) :
    (pt.qsort tcLt).toList.Pairwise (fun a b => b.2 ≤ a.2) :=
  (Ix.CompileCert.Canon.qsort_pairwise pt tcLt tcLt_irrefl tcLt_trans).imp fun h =>
    ge_of_tcLt_false h

/-! ## Sum Helpers -/

private theorem list_set_map_snd_sum {α : Type} :
    ∀ (L : List (α × Nat)) (i : Nat) (v : α × Nat) (hi : i < L.length),
      v.2 = L[i].2 → ((L.set i v).map Prod.snd).sum = (L.map Prod.snd).sum
  | [], _, _, hi, _ => by simp at hi
  | _ :: xs, 0, v, _, heq => by
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
    simp only [List.getElem_cons_zero] at heq
    rw [heq]
  | x :: xs, i + 1, v, hi, heq => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    simp only [List.getElem_cons_succ] at heq
    rw [list_set_map_snd_sum xs i v (by simp at hi; omega) heq]

private theorem array_set!_map_snd_sum {α : Type} [Inhabited α] (cl : Array (α × Nat))
    {ci : Nat} (hci : ci < cl.size) (v : α × Nat) (hv : v.2 = cl[ci]!.2) :
    ((cl.set! ci v).toList.map Prod.snd).sum = (cl.toList.map Prod.snd).sum := by
  have hto : (cl.set! ci v).toList = cl.toList.set ci v := by
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  rw [hto]
  have hci' : ci < cl.toList.length := by simpa using hci
  have hv' : v.2 = cl.toList[ci].2 := by
    rw [hv, getElem!_pos cl ci hci]
    rfl
  exact list_set_map_snd_sum cl.toList ci v hci' hv'

private theorem filter_snd_sum_append_single (B : List Nat) (pre : List (Nat × Nat))
    (x : Nat × Nat) :
    (((pre ++ [x]).filter (fun e => decide (e.1 ∈ B))).map Prod.snd).sum =
      ((pre.filter (fun e => decide (e.1 ∈ B))).map Prod.snd).sum +
        (if x.1 ∈ B then x.2 else 0) := by
  rw [List.filter_append, List.map_append, List.sum_append]
  by_cases h : x.1 ∈ B <;> simp [h]

private def nextMax : List (Nat × Nat) → Nat
  | [] => 0
  | x :: _ => x.2

private theorem nextMax_le_head {x : Nat × Nat} {rest : List (Nat × Nat)}
    (h : ∀ y ∈ rest, y.2 ≤ x.2) : nextMax rest ≤ x.2 := by
  cases rest with
  | nil => exact Nat.zero_le _
  | cons y _ => exact h y (List.mem_cons_self ..)

/-! ## Weighted Potential Invariant for `TC.loop2` -/

private structure CliqueInvW (ba : BoolAnalysis) (B : List Nat) (M : Nat)
    (pre rest : List (Nat × Nat)) (cl : Array (Array Nat × Nat)) : Prop where
  members : ∀ j < cl.size, ∀ m ∈ cl[j]!.1.toList, ∃ e ∈ pre, e.1 = m
  geRest : ∀ j < cl.size, ∀ y ∈ rest, y.2 ≤ cl[j]!.2
  bound :
    ((cl.toList.map Prod.snd).sum + nextMax rest ≤
      ((pre.filter (fun e => decide (e.1 ∈ B))).map Prod.snd).sum + M) ∨
    ((cl.toList.map Prod.snd).sum ≤
      ((pre.filter (fun e => decide (e.1 ∈ B))).map Prod.snd).sum + M ∧
      ∃ j < cl.size, NoB B cl[j]!)

private theorem cliqueInvW_step (ba : BoolAnalysis) (B : List Nat) (M : Nat)
    (pre rest : List (Nat × Nat)) (cl : Array (Array Nat × Nat)) (x : Nat × Nat)
    (hI : CliqueInvW ba B M pre (x :: rest) cl)
    (hdesc : ∀ y ∈ rest, y.2 ≤ x.2)
    (hR : ∀ e ∈ pre, e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true) :
    ∃ cl', (TC.loop2 ba x cl).run = .yield cl' ∧ CliqueInvW ba B M (pre ++ [x]) rest cl' := by
  obtain ⟨col, coeff⟩ := x
  dsimp only at hI hdesc hR ⊢
  have hnm : nextMax rest ≤ coeff := nextMax_le_head (x := (col, coeff)) hdesc
  have hsumF := filter_snd_sum_append_single B pre (col, coeff)
  rcases tc2_step ba col coeff cl with ⟨hfail, hst⟩ | ⟨ci, hci, _, hst⟩
  · refine ⟨_, hst, ?_⟩
    have hsz : (cl.push (#[col], coeff)).size = cl.size + 1 := by simp
    have hpushSum : ((cl.push (#[col], coeff)).toList.map Prod.snd).sum =
        (cl.toList.map Prod.snd).sum + coeff := by
      simp [Array.toList_push]
    refine ⟨fun j hj m hm => ?_, fun j hj y hy => ?_, ?_⟩
    · rw [hsz] at hj
      by_cases hjl : j < cl.size
      · rw [push_getElem!_lt cl _ hjl] at hm
        obtain ⟨e, he, hee⟩ := hI.members j hjl m hm
        exact ⟨e, List.mem_append_left _ he, hee⟩
      · have : j = cl.size := by omega
        subst this
        rw [push_getElem!_size] at hm
        simp at hm
        exact ⟨(col, coeff), by simp, hm.symm⟩
    · rw [hsz] at hj
      by_cases hjl : j < cl.size
      · rw [push_getElem!_lt cl _ hjl]
        exact hI.geRest j hjl y (List.mem_cons_of_mem _ hy)
      · have : j = cl.size := by omega
        subst this
        rw [push_getElem!_size]
        exact hdesc y hy
    · rw [hpushSum, hsumF]
      by_cases hB : col ∈ B
      · simp only [hB, ↓reduceIte]
        rcases hI.bound with h | ⟨h, j, hj, hnb⟩
        · dsimp only [nextMax] at h
          exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, j, by omega, ?_⟩
          rw [push_getElem!_lt cl _ hj]
          exact hnb
      · simp only [hB, ↓reduceIte, Nat.add_zero]
        have hnone : ∀ j < cl.size, ¬ NoB B cl[j]! := by
          intro j hj hnb
          have hall : (cl[j]!.1.all fun m => ba.varsDisjoint col m) = true := by
            rw [Array.all_eq_true_iff_forall_mem]
            intro m hm
            obtain ⟨e, he, hee⟩ := hI.members j hj m (Array.mem_toList_iff.mpr hm)
            rcases hR e he with h1 | h1 | h1
            · exact absurd (hee ▸ h1) (hnb m (Array.mem_toList_iff.mpr hm))
            · exact absurd h1 hB
            · rw [← hee]; exact h1
          rw [hfail j hj] at hall
          cases hall
        rcases hI.bound with h | ⟨_, j, hj, hnb⟩
        · dsimp only [nextMax] at h
          refine Or.inr ⟨by omega, cl.size, by omega, ?_⟩
          rw [push_getElem!_size]
          intro m hm
          simp at hm
          rw [hm]; exact hB
        · exact absurd hnb (hnone j hj)
  · refine ⟨_, hst, ?_⟩
    have hsz : (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff)).size = cl.size := by simp
    have hle : coeff ≤ cl[ci]!.2 := hI.geRest ci hci (col, coeff) (List.mem_cons_self ..)
    have hmaxEq : max cl[ci]!.2 coeff = cl[ci]!.2 := Nat.max_eq_left hle
    have hsetSum : ((cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff)).toList.map Prod.snd).sum =
        (cl.toList.map Prod.snd).sum :=
      array_set!_map_snd_sum cl hci _ hmaxEq
    have hget : ∀ j, (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff))[j]! =
        if ci = j then (cl[ci]!.1.push col, max cl[ci]!.2 coeff) else cl[j]! := by
      intro j
      by_cases h : ci = j
      · subst h; rw [set!_getElem!_self _ _ hci]; simp
      · rw [set!_getElem!_ne _ _ h]; simp [h]
    refine ⟨fun j hj m hm => ?_, fun j hj y hy => ?_, ?_⟩
    · rw [hsz] at hj
      rw [hget j] at hm
      split at hm
      · rename_i h; subst h
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · obtain ⟨e, he, hee⟩ := hI.members ci hci m hm
          exact ⟨e, List.mem_append_left _ he, hee⟩
        · exact ⟨(col, coeff), by simp, hm.symm⟩
      · obtain ⟨e, he, hee⟩ := hI.members j hj m hm
        exact ⟨e, List.mem_append_left _ he, hee⟩
    · rw [hsz] at hj
      rw [hget j]
      split
      · rename_i h; subst h
        dsimp only
        rw [hmaxEq]
        exact hI.geRest ci hci y (List.mem_cons_of_mem _ hy)
      · exact hI.geRest j hj y (List.mem_cons_of_mem _ hy)
    · rw [hsetSum, hsumF]
      by_cases hB : col ∈ B
      · simp only [hB, ↓reduceIte]
        rcases hI.bound with h | ⟨h, _⟩
        · dsimp only [nextMax] at h
          exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · simp only [hB, ↓reduceIte, Nat.add_zero]
        rcases hI.bound with h | ⟨h, j, hj, hnb⟩
        · dsimp only [nextMax] at h
          exact Or.inl (by omega)
        · refine Or.inr ⟨h, j, by omega, ?_⟩
          rw [hget j]
          split
          · rename_i hcj; subst hcj
            intro m hm
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · exact hnb m hm
            · rw [hm]; exact hB
          · exact hnb

private theorem cliqueInvW_list (ba : BoolAnalysis) (B : List Nat) (M : Nat) :
    ∀ (L pre : List (Nat × Nat)) (cl : Array (Array Nat × Nat)),
      CliqueInvW ba B M pre L cl →
      L.Pairwise (fun a b => b.2 ≤ a.2) →
      (pre ++ L).Pairwise (fun e x => e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true) →
      CliqueInvW ba B M (pre ++ L) [] (forIn (m := Id) L cl (TC.loop2 ba)).run
  | [], pre, cl, hI, _, _ => by simpa using hI
  | x :: L, pre, cl, hI, hdesc, hpw => by
    rw [List.forIn_cons, Id.run_bind]
    have hR : ∀ e ∈ pre, e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true := by
      intro e he
      rw [List.pairwise_append] at hpw
      exact hpw.2.2 e he x (List.mem_cons_self ..)
    obtain ⟨hxL, hdescL⟩ := List.pairwise_cons.mp hdesc
    obtain ⟨cl', hst, hI'⟩ := cliqueInvW_step ba B M pre L cl x hI hxL hR
    rw [hst]
    have ih := cliqueInvW_list ba B M L (pre ++ [x]) cl' hI' hdescL (by simpa using hpw)
    simpa using ih

private theorem tc3_list_sum :
    ∀ (L : List (Array Nat × Nat)) (s0 : Nat),
      s0 + (L.map Prod.snd).sum ≤ MAX_NONNEG_SEND_BOUND →
      (forIn (m := Id) L (none, s0) TC.loop3).run = (none, s0 + (L.map Prod.snd).sum)
  | [], s0, _ => by simp
  | q :: L, s0, hb => by
    rw [List.forIn_cons, Id.run_bind]
    have hstep : (TC.loop3 q (none, s0)).run = .yield (none, s0 + q.2) := by
      obtain ⟨fst, maxC⟩ := q
      unfold TC.loop3
      dsimp only
      have hle : ¬ (s0 + maxC > MAX_NONNEG_SEND_BOUND) := by
        simp only [List.map_cons, List.sum_cons] at hb
        omega
      simp only [hle, ↓reduceIte]
      rfl
    rw [hstep]
    have hb' : s0 + q.2 + (L.map Prod.snd).sum ≤ MAX_NONNEG_SEND_BOUND := by
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    rw [tc3_list_sum L (s0 + q.2) hb']
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]

/-! ## Weighted Tight Clique Bound and Capstones -/

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Weighted greedy-clique bound (signed):** with every pair of positive terms outside `B`
disjoint and every positive term coefficient `≤ M`, `tightCliqueUpperBound` returns `some t` with
`t ≤ a.c + coeffSum (filter B (posTermsOf a.terms)) + M`. -/
theorem tight_bound_weighted (ba : BoolAnalysis) (a : Affine) (B : List Nat) (M : Nat)
    (hs : SignedTerms ba a.terms.toList) (hM : ∀ t ∈ posTermsOf a.terms.toList, t.2 ≤ M)
    (hpw : (posTermsOf a.terms.toList).Pairwise (OutRel ba B))
    (hb : a.c + coeffSum ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M ≤
      MAX_NONNEG_SEND_BOUND) :
    ∃ t, ba.tightCliqueUpperBound a = some t ∧
      t ≤ a.c + coeffSum ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M := by
  have hnot : ¬ (a.c > MAX_NONNEG_SEND_BOUND) := by omega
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
  replace hc : (forIn (pt.qsort tcLt) #[] (TC.loop2 ba)).run = cl := hc
  rw [← Array.forIn_toList] at hc
  have hptl : pt.toList = (posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2) := by
    rw [← hpt]; simp
  have hperm : (pt.qsort tcLt).toList.Perm ((posTermsOf a.terms.toList).map fun t => (t.1 / 2, t.2)) := by
    rw [← hptl]
    exact Array.perm_iff_toList_perm.mp (Ix.CompileCert.Canon.qsort_perm pt tcLt)
  have hdesc : (pt.qsort tcLt).toList.Pairwise (fun a b => b.2 ≤ a.2) := qsort_tcLt_desc pt
  have hpw' : (pt.qsort tcLt).toList.Pairwise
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
  have hnm0 : nextMax (pt.qsort tcLt).toList ≤ M := by
    cases hqs : (pt.qsort tcLt).toList with
    | nil => exact Nat.zero_le M
    | cons x _ =>
      dsimp only [nextMax]
      have hx : x ∈ (pt.qsort tcLt).toList := by rw [hqs]; exact List.mem_cons_self ..
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hperm.subset hx)
      exact hM t ht
  have hI0 : CliqueInvW ba B M [] (pt.qsort tcLt).toList (#[] : Array (Array Nat × Nat)) :=
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, Or.inl (by simpa using hnm0)⟩
  have hI := cliqueInvW_list ba B M (pt.qsort tcLt).toList [] #[] hI0 hdesc (by simpa using hpw')
  rw [hc] at hI
  simp only [List.nil_append] at hI
  have hsumB : (((pt.qsort tcLt).toList.filter (fun e => decide (e.1 ∈ B))).map Prod.snd).sum =
      coeffSum ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) := by
    have hfp := hperm.filter (fun e : Nat × Nat => decide (e.1 ∈ B))
    rw [perm_sum_eq (hfp.map Prod.snd), List.filter_map, List.map_map]
    rfl
  have hclSum : (cl.toList.map Prod.snd).sum ≤
      coeffSum ((posTermsOf a.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M := by
    rw [← hsumB]
    rcases hI.bound with h | ⟨h, _⟩
    · dsimp only [nextMax] at h; omega
    · exact h
  prog_step 2
  rw [Id.run_bind]
  generalize hs3 : (forIn (m := Id) cl _ _).run = s
  replace hs3 : (forIn cl (none, a.c) TC.loop3).run = s := hs3
  rw [← Array.forIn_toList] at hs3
  have hb2 : a.c + (cl.toList.map Prod.snd).sum ≤ MAX_NONNEG_SEND_BOUND := by omega
  rw [tc3_list_sum cl.toList a.c hb2] at hs3
  subst hs3
  prog_step 3
  exact ⟨a.c + (cl.toList.map Prod.snd).sum, rfl, by omega⟩

/-- **Weighted capstone combiner:** from an unpeeled bound on `dropZeroVars ca` plus either a
positive sum bound or a weighted outlier bound `< 16`, obtain `ba.nonnegBoolAffBound ca = some m`
with `m < MEMSEG_CHANNEL`. -/
theorem nonnegBoolAffBound_of_unpeeled_weighted (ba : BoolAnalysis) (ca : Affine)
    (hs : SignedTerms ba ca.terms.toList)
    (hub : ∃ u, ba.nonnegBoolAffBoundUnpeeled (ba.dropZeroVars ca) = some u ∧
      (u = 1 ∨ u ≤ ca.c + coeffSum (posTermsOf ca.terms.toList)))
    (hbnd : ca.c + coeffSum (posTermsOf ca.terms.toList) < 16 ∨
      ∃ (B : List Nat) (M : Nat),
        (∀ t ∈ posTermsOf ca.terms.toList, t.2 ≤ M) ∧
        (posTermsOf ca.terms.toList).Pairwise (OutRel ba B) ∧
        ca.c + coeffSum ((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M < 16) :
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
  · have hcsB : coeffSum ((posTermsOf (ba.dropZeroVars ca).terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) ≤
        coeffSum ((posTermsOf ca.terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) :=
      coeffSum_sublist (hpsub.filter _)
    have hb : (ba.dropZeroVars ca).c +
        coeffSum ((posTermsOf (ba.dropZeroVars ca).terms.toList).filter (fun t => decide (t.1 / 2 ∈ B))) + M ≤
        MAX_NONNEG_SEND_BOUND := by
      unfold MAX_NONNEG_SEND_BOUND; omega
    obtain ⟨t, ht, htle⟩ := tight_bound_weighted ba (ba.dropZeroVars ca) B M (hs.sublist hsub)
      (fun x hx => hM x (hpsub.subset hx)) (hpw.sublist hpsub) hb
    have := hmt t ht
    omega

/-! ## Axiom Fences -/

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.tight_bound_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tight_bound_weighted

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.nonnegBoolAffBound_of_unpeeled_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonnegBoolAffBound_of_unpeeled_weighted

end Ix.Cert.ProgramBridge.DynamicMemsegCert

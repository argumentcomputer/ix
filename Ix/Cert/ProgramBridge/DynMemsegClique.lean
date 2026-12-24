import Ix.Cert.ProgramBridge.DynMemsegLookup
import Ix.Cert.ProgramBridge.DynMemsegSplit

set_option autoImplicit false

/-! # Order-Independent Greedy-Clique Bound for `tightCliqueUpperBound`

`tightCliqueUpperBound` partitions the pure-positive boolean terms of an affine tag into
cliques by first fit (in `qsort` order) and bounds the tag by `c + Σ_clique maxCoeff`.

Let `B` be a set of "outlier" columns such that every pair of terms with both columns outside
`B` is disjoint (`varsDisjoint` in both directions). Then the first-fit loop, in any order, opens
at most `#(terms in B) + 1` cliques. A term outside `B` that opens a new clique can only do so
when every existing clique already holds a `B` member. Hence the bound is at most
`c + (#B + 1) · M` for any coefficient bound `M`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

split_forIn_bodies BoolAnalysis.tightCliqueUpperBound as TC
split_forIn_bodies TC.loop2 as TCI

/-! ## Inner placement loop -/

theorem tci_step (ba : BoolAnalysis) (col coeff ci : Nat) (cl : Array (Array Nat × Nat)) :
    (TCI.loop1 ba col coeff ci (cl, false)).run =
      if (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = true then
        .done (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff), true)
      else .yield (cl, false) := by
  unfold TCI.loop1
  dsimp only
  generalize hq : cl[ci]! = q
  obtain ⟨cols, maxC⟩ := q
  dsimp only
  split <;> rfl

/-- Specification of the inner first-fit loop over a list of clique indices. -/
theorem tci_list (ba : BoolAnalysis) (col coeff : Nat) (cl : Array (Array Nat × Nat)) :
    ∀ L : List Nat,
      ((forIn (m := Id) L (cl, false) (TCI.loop1 ba col coeff)).run = (cl, false) ∧
        ∀ ci ∈ L, (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = false) ∨
      (∃ ci ∈ L, (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = true ∧
        (forIn (m := Id) L (cl, false) (TCI.loop1 ba col coeff)).run =
          (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff), true))
  | [] => Or.inl ⟨rfl, fun _ h => by cases h⟩
  | ci :: L => by
    rw [List.forIn_cons, Id.run_bind, tci_step]
    by_cases h : (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = true
    · simp only [h, ↓reduceIte]
      exact Or.inr ⟨ci, List.mem_cons_self .., h, rfl⟩
    · have hf : (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = false := by simpa using h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases tci_list ba col coeff cl L with ⟨h1, h2⟩ | ⟨cj, hcj, h3, h4⟩
      · refine Or.inl ⟨h1, fun cj hcj => ?_⟩
        rcases List.mem_cons.mp hcj with rfl | hm
        · exact hf
        · exact h2 cj hm
      · exact Or.inr ⟨cj, List.mem_cons_of_mem _ hcj, h3, h4⟩

/-- The outer step `TC.loop2` as a function: first fit, else open a new clique. -/
theorem tc2_step (ba : BoolAnalysis) (col coeff : Nat) (cl : Array (Array Nat × Nat)) :
    ((∀ ci < cl.size, (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = false) ∧
      (TC.loop2 ba (col, coeff) cl).run = .yield (cl.push (#[col], coeff))) ∨
    (∃ ci < cl.size, (cl[ci]!.1.all fun m => ba.varsDisjoint col m) = true ∧
      (TC.loop2 ba (col, coeff) cl).run = .yield (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff))) := by
  unfold TC.loop2
  dsimp only
  rw [Id.run_bind]
  generalize hr : (forIn (m := Id) [:cl.size] (cl, false) _).run = r
  replace hr : (forIn [:cl.size] (cl, false) (TCI.loop1 ba col coeff)).run = r := hr
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  have hrng : List.range' [:cl.size].start [:cl.size].size [:cl.size].step = List.range' 0 cl.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrng] at hr
  have hmem : ∀ ci, ci ∈ List.range' 0 cl.size 1 ↔ ci < cl.size := fun ci => by
    rw [mem_range'_iff]; omega
  rcases tci_list ba col coeff cl (List.range' 0 cl.size 1) with ⟨h1, h2⟩ | ⟨ci, hci, h3, h4⟩
  · rw [h1] at hr
    subst hr
    refine Or.inl ⟨fun ci hci => h2 ci ((hmem ci).mpr hci), ?_⟩
    rfl
  · rw [h4] at hr
    subst hr
    exact Or.inr ⟨ci, (hmem ci).mp hci, h3, rfl⟩

/-! ## The first-fit invariant -/

/-- The clique holds no `B` member. -/
def NoB (B : List Nat) (q : Array Nat × Nat) : Prop := ∀ m ∈ q.1.toList, m ∉ B

/-- Invariant after processing the prefix `pre` of the sorted terms. -/
structure CliqueInv (ba : BoolAnalysis) (B : List Nat) (M : Nat) (pre : List (Nat × Nat))
    (cl : Array (Array Nat × Nat)) : Prop where
  maxC : ∀ j < cl.size, cl[j]!.2 ≤ M
  members : ∀ j < cl.size, ∀ m ∈ cl[j]!.1.toList, ∃ e ∈ pre, e.1 = m
  count : cl.size ≤ (pre.filter (fun e => decide (e.1 ∈ B))).length ∨
    (cl.size ≤ (pre.filter (fun e => decide (e.1 ∈ B))).length + 1 ∧ ∃ j < cl.size, NoB B cl[j]!)

private theorem filter_append_single (B : List Nat) (pre : List (Nat × Nat)) (x : Nat × Nat) :
    ((pre ++ [x]).filter (fun e => decide (e.1 ∈ B))).length =
      (pre.filter (fun e => decide (e.1 ∈ B))).length + (if x.1 ∈ B then 1 else 0) := by
  rw [List.filter_append, List.length_append]
  by_cases h : x.1 ∈ B <;> simp [h]

private theorem push_getElem!_lt' {α : Type} [Inhabited α] (a : Array α) (x : α) {j : Nat}
    (h : j < a.size) : (a.push x)[j]! = a[j]! := push_getElem!_lt a x h

theorem cliqueInv_step (ba : BoolAnalysis) (B : List Nat) (M : Nat) (pre : List (Nat × Nat))
    (cl : Array (Array Nat × Nat)) (x : Nat × Nat) (hI : CliqueInv ba B M pre cl)
    (hxM : x.2 ≤ M)
    (hR : ∀ e ∈ pre, e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true) :
    ∃ cl', (TC.loop2 ba x cl).run = .yield cl' ∧ CliqueInv ba B M (pre ++ [x]) cl' := by
  obtain ⟨col, coeff⟩ := x
  dsimp only at hxM hR ⊢
  have hcnt := filter_append_single B pre (col, coeff)
  rcases tc2_step ba col coeff cl with ⟨hfail, hst⟩ | ⟨ci, hci, hok, hst⟩
  · refine ⟨_, hst, ?_⟩
    have hsz : (cl.push (#[col], coeff)).size = cl.size + 1 := by simp
    refine ⟨fun j hj => ?_, fun j hj m hm => ?_, ?_⟩
    · rw [hsz] at hj
      by_cases hjl : j < cl.size
      · rw [push_getElem!_lt' cl _ hjl]; exact hI.maxC j hjl
      · have : j = cl.size := by omega
        subst this; rw [push_getElem!_size]; exact hxM
    · rw [hsz] at hj
      by_cases hjl : j < cl.size
      · rw [push_getElem!_lt' cl _ hjl] at hm
        obtain ⟨e, he, hee⟩ := hI.members j hjl m hm
        exact ⟨e, List.mem_append_left _ he, hee⟩
      · have : j = cl.size := by omega
        subst this
        rw [push_getElem!_size] at hm
        simp at hm
        exact ⟨(col, coeff), by simp, hm.symm⟩
    · rw [hsz, hcnt]
      by_cases hB : col ∈ B
      · simp only [hB, ↓reduceIte]
        rcases hI.count with h | ⟨h, j, hj, hnb⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, j, by omega, ?_⟩
          rw [push_getElem!_lt' cl _ hj]; exact hnb
      · simp only [hB, ↓reduceIte, Nat.add_zero]
        -- no existing clique is `B`-free: otherwise `col` would have been placed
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
        rcases hI.count with h | ⟨_, j, hj, hnb⟩
        · refine Or.inr ⟨by omega, cl.size, by omega, ?_⟩
          rw [push_getElem!_size]
          intro m hm
          simp at hm
          rw [hm]; exact hB
        · exact absurd hnb (hnone j hj)
  · refine ⟨_, hst, ?_⟩
    have hsz : (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff)).size = cl.size := by simp
    have hget : ∀ j, (cl.set! ci (cl[ci]!.1.push col, max cl[ci]!.2 coeff))[j]! =
        if ci = j then (cl[ci]!.1.push col, max cl[ci]!.2 coeff) else cl[j]! := by
      intro j
      by_cases h : ci = j
      · subst h; rw [set!_getElem!_self _ _ hci]; simp
      · rw [set!_getElem!_ne _ _ h]; simp [h]
    refine ⟨fun j hj => ?_, fun j hj m hm => ?_, ?_⟩
    · rw [hsz] at hj
      rw [hget j]
      split
      · rename_i h; subst h
        exact Nat.max_le.mpr ⟨hI.maxC ci hci, hxM⟩
      · exact hI.maxC j hj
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
    · rw [hsz, hcnt]
      by_cases hB : col ∈ B
      · simp only [hB, ↓reduceIte]
        rcases hI.count with h | ⟨h, _⟩ <;> exact Or.inl (by omega)
      · simp only [hB, ↓reduceIte, Nat.add_zero]
        rcases hI.count with h | ⟨h, j, hj, hnb⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, j, hj, ?_⟩
          rw [hget j]
          split
          · rename_i hcj; subst hcj
            intro m hm
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · exact hnb m hm
            · rw [hm]; exact hB
          · exact hnb

/-- The whole first-fit loop over `L`, from an invariant state after `pre`. -/
theorem cliqueInv_list (ba : BoolAnalysis) (B : List Nat) (M : Nat) :
    ∀ (L pre : List (Nat × Nat)) (cl : Array (Array Nat × Nat)),
      CliqueInv ba B M pre cl → (∀ x ∈ L, x.2 ≤ M) →
      (pre ++ L).Pairwise (fun e x => e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true) →
      CliqueInv ba B M (pre ++ L) (forIn (m := Id) L cl (TC.loop2 ba)).run
  | [], pre, cl, hI, _, _ => by simpa using hI
  | x :: L, pre, cl, hI, hM, hpw => by
    rw [List.forIn_cons, Id.run_bind]
    have hR : ∀ e ∈ pre, e.1 ∈ B ∨ x.1 ∈ B ∨ ba.varsDisjoint x.1 e.1 = true := by
      intro e he
      rw [List.pairwise_append] at hpw
      exact hpw.2.2 e he x (List.mem_cons_self ..)
    obtain ⟨cl', hst, hI'⟩ := cliqueInv_step ba B M pre cl x hI (hM x (List.mem_cons_self ..)) hR
    rw [hst]
    have := cliqueInv_list ba B M L (pre ++ [x]) cl' hI'
      (fun y hy => hM y (List.mem_cons_of_mem _ hy)) (by simpa using hpw)
    simpa using this

/-! ## Term and sum loops -/

theorem tc1_list (ba : BoolAnalysis) :
    ∀ (L : List (Nat × Nat)) (acc : Array (Nat × Nat)), PosTerms ba L →
      (forIn (m := Id) L (none, acc) (TC.loop1 ba)).run =
        (none, ⟨acc.toList ++ L.map fun t => (t.1 / 2, t.2)⟩)
  | [], acc, _ => by simp
  | x :: L, acc, hpos => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨hk, hvb, hlo, hhi⟩ := hpos x (List.mem_cons_self ..)
    have hstep : (TC.loop1 ba x (none, acc)).run = .yield (none, acc.push (x.1 / 2, x.2)) := by
      obtain ⟨k, coeff⟩ := x
      unfold TC.loop1
      dsimp only at hk hvb hlo hhi ⊢
      have h1 : (k % 2 != 0) = false := by simp [hk]
      have h2 : (!ba.varBool.contains (k / 2)) = false := by simp [hvb]
      have h3 : (decide (1 ≤ coeff) && decide (coeff ≤ 64)) = true := by simp [hlo, hhi]
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hstep]
    rw [tc1_list ba L (acc.push (x.1 / 2, x.2)) (fun t ht => hpos t (List.mem_cons_of_mem _ ht))]
    simp

theorem tc3_list (M : Nat) :
    ∀ (L : List (Array Nat × Nat)) (s0 : Nat), (∀ q ∈ L, q.2 ≤ M) →
      s0 + L.length * M ≤ MAX_NONNEG_SEND_BOUND →
      ∃ s, (forIn (m := Id) L (none, s0) TC.loop3).run = (none, s) ∧ s ≤ s0 + L.length * M
  | [], s0, _, _ => ⟨s0, rfl, by simp⟩
  | q :: L, s0, hM, hb => by
    rw [List.forIn_cons, Id.run_bind]
    have hq := hM q (List.mem_cons_self ..)
    have hstep : (TC.loop3 q (none, s0)).run = .yield (none, s0 + q.2) := by
      obtain ⟨fst, maxC⟩ := q
      unfold TC.loop3
      dsimp only at hq ⊢
      have hle : ¬ (s0 + maxC > MAX_NONNEG_SEND_BOUND) := by
        simp only [List.length_cons] at hb
        have : maxC ≤ M := hq
        have : s0 + maxC ≤ s0 + (L.length + 1) * M := by
          have : M ≤ (L.length + 1) * M := Nat.le_mul_of_pos_left M (by omega)
          omega
        omega
      simp only [hle, ↓reduceIte]
      rfl
    rw [hstep]
    have hb' : s0 + q.2 + L.length * M ≤ MAX_NONNEG_SEND_BOUND := by
      simp only [List.length_cons, Nat.succ_mul] at hb; omega
    obtain ⟨s, hs, hle⟩ := tc3_list M L (s0 + q.2) (fun r hr => hM r (List.mem_cons_of_mem _ hr)) hb'
    refine ⟨s, hs, ?_⟩
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-! ## The bound -/

/-- Symmetric outlier relation on terms `(k, coeff)` (column `k / 2`). -/
def OutRel (ba : BoolAnalysis) (B : List Nat) (x y : Nat × Nat) : Prop :=
  x.1 / 2 ∈ B ∨ y.1 / 2 ∈ B ∨
    (ba.varsDisjoint (x.1 / 2) (y.1 / 2) = true ∧ ba.varsDisjoint (y.1 / 2) (x.1 / 2) = true)

/-- **Greedy-clique bound:** with every pair of terms outside `B` disjoint, the tight bound is
at most `c + (#terms in B + 1) · M`. -/
theorem tight_bound (ba : BoolAnalysis) (a : Affine) (B : List Nat) (M : Nat)
    (hpos : PosTerms ba a.terms.toList) (hM : ∀ t ∈ a.terms.toList, t.2 ≤ M)
    (hpw : a.terms.toList.Pairwise (OutRel ba B))
    (hb : a.c + ((a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M ≤
      MAX_NONNEG_SEND_BOUND) :
    ∃ t, ba.tightCliqueUpperBound a = some t ∧
      t ≤ a.c + ((a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M := by
  have hnot : ¬ (a.c > MAX_NONNEG_SEND_BOUND) := by
    have : a.c ≤ a.c + ((a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
      Nat.le_add_right _ _
    omega
  unfold tightCliqueUpperBound
  rw [ite_eq_right hnot]
  prog_step
  rw [Id.run_bind]
  generalize hp : (forIn (m := Id) a.terms _ _).run = p
  replace hp : (forIn a.terms (none, #[]) (TC.loop1 ba)).run = p := hp
  rw [← Array.forIn_toList, tc1_list ba a.terms.toList #[] hpos] at hp
  subst hp
  prog_step 3
  -- the sorted positive terms and the clique loop
  rw [Id.run_bind]
  generalize hc : (forIn (m := Id) (Array.qsort _ _) _ _).run = cl
  generalize hpt : (⟨(#[] : Array (Nat × Nat)).toList ++ a.terms.toList.map fun t => (t.1 / 2, t.2)⟩ :
    Array (Nat × Nat)) = pt at hc
  generalize hlt : (fun x y : Nat × Nat =>
    if (x.snd != y.snd) = true then decide (x.snd > y.snd) else decide (x.fst < y.fst)) = lt at hc
  replace hc : (forIn (pt.qsort lt) #[] (TC.loop2 ba)).run = cl := hc
  rw [← Array.forIn_toList] at hc
  have hptl : pt.toList = a.terms.toList.map fun t => (t.1 / 2, t.2) := by
    rw [← hpt]; simp
  have hperm : (pt.qsort lt).toList.Perm (a.terms.toList.map fun t => (t.1 / 2, t.2)) := by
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
    have hmap : (a.terms.toList.map fun t => (t.1 / 2, t.2)).Pairwise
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
      (a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length := by
    rw [(hperm.filter _).length_eq, List.filter_map, List.length_map]
    rfl
  have hsize : cl.size ≤ (a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 := by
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
  generalize hs : (forIn (m := Id) cl _ _).run = s
  replace hs : (forIn cl (none, a.c) TC.loop3).run = s := hs
  rw [← Array.forIn_toList] at hs
  have hb2 : a.c + cl.toList.length * M ≤ MAX_NONNEG_SEND_BOUND := by
    have : cl.toList.length * M ≤
        ((a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
      Nat.mul_le_mul_right M (by simpa using hsize)
    omega
  obtain ⟨sv, hsv, hle⟩ := tc3_list M cl.toList a.c hclM hb2
  rw [hsv] at hs
  subst hs
  prog_step 3
  refine ⟨sv, rfl, ?_⟩
  have : cl.toList.length * M ≤
      ((a.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M :=
    Nat.mul_le_mul_right M (by simpa using hsize)
  omega

/-- **Outlier bound:** a pure-positive tag whose non-`B` term pairs are pairwise disjoint and
with `c + (#B + 1) · M < 16` is bounded below `MEMSEG`. -/
theorem nonnegBoolAffBound_outlier (ba : BoolAnalysis) (ca : Affine) (B : List Nat) (M : Nat)
    (hpos : PosTerms ba ca.terms.toList) (hM : ∀ t ∈ ca.terms.toList, t.2 ≤ M)
    (hpw : ca.terms.toList.Pairwise (OutRel ba B)) (hc64 : ca.c ≤ 64)
    (hsum : ca.c + coeffSum ca.terms.toList ≤ MAX_NONNEG_SEND_BOUND)
    (hlt : ca.c + ((ca.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M < 16) :
    ∃ m, ba.nonnegBoolAffBound ca = some m ∧ m < MEMSEG_CHANNEL := by
  have hsub := dropZeroVars_terms_sublist ba ca
  have hc := dropZeroVars_c ba ca
  have hcs := coeffSum_sublist hsub
  obtain ⟨ub, hub, -⟩ := unpeeled_pos ba (ba.dropZeroVars ca) (hpos.sublist hsub) (by omega)
    (by omega)
  obtain ⟨m, hm, -, hmt⟩ := bound_of_core (core_of_unpeeled hub)
  have hcnt : ((ba.dropZeroVars ca).terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length ≤
      (ca.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length :=
    (hsub.filter _).length_le
  have hmul : ((ba.dropZeroVars ca).terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 ≤
      (ca.terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1 := by omega
  have hb : (ba.dropZeroVars ca).c +
      (((ba.dropZeroVars ca).terms.toList.filter (fun t => decide (t.1 / 2 ∈ B))).length + 1) * M ≤
      MAX_NONNEG_SEND_BOUND := by
    have := Nat.mul_le_mul_right M hmul
    unfold MAX_NONNEG_SEND_BOUND; omega
  obtain ⟨t, ht, hle⟩ := tight_bound ba (ba.dropZeroVars ca) B M (hpos.sublist hsub)
    (fun x hx => hM x (hsub.subset hx)) (hpw.sublist hsub) hb
  refine ⟨m, hm, ?_⟩
  have := hmt t ht
  have := Nat.mul_le_mul_right M hmul
  unfold MEMSEG_CHANNEL
  omega

end Ix.Cert.ProgramBridge.DynamicMemsegCert

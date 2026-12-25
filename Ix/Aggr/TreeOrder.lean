module
public import Ix.Aggr.Verification
import all Ix.Aggr.Verification

/-! # Tree-Order Leaf-List Composition & Deterministic Leaf-Acyclic Soundness (`Ix.Aggr.TreeOrder`)

Pure binary and n-ary composition lemmas for aggregation trees whose joins enforce
unidirectional left-to-right assumption discharge (`Aggr.JoinRel` and `Aggr.StructuralJoinRel`):
- `O_S = L_S ∪ R_S` (`subjects_iff`),
- `L_A ⊆ O_A` (`left_preserved`),
- `R_A ⊆ O_A ∪ L_S` (`discharge_right`),
- `O_A ⊆ L_A ∪ R_A` (`assumptions_sub`).

This covers both exact flat joins (`aggr_pair`, where `O_A = L_A ∪ (R_A \ L_S)`) and
partial structural Merkle joins (`aggr_pair_structural`, where `L_A ∪ (R_A \ L_S) ⊆ O_A ⊆ L_A ∪ R_A`),
as well as closed cross-binding unions (`L_A = R_A = O_A = ∅`). It does **not** require disjoint
subject ownership (`L_S ∩ R_S = ∅`), disjoint subjects and assumptions (`S ∩ A = ∅`), or any
global `WellFounded` / topological-order hypothesis.

This module stays Mathlib-free (matching `Ix/Aggr/*`) and `IxVM_A`-free (preserving
TCB-disjointness for `Ix.Cert.Aggr.EndToEnd` and `IxCCAiur.Compression.*`). Its core theorems
work over predicate sets `α → Prop` (matching `Aggr.JoinRel`, `Aggr.StructuralJoinRel`, and
`Aggr.AxiomMergeRel`), with direct `Membership`-generic wrappers (covering `Finset α`, `Set α`,
`Array α`, etc. via `(· ∈ ·)`) and concrete `List α` specializations.

Contents:
1. `JoinRel` constructors and projections (`JoinRel.of_unidirectional`, `JoinRel.of_exact`,
   `JoinRel.of_structural_sandwich`, `JoinRel.of_closed_union`).
2. In-order leaf-list discharge (`InorderDischarged`, `InorderDischargedAx`,
   `inorder_discharge_of_joinRel`, `inorder_discharge_of_structuralJoinRel`,
   `inorder_discharge_flatMap`, `JoinTree`, and `aggrDerivation_inorder_discharged`), plus
   mutual-cycle and self-discharge rejection controls.
3. Monotonic, cut-closed predicate composition (`cut_compose_of_joinRel`,
   `cut_compose_of_structuralJoinRel`, `cut_compose_of_inorder`, `cut_compose_ax_of_*`,
   and stateful `Base`/`Ext` extension folds `state_compose_of_*` / `ext_fold_of_*`).
4. `Membership`-generic and concrete `List` set variants (`MemJoinRel`, `ListJoinRel`,
   `inorder_discharge_of_listJoin`, `cut_compose_of_listJoin`, `cut_compose_of_list_inorder`).
5. TCB-clean deterministic leaf-acyclic soundness for `AggrDerivation` and `AggrDerivation19`
   (`CheckEnvAcyclic`, `wellFounded_of_unidirectional_join`,
   `aggrDerivation19_wellFounded_of_leafAcyclic`,
   `aggrDerivation19_checkEnv_sound_deterministic`,
   `aggrDerivation19_linked_checkEnv_sound_deterministic`).

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

universe u v w z

public section
namespace Aggr

/-! ## 1. `JoinRel` Constructors & Projections -/

/-- Equivalent disjunctive form of `JoinRel.discharge_right`: `AR ⊆ Aout ∪ SL`. -/
theorem JoinRel.right_sub {α : Type u} {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout) {x : α} (hx : AR x) :
    Aout x ∨ SL x := by
  by_cases hOut : Aout x
  · exact Or.inl hOut
  · exact Or.inr (hJoin.discharge_right x hx hOut)

/-- Construct a `JoinRel` from the four unidirectional set-inclusion conditions
`Sout = SL ∪ SR`, `AL ⊆ Aout`, `AR ⊆ Aout ∪ SL`, and `Aout ⊆ AL ∪ AR`. -/
theorem JoinRel.of_unidirectional {α : Type u} {SL AL SR AR Sout Aout : α → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hLeft : ∀ x, AL x → Aout x)
    (hRight : ∀ x, AR x → Aout x ∨ SL x)
    (hOut : ∀ x, Aout x → AL x ∨ AR x) :
    JoinRel SL AL SR AR Sout Aout where
  subjects_iff := hSubj
  left_preserved := hLeft
  discharge_right x hx hNotOut := (hRight x hx).elim (fun h => absurd h hNotOut) id
  assumptions_sub := hOut

/-- Construct a `JoinRel` from an exact flat-pair discharge `Aout = AL ∪ (AR \ SL)`. -/
theorem JoinRel.of_exact {α : Type u} {SL AL SR AR Sout Aout : α → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hAsm : ∀ x, Aout x ↔ AL x ∨ (AR x ∧ ¬ SL x)) :
    JoinRel SL AL SR AR Sout Aout where
  subjects_iff := hSubj
  left_preserved x hx := (hAsm x).mpr (Or.inl hx)
  discharge_right x hx hNotOut := by
    by_cases hSL : SL x
    · exact hSL
    · exact absurd ((hAsm x).mpr (Or.inr ⟨hx, hSL⟩)) hNotOut
  assumptions_sub x hx :=
    (hAsm x).mp hx |>.imp id And.left

/-- Construct a `StructuralJoinRel` from the structural-pair sandwich
`AL ∪ (AR \ SL) ⊆ Aout ⊆ AL ∪ AR` (allowing partial discharge, duplicate subjects, and
`S ∩ A ≠ ∅`). -/
theorem StructuralJoinRel.of_sandwich {α : Type u} {SL AL SR AR Sout Aout : α → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hLower : ∀ x, AL x ∨ (AR x ∧ ¬ SL x) → Aout x)
    (hUpper : ∀ x, Aout x → AL x ∨ AR x) :
    StructuralJoinRel SL AL SR AR Sout Aout where
  subjects_iff := hSubj
  left_preserved x hx := hLower x (Or.inl hx)
  discharge_right x hx hNotOut := by
    by_cases hSL : SL x
    · exact hSL
    · exact absurd (hLower x (Or.inr ⟨hx, hSL⟩)) hNotOut
  assumptions_sub := hUpper

/-- Construct a `JoinRel` from a closed subject union (`AL = AR = Aout = ∅`), as in Shape 15
`crossBinding`. -/
theorem JoinRel.of_closed_union {α : Type u} {SL SR Sout : α → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x) :
    JoinRel SL (fun _ => False) SR (fun _ => False) Sout (fun _ => False) where
  subjects_iff := hSubj
  left_preserved _ h := False.elim h
  discharge_right _ h _ := False.elim h
  assumptions_sub _ h := False.elim h

/-- Extensional transport of `JoinRel` across equivalent subject and assumption predicates. -/
theorem JoinRel.congr {α : Type u}
    {SL AL SR AR Sout Aout SL' AL' SR' AR' Sout' Aout' : α → Prop}
    (hSL : ∀ x, SL x ↔ SL' x) (hAL : ∀ x, AL x ↔ AL' x)
    (hSR : ∀ x, SR x ↔ SR' x) (hAR : ∀ x, AR x ↔ AR' x)
    (hSout : ∀ x, Sout x ↔ Sout' x) (hAout : ∀ x, Aout x ↔ Aout' x)
    (hJoin : JoinRel SL AL SR AR Sout Aout) :
    JoinRel SL' AL' SR' AR' Sout' Aout' where
  subjects_iff x := by
    rw [← hSout x, ← hSL x, ← hSR x]
    exact hJoin.subjects_iff x
  left_preserved x hx := (hAout x).mp (hJoin.left_preserved x ((hAL x).mpr hx))
  discharge_right x hx hNot :=
    (hSL x).mp (hJoin.discharge_right x ((hAR x).mpr hx) (fun h => hNot ((hAout x).mp h)))
  assumptions_sub x hx :=
    (hJoin.assumptions_sub x ((hAout x).mpr hx)).imp (hAL x).mp (hAR x).mp

/-! ## 2. In-Order Leaf-List Discharge -/

/-- Union of subjects owned by the first `k` leaves of `leaves` (`⋃_{j < k} S_j`). -/
@[expose] def prefixSubjects {α : Type u} {β : Type v}
    (subj : β → α → Prop) (leaves : List β) (k : Nat) (x : α) : Prop :=
  ∃ (j : Nat) (_ : j < k) (hj : j < leaves.length), subj leaves[j] x

/-- In-order unidirectional discharge invariant for a leaf list `leaves` covering a node with
subject set `rootS` and open assumption set `rootA`:
1. `subjects_iff`: `rootS = ⋃_i S_i`.
2. `assumptions_sub`: `rootA ⊆ ⋃_i A_i`.
3. `discharged_left`: for every leaf `i < leaves.length`, `A_i ⊆ rootA ∪ ⋃_{j < i} S_j`.

This requires no `WellFounded` relation, no disjointness of `S_i`, and no disjointness of
`S_i` and `A_i`. -/
structure InorderDischarged {α : Type u} {β : Type v}
    (subj asm : β → α → Prop) (leaves : List β) (rootS rootA : α → Prop) : Prop where
  subjects_iff : ∀ x, rootS x ↔ ∃ lf ∈ leaves, subj lf x
  assumptions_sub : ∀ x, rootA x → ∃ lf ∈ leaves, asm lf x
  discharged_left : ∀ (i : Nat) (hi : i < leaves.length) (x : α),
    asm leaves[i] x →
      rootA x ∨ ∃ (j : Nat) (hj : j < i), subj (leaves[j]'(Nat.lt_trans hj hi)) x

/-- The empty leaf list covers empty subjects and empty assumptions. -/
theorem InorderDischarged.nil {α : Type u} {β : Type v} (subj asm : β → α → Prop) :
    InorderDischarged subj asm [] (fun _ => False) (fun _ => False) where
  subjects_iff _ := ⟨False.elim, fun ⟨_, h, _⟩ => nomatch h⟩
  assumptions_sub _ h := False.elim h
  discharged_left _ hi _ _ := nomatch hi

/-- A single leaf trivially satisfies `InorderDischarged`. -/
theorem InorderDischarged.singleton {α : Type u} {β : Type v}
    (subj asm : β → α → Prop) (lf : β) :
    InorderDischarged subj asm [lf] (subj lf) (asm lf) where
  subjects_iff x := ⟨fun h => ⟨lf, List.mem_cons_self, h⟩, fun ⟨g, hg, h⟩ => by
    rcases List.mem_singleton.mp hg with rfl
    exact h⟩
  assumptions_sub _ hx := ⟨lf, List.mem_cons_self, hx⟩
  discharged_left i hi _ hx := by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact Or.inl hx

/-- Extensional transport of `InorderDischarged` across equivalent root predicates (e.g.
pass-through wraps and binding/eval discharge steps). -/
theorem InorderDischarged.congr {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA rootS' rootA' : α → Prop}
    (hS : ∀ x, rootS x ↔ rootS' x) (hA : ∀ x, rootA x ↔ rootA' x)
    (h : InorderDischarged subj asm leaves rootS rootA) :
    InorderDischarged subj asm leaves rootS' rootA' where
  subjects_iff x := (hS x).symm.trans (h.subjects_iff x)
  assumptions_sub x hx := h.assumptions_sub x ((hA x).mpr hx)
  discharged_left i hi x hx :=
    (h.discharged_left i hi x hx).imp (hA x).mp id

/-- A single leaf satisfies `InorderDischarged` for equivalent root predicates. -/
theorem InorderDischarged.singleton_iff {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {lf : β} {rootS rootA : α → Prop}
    (hS : ∀ x, rootS x ↔ subj lf x) (hA : ∀ x, rootA x ↔ asm lf x) :
    InorderDischarged subj asm [lf] rootS rootA :=
  (InorderDischarged.singleton subj asm lf).congr (fun x => (hS x).symm) (fun x => (hA x).symm)

/-- Indexed form of `subjects_iff`. -/
theorem InorderDischarged.subjects_iff_getElem {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA) (x : α) :
    rootS x ↔ ∃ (i : Nat) (hi : i < leaves.length), subj leaves[i] x := by
  rw [h.subjects_iff]
  constructor
  · rintro ⟨lf, hmem, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨leaves[i], List.getElem_mem hi, hx⟩

/-- Every assumption of leaf `i` absent from `rootA` is owned by some strictly earlier leaf
`j < i` (`A_i \ rootA ⊆ ⋃_{j < i} S_j`). -/
theorem InorderDischarged.discharged_left_of_not_root {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA)
    {i : Nat} (hi : i < leaves.length) {x : α}
    (hAsm : asm leaves[i] x) (hNotRoot : ¬ rootA x) :
    ∃ (j : Nat) (hj : j < i), subj (leaves[j]'(Nat.lt_trans hj hi)) x :=
  (h.discharged_left i hi x hAsm).elim (fun hr => absurd hr hNotRoot) id

/-- Contrapositive form: `rootA ⊇ ⋃_i (A_i \ ⋃_{j < i} S_j)`. -/
theorem InorderDischarged.undischarged_mem_root {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA)
    {i : Nat} (hi : i < leaves.length) {x : α}
    (hAsm : asm leaves[i] x)
    (hNoneBefore : ∀ (j : Nat) (hj : j < i), ¬ subj (leaves[j]'(Nat.lt_trans hj hi)) x) :
    rootA x :=
  (h.discharged_left i hi x hAsm).elim id fun ⟨j, hj, hs⟩ => absurd hs (hNoneBefore j hj)

/-- Closed-root specialization: when `rootA = ∅`, every assumption of leaf `i` is owned by some
strictly earlier leaf `j < i`. -/
theorem InorderDischarged.discharged_left_closed {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA)
    (hEmpty : ∀ x, ¬ rootA x)
    {i : Nat} (hi : i < leaves.length) {x : α} (hAsm : asm leaves[i] x) :
    ∃ (j : Nat) (hj : j < i), subj (leaves[j]'(Nat.lt_trans hj hi)) x :=
  h.discharged_left_of_not_root hi hAsm (hEmpty x)

/-- Every assumption of the leftmost leaf survives into `rootA`. -/
theorem InorderDischarged.first_assumptions_sub {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA)
    (hpos : 0 < leaves.length) {x : α} (hAsm : asm leaves[0] x) :
    rootA x :=
  h.undischarged_mem_root hpos hAsm fun _ hj => nomatch hj

/-- On a closed root, the leftmost leaf has no assumptions. -/
theorem InorderDischarged.first_assumptions_empty {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm leaves rootS rootA)
    (hEmpty : ∀ x, ¬ rootA x) (hpos : 0 < leaves.length) {x : α} :
    ¬ asm leaves[0] x :=
  fun hAsm => hEmpty x (h.first_assumptions_sub hpos hAsm)

/-- Reindex the leaf carrier of `InorderDischarged` along a function `f`. -/
theorem InorderDischarged.map {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : γ → α → Prop} (f : β → γ)
    {leaves : List β} {rootS rootA : α → Prop}
    (h : InorderDischarged (fun b => subj (f b)) (fun b => asm (f b)) leaves rootS rootA) :
    InorderDischarged subj asm (leaves.map f) rootS rootA where
  subjects_iff x := by
    rw [h.subjects_iff]
    constructor
    · rintro ⟨b, hb, hs⟩
      exact ⟨f b, List.mem_map_of_mem hb, hs⟩
    · rintro ⟨c, hc, hs⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact ⟨b, hb, hs⟩
  assumptions_sub x hx := by
    obtain ⟨b, hb, ha⟩ := h.assumptions_sub x hx
    exact ⟨f b, List.mem_map_of_mem hb, ha⟩
  discharged_left i hi x hx := by
    have hi' : i < leaves.length := by simpa using hi
    have hx' : asm (f leaves[i]) x := by simpa using hx
    rcases h.discharged_left i hi' x hx' with hr | ⟨j, hj, hs⟩
    · exact Or.inl hr
    · exact Or.inr ⟨j, hj, by simpa using hs⟩

/-- **Binary in-order discharge (`inorder_discharge_of_joinRel`):**
Joining in-order leaf lists `leavesL` and `leavesR` under any `JoinRel` preserves
`InorderDischarged` on `leavesL ++ leavesR`: every leaf `i`'s assumptions lie in
`Aout ∪ ⋃_{j < i} S_j`, and `⋃_i S_i = Sout`, with no `WellFounded`, topological-order,
or disjoint-owner assumption. -/
theorem inorder_discharge_of_joinRel {α : Type u} {β : Type v}
    {subj asm : β → α → Prop}
    {leavesL leavesR : List β} {SL AL SR AR Sout Aout : α → Prop}
    (hL : InorderDischarged subj asm leavesL SL AL)
    (hR : InorderDischarged subj asm leavesR SR AR)
    (hJoin : JoinRel SL AL SR AR Sout Aout) :
    InorderDischarged subj asm (leavesL ++ leavesR) Sout Aout where
  subjects_iff x := by
    rw [hJoin.subjects_iff, hL.subjects_iff, hR.subjects_iff]
    constructor
    · rintro (⟨lf, hmem, hs⟩ | ⟨lf, hmem, hs⟩)
      · exact ⟨lf, List.mem_append_left leavesR hmem, hs⟩
      · exact ⟨lf, List.mem_append_right leavesL hmem, hs⟩
    · rintro ⟨lf, hmem, hs⟩
      rcases List.mem_append.mp hmem with hmemL | hmemR
      · exact Or.inl ⟨lf, hmemL, hs⟩
      · exact Or.inr ⟨lf, hmemR, hs⟩
  assumptions_sub x hx := by
    rcases hJoin.assumptions_sub x hx with hxL | hxR
    · obtain ⟨lf, hmem, ha⟩ := hL.assumptions_sub x hxL
      exact ⟨lf, List.mem_append_left leavesR hmem, ha⟩
    · obtain ⟨lf, hmem, ha⟩ := hR.assumptions_sub x hxR
      exact ⟨lf, List.mem_append_right leavesL hmem, ha⟩
  discharged_left i hi x hx := by
    by_cases hiL : i < leavesL.length
    · rw [List.getElem_append_left hiL] at hx
      rcases hL.discharged_left i hiL x hx with hAL | ⟨j, hj, hs⟩
      · exact Or.inl (hJoin.left_preserved x hAL)
      · refine Or.inr ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hiL)]
        exact hs
    · have hle : leavesL.length ≤ i := Nat.le_of_not_lt hiL
      have hlen : (leavesL ++ leavesR).length = leavesL.length + leavesR.length := List.length_append
      have hk : i - leavesL.length < leavesR.length := by omega
      rw [List.getElem_append_right hle] at hx
      rcases hR.discharged_left (i - leavesL.length) hk x hx with hAR | ⟨m, hm, hs⟩
      · rcases hJoin.right_sub hAR with hAout | hSL
        · exact Or.inl hAout
        · obtain ⟨j, hj, hsL⟩ := (hL.subjects_iff_getElem x).mp hSL
          refine Or.inr ⟨j, Nat.lt_of_lt_of_le hj hle, ?_⟩
          rw [List.getElem_append_left hj]
          exact hsL
      · refine Or.inr ⟨leavesL.length + m, by omega, ?_⟩
        have hidx : leavesL.length ≤ leavesL.length + m := Nat.le_add_right _ _
        rw [List.getElem_append_right hidx]
        simpa [Nat.add_sub_cancel_left] using hs

/-- Specialization of `inorder_discharge_of_joinRel` to `StructuralJoinRel` (Shapes `6–9`). -/
theorem inorder_discharge_of_structuralJoinRel {α : Type u} {β : Type v}
    {subj asm : β → α → Prop}
    {leavesL leavesR : List β} {SL AL SR AR Sout Aout : α → Prop}
    (hL : InorderDischarged subj asm leavesL SL AL)
    (hR : InorderDischarged subj asm leavesR SR AR)
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout) :
    InorderDischarged subj asm (leavesL ++ leavesR) Sout Aout :=
  inorder_discharge_of_joinRel hL hR hJoin.toJoinRel

/-- Specialization of `inorder_discharge_of_joinRel` to a closed subject union (Shape `15`). -/
theorem inorder_discharge_of_closed_union {α : Type u} {β : Type v}
    {subj asm : β → α → Prop}
    {leavesL leavesR : List β} {SL SR Sout : α → Prop}
    (hL : InorderDischarged subj asm leavesL SL (fun _ => False))
    (hR : InorderDischarged subj asm leavesR SR (fun _ => False))
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x) :
    InorderDischarged subj asm (leavesL ++ leavesR) Sout (fun _ => False) :=
  inorder_discharge_of_joinRel hL hR (JoinRel.of_closed_union hSubj)

/-- **N-ary in-order flattening (`inorder_discharge_flatMap`):**
If an ordered list of subtrees `parts` satisfies `InorderDischarged partS partA parts rootS rootA`
and each subtree `p ∈ parts` covers `subLeaves p` in order, then `parts.flatMap subLeaves`
satisfies `InorderDischarged subj asm (parts.flatMap subLeaves) rootS rootA`. -/
theorem inorder_discharge_flatMap {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {partS partA : γ → α → Prop}
    (subLeaves : γ → List β) :
    ∀ {parts : List γ} {rootS rootA : α → Prop},
      InorderDischarged partS partA parts rootS rootA →
      (∀ p ∈ parts, InorderDischarged subj asm (subLeaves p) (partS p) (partA p)) →
      InorderDischarged subj asm (parts.flatMap subLeaves) rootS rootA
  | [], _, _, hOrd, _ =>
    (InorderDischarged.nil subj asm).congr
      (fun x => by
        rw [hOrd.subjects_iff]
        exact ⟨False.elim, fun ⟨_, hm, _⟩ => nomatch hm⟩)
      (fun x => ⟨False.elim, fun hx => by
        obtain ⟨_, hm, _⟩ := hOrd.assumptions_sub x hx
        exact nomatch hm⟩)
  | p :: ps, rootS, rootA, hOrd, hSubs => by
    let tailS : α → Prop := fun x => ∃ q ∈ ps, partS q x
    let tailA : α → Prop := fun x => (∃ q ∈ ps, partA q x) ∧ (rootA x ∨ partS p x)
    have hTailOrd : InorderDischarged partS partA ps tailS tailA :=
      { subjects_iff := fun _ => Iff.rfl
        assumptions_sub := fun _ hx => hx.1
        discharged_left := fun i hi x hx => by
          have hi' : i + 1 < (p :: ps).length := Nat.succ_lt_succ hi
          rcases hOrd.discharged_left (i + 1) hi' x hx with hRoot | ⟨j, hj, hs⟩
          · exact Or.inl ⟨⟨ps[i], List.getElem_mem hi, hx⟩, Or.inl hRoot⟩
          · cases j with
            | zero =>
              exact Or.inl ⟨⟨ps[i], List.getElem_mem hi, hx⟩, Or.inr hs⟩
            | succ j' =>
              exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hs⟩ }
    have hJoin : JoinRel (partS p) (partA p) tailS tailA rootS rootA :=
      { subjects_iff := fun x => by
          rw [hOrd.subjects_iff]
          constructor
          · rintro ⟨q, hq, hs⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inl hs
            · exact Or.inr ⟨q, hq', hs⟩
          · rintro (hp | ⟨q, hq, hs⟩)
            · exact ⟨p, List.mem_cons_self, hp⟩
            · exact ⟨q, List.mem_cons_of_mem p hq, hs⟩
        left_preserved := fun x hx =>
          hOrd.first_assumptions_sub (Nat.zero_lt_succ _) hx
        discharge_right := fun _ hx hNotRoot =>
          hx.2.elim (fun hr => absurd hr hNotRoot) id
        assumptions_sub := fun x hx => by
          obtain ⟨q, hq, ha⟩ := hOrd.assumptions_sub x hx
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl ha
          · exact Or.inr ⟨⟨q, hq', ha⟩, Or.inl hx⟩ }
    have hpOrd := hSubs p List.mem_cons_self
    have hpsOrd := inorder_discharge_flatMap subLeaves hTailOrd
      (fun q hq => hSubs q (List.mem_cons_of_mem p hq))
    simpa only [List.flatMap_cons] using inorder_discharge_of_joinRel hpOrd hpsOrd hJoin

/-! ### Cycle & Self-Discharge Rejection Controls -/

/-- No `JoinRel` can produce an empty assumption set when the left child has an assumption. -/
theorem joinRel_not_closed_of_left_asm {α : Type u} {SL AL SR AR Sout Aout : α → Prop}
    (hEmpty : ∀ x, ¬ Aout x) {x : α} (hx : AL x) :
    ¬ JoinRel SL AL SR AR Sout Aout :=
  fun hJoin => hEmpty x (hJoin.left_preserved x hx)

/-- Two children that each carry at least one assumption (in particular a mutual cycle
`({y}, {x})` and `({x}, {y})`) cannot yield a closed root in either join order. -/
theorem joinRel_rejects_mutual_cycle {α : Type u} {SL AL SR AR Sout : α → Prop}
    (hL : ∃ x, AL x) (hR : ∃ y, AR y) :
    ¬ JoinRel SL AL SR AR Sout (fun _ => False) ∧
    ¬ JoinRel SR AR SL AL Sout (fun _ => False) :=
  let ⟨_, hx⟩ := hL
  let ⟨_, hy⟩ := hR
  ⟨fun h => h.left_preserved _ hx, fun h => h.left_preserved _ hy⟩

/-- A single leaf cannot discharge its own assumption even when `S ∩ A ≠ ∅`. -/
theorem inorder_discharged_singleton_self_asm {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {lf : β} {rootS rootA : α → Prop}
    (h : InorderDischarged subj asm [lf] rootS rootA) {x : α} (hx : asm lf x) :
    rootA x :=
  h.first_assumptions_sub (Nat.zero_lt_succ 0) hx

/-! ### Axiom-Union Tracking (`AxiomMergeRel`) -/

/-- In-order discharge together with exact union of leaf axiom sets (`A7`). -/
structure InorderDischargedAx {α : Type u} {β : Type v} {γ : Type w}
    (subj asm : β → α → Prop) (ax : β → γ → Prop)
    (leaves : List β) (rootS rootA : α → Prop) (rootAx : γ → Prop) : Prop
    extends InorderDischarged subj asm leaves rootS rootA where
  axioms_iff : ∀ a, rootAx a ↔ ∃ lf ∈ leaves, ax lf a

/-- A single leaf satisfies `InorderDischargedAx`. -/
theorem InorderDischargedAx.singleton {α : Type u} {β : Type v} {γ : Type w}
    (subj asm : β → α → Prop) (ax : β → γ → Prop) (lf : β) :
    InorderDischargedAx subj asm ax [lf] (subj lf) (asm lf) (ax lf) where
  toInorderDischarged := InorderDischarged.singleton subj asm lf
  axioms_iff a := ⟨fun h => ⟨lf, List.mem_cons_self, h⟩, fun ⟨g, hg, h⟩ => by
    rcases List.mem_singleton.mp hg with rfl
    exact h⟩

/-- Binary join preserving `InorderDischargedAx` under `JoinRel` and `AxiomMergeRel`. -/
theorem inorder_discharge_ax_of_joinRel {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop}
    {leavesL leavesR : List β} {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedAx subj asm ax leavesL SL AL AxL)
    (hR : InorderDischargedAx subj asm ax leavesR SR AR AxR)
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut) :
    InorderDischargedAx subj asm ax (leavesL ++ leavesR) Sout Aout AxOut where
  toInorderDischarged :=
    inorder_discharge_of_joinRel hL.toInorderDischarged hR.toInorderDischarged hJoin
  axioms_iff a := by
    rw [hAx a, hL.axioms_iff, hR.axioms_iff]
    constructor
    · rintro (⟨lf, hm, ha⟩ | ⟨lf, hm, ha⟩)
      · exact ⟨lf, List.mem_append_left leavesR hm, ha⟩
      · exact ⟨lf, List.mem_append_right leavesL hm, ha⟩
    · rintro ⟨lf, hm, ha⟩
      rcases List.mem_append.mp hm with hmL | hmR
      · exact Or.inl ⟨lf, hmL, ha⟩
      · exact Or.inr ⟨lf, hmR, ha⟩

/-- Specialization of `inorder_discharge_ax_of_joinRel` to `StructuralJoinRel`. -/
theorem inorder_discharge_ax_of_structuralJoinRel {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop}
    {leavesL leavesR : List β} {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedAx subj asm ax leavesL SL AL AxL)
    (hR : InorderDischargedAx subj asm ax leavesR SR AR AxR)
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut) :
    InorderDischargedAx subj asm ax (leavesL ++ leavesR) Sout Aout AxOut :=
  inorder_discharge_ax_of_joinRel hL hR hJoin.toJoinRel hAx

/-- Specialization of `inorder_discharge_ax_of_joinRel` to a closed subject union. -/
theorem inorder_discharge_ax_of_closed_union {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop}
    {leavesL leavesR : List β} {SL SR Sout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedAx subj asm ax leavesL SL (fun _ => False) AxL)
    (hR : InorderDischargedAx subj asm ax leavesR SR (fun _ => False) AxR)
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hAx : AxiomMergeRel AxL AxR AxOut) :
    InorderDischargedAx subj asm ax (leavesL ++ leavesR) Sout (fun _ => False) AxOut :=
  inorder_discharge_ax_of_joinRel hL hR (JoinRel.of_closed_union hSubj) hAx

/-! ### Full Semantic-Leaf Tracking (`checkEnv | bindingAux | eqCheckAux`) -/

/-- Role of a leaf in a full semantic aggregation tree traversal:
- `checkEnv`: contributes to `(rootS, rootA)` (in-order discharged) and to `rootAx`.
- `bindingAux`: right child of `dischargeBinding` (Shapes `13–14`); proves a role binding, does
  not contribute to `rootS`, `rootA`, or `rootAx`.
- `eqCheckAux`: right child of `dischargeEvalMode2` (Shape `18` Mode 2); discharges an
  `EvalAssumption` via `@Eq` `Claim.check`, does not contribute to `rootS` or `rootA`, and does
  contribute to `rootAx`. -/
inductive SemanticLeafKind where
  | checkEnv
  | bindingAux
  | eqCheckAux
  deriving DecidableEq, Repr

namespace SemanticLeafKind

/-- Whether a leaf contributes to the root's `A7` user-axiom union (`checkEnv` or `eqCheckAux`). -/
@[expose] def isAxContributor : SemanticLeafKind → Bool
  | .checkEnv => true
  | .eqCheckAux => true
  | .bindingAux => false

/-- Retag any leaf appearing in a `dischargeBinding` right child as `.bindingAux`. -/
@[expose] def retagBinding : SemanticLeafKind → SemanticLeafKind
  | _ => .bindingAux

/-- Retag leaves appearing in a `dischargeEvalMode2` right child: axiom contributors
(`checkEnv | eqCheckAux`) become `.eqCheckAux`, while `.bindingAux` stays `.bindingAux`. -/
@[expose] def retagEqCheck : SemanticLeafKind → SemanticLeafKind
  | .checkEnv => .eqCheckAux
  | .eqCheckAux => .eqCheckAux
  | .bindingAux => .bindingAux

@[simp] theorem isAxContributor_retagEqCheck (k : SemanticLeafKind) :
    k.retagEqCheck.isAxContributor = k.isAxContributor := by
  cases k <;> rfl

@[simp] theorem retagEqCheck_ne_checkEnv (k : SemanticLeafKind) :
    k.retagEqCheck ≠ .checkEnv := by
  cases k <;> decide

@[simp] theorem retagBinding_ne_checkEnv (k : SemanticLeafKind) :
    k.retagBinding ≠ .checkEnv := by
  cases k <;> decide

end SemanticLeafKind

/-- A leaf paired with its `SemanticLeafKind` role. -/
structure TaggedLeaf (β : Type v) where
  kind : SemanticLeafKind
  leaf : β
  deriving DecidableEq, Repr

/-- Extract the in-order `checkEnv` leaves from a tagged leaf list. -/
@[expose] def checkEnvProjection {β : Type v} (leaves : List (TaggedLeaf β)) : List β :=
  (leaves.filter (fun lf => lf.kind == .checkEnv)).map (·.leaf)

/-- Extract the axiom-contributing leaves (`checkEnv | eqCheckAux`) from a tagged leaf list. -/
@[expose] def axLeavesProjection {β : Type v} (leaves : List (TaggedLeaf β)) : List β :=
  (leaves.filter (fun lf => lf.kind.isAxContributor)).map (·.leaf)

/-- Extract the `bindingAux` leaves from a tagged leaf list. -/
@[expose] def bindingAuxProjection {β : Type v} (leaves : List (TaggedLeaf β)) : List β :=
  (leaves.filter (fun lf => lf.kind == .bindingAux)).map (·.leaf)

/-- Extract the `eqCheckAux` leaves from a tagged leaf list. -/
@[expose] def eqCheckAuxProjection {β : Type v} (leaves : List (TaggedLeaf β)) : List β :=
  (leaves.filter (fun lf => lf.kind == .eqCheckAux)).map (·.leaf)

theorem checkEnvProjection_append {β : Type v} (l r : List (TaggedLeaf β)) :
    checkEnvProjection (l ++ r) = checkEnvProjection l ++ checkEnvProjection r := by
  simp [checkEnvProjection, List.filter_append]

theorem checkEnvProjection_map_retagBinding {β : Type v} (l : List (TaggedLeaf β)) :
    checkEnvProjection (l.map fun lf => ⟨lf.kind.retagBinding, lf.leaf⟩) = [] := by
  simp [checkEnvProjection, List.filter_map, SemanticLeafKind.retagBinding]

theorem checkEnvProjection_map_retagEqCheck {β : Type v} (l : List (TaggedLeaf β)) :
    checkEnvProjection (l.map fun lf => ⟨lf.kind.retagEqCheck, lf.leaf⟩) = [] := by
  have h : (l.map fun lf => (⟨lf.kind.retagEqCheck, lf.leaf⟩ : TaggedLeaf β)).filter
      (fun lf => lf.kind == .checkEnv) = [] := by
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.filter_cons]
      have hne : (a.kind.retagEqCheck == .checkEnv) = false := by
        cases a.kind <;> rfl
      simp [hne, ih]
  simp [checkEnvProjection, h]

/-- Full semantic-leaf in-order discharge invariant covering `checkEnv`, `bindingAux`
(Shapes `13–14`), and `eqCheckAux` (Shape `18` Mode 2):
1. `toInorderDischarged`: `InorderDischarged` on `checkEnvProjection leaves`.
2. `axioms_iff`: `rootAx` is the exact union of `ax` over all `checkEnv | eqCheckAux` leaves.
3. `binding_aux_ok`: every `bindingAux` leaf satisfies `bindingOk`.
4. `eqCheck_aux_ok`: every `eqCheckAux` leaf satisfies `eqOk`. -/
structure InorderDischargedFull {α : Type u} {β : Type v} {γ : Type w}
    (subj asm : β → α → Prop) (ax : β → γ → Prop)
    (bindingOk eqOk : β → Prop)
    (leaves : List (TaggedLeaf β))
    (rootS rootA : α → Prop) (rootAx : γ → Prop) : Prop
    extends InorderDischarged subj asm (checkEnvProjection leaves) rootS rootA where
  axioms_iff : ∀ a, rootAx a ↔
    ∃ lf ∈ leaves, lf.kind.isAxContributor = true ∧ ax lf.leaf a
  binding_aux_ok : ∀ lf ∈ leaves, lf.kind = .bindingAux → bindingOk lf.leaf
  eqCheck_aux_ok : ∀ lf ∈ leaves, lf.kind = .eqCheckAux → eqOk lf.leaf

/-- A single `checkEnv` leaf trivially satisfies `InorderDischargedFull`. -/
theorem InorderDischargedFull.singleton {α : Type u} {β : Type v} {γ : Type w}
    (subj asm : β → α → Prop) (ax : β → γ → Prop)
    (bindingOk eqOk : β → Prop) (lf : β) :
    InorderDischargedFull subj asm ax bindingOk eqOk
      [⟨.checkEnv, lf⟩] (subj lf) (asm lf) (ax lf) where
  toInorderDischarged := InorderDischarged.singleton subj asm lf
  axioms_iff a := by
    constructor
    · intro h
      exact ⟨⟨.checkEnv, lf⟩, List.mem_cons_self, rfl, h⟩
    · rintro ⟨g, hg, _, ha⟩
      rcases List.mem_singleton.mp hg with rfl
      exact ha
  binding_aux_ok g hg hk := by
    rcases List.mem_singleton.mp hg with rfl
    cases hk
  eqCheck_aux_ok g hg hk := by
    rcases List.mem_singleton.mp hg with rfl
    cases hk

/-- Extensional transport of `InorderDischargedFull` across equivalent root predicates. -/
theorem InorderDischargedFull.congr {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leaves : List (TaggedLeaf β)}
    {rootS rootA rootS' rootA' : α → Prop} {rootAx rootAx' : γ → Prop}
    (hS : ∀ x, rootS x ↔ rootS' x) (hA : ∀ x, rootA x ↔ rootA' x)
    (hAx : ∀ a, rootAx a ↔ rootAx' a)
    (h : InorderDischargedFull subj asm ax bindingOk eqOk leaves rootS rootA rootAx) :
    InorderDischargedFull subj asm ax bindingOk eqOk leaves rootS' rootA' rootAx' where
  toInorderDischarged := h.toInorderDischarged.congr hS hA
  axioms_iff a := (hAx a).symm.trans (h.axioms_iff a)
  binding_aux_ok := h.binding_aux_ok
  eqCheck_aux_ok := h.eqCheck_aux_ok

/-- Recover `InorderDischargedAx` whenever a tagged leaf list carries no `eqCheckAux` leaves. -/
theorem InorderDischargedFull.toInorderDischargedAx_of_no_eqCheck {α : Type u} {β : Type v}
    {γ : Type w} {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leaves : List (TaggedLeaf β)} {rootS rootA : α → Prop} {rootAx : γ → Prop}
    (h : InorderDischargedFull subj asm ax bindingOk eqOk leaves rootS rootA rootAx)
    (hNoEq : ∀ lf ∈ leaves, lf.kind ≠ .eqCheckAux) :
    InorderDischargedAx subj asm ax (checkEnvProjection leaves) rootS rootA rootAx where
  toInorderDischarged := h.toInorderDischarged
  axioms_iff a := by
    rw [h.axioms_iff]
    constructor
    · rintro ⟨lf, hm, haxC, ha⟩
      have hce : lf.kind = .checkEnv := by
        cases hk : lf.kind
        · rfl
        · rw [hk] at haxC; cases haxC
        · exact (hNoEq lf hm hk).elim
      refine ⟨lf.leaf, List.mem_map.mpr ⟨lf, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩, ha⟩
      simp [hce]
    · rintro ⟨b, hb, ha⟩
      obtain ⟨lf, hflt, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hm, hce⟩ := List.mem_filter.mp hflt
      have hkeq : lf.kind = .checkEnv := beq_iff_eq.mp hce
      exact ⟨lf, hm, by simp [hkeq, SemanticLeafKind.isAxContributor], ha⟩

/-- Binary join preserving `InorderDischargedFull` under `JoinRel` and `AxiomMergeRel`. -/
theorem inorder_discharge_full_of_joinRel {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leavesL leavesR : List (TaggedLeaf β)}
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedFull subj asm ax bindingOk eqOk leavesL SL AL AxL)
    (hR : InorderDischargedFull subj asm ax bindingOk eqOk leavesR SR AR AxR)
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut) :
    InorderDischargedFull subj asm ax bindingOk eqOk
      (leavesL ++ leavesR) Sout Aout AxOut where
  toInorderDischarged := by
    rw [checkEnvProjection_append]
    exact inorder_discharge_of_joinRel hL.toInorderDischarged hR.toInorderDischarged hJoin
  axioms_iff a := by
    rw [hAx a, hL.axioms_iff, hR.axioms_iff]
    constructor
    · rintro (⟨lf, hm, hc, ha⟩ | ⟨lf, hm, hc, ha⟩)
      · exact ⟨lf, List.mem_append_left leavesR hm, hc, ha⟩
      · exact ⟨lf, List.mem_append_right leavesL hm, hc, ha⟩
    · rintro ⟨lf, hm, hc, ha⟩
      rcases List.mem_append.mp hm with hmL | hmR
      · exact Or.inl ⟨lf, hmL, hc, ha⟩
      · exact Or.inr ⟨lf, hmR, hc, ha⟩
  binding_aux_ok lf hmem hk :=
    (List.mem_append.mp hmem).elim (fun h => hL.binding_aux_ok lf h hk)
      (fun h => hR.binding_aux_ok lf h hk)
  eqCheck_aux_ok lf hmem hk :=
    (List.mem_append.mp hmem).elim (fun h => hL.eqCheck_aux_ok lf h hk)
      (fun h => hR.eqCheck_aux_ok lf h hk)

/-- Specialization of `inorder_discharge_full_of_joinRel` to `StructuralJoinRel`. -/
theorem inorder_discharge_full_of_structuralJoinRel {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leavesL leavesR : List (TaggedLeaf β)}
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedFull subj asm ax bindingOk eqOk leavesL SL AL AxL)
    (hR : InorderDischargedFull subj asm ax bindingOk eqOk leavesR SR AR AxR)
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut) :
    InorderDischargedFull subj asm ax bindingOk eqOk
      (leavesL ++ leavesR) Sout Aout AxOut :=
  inorder_discharge_full_of_joinRel hL hR hJoin.toJoinRel hAx

/-- Attach a binding-discharge auxiliary leaf list (Shapes `13–14`): preserves `(rootS, rootA)` and
`rootAx` from the left `CheckEnv` subtree while recording all right-child leaves as `.bindingAux`. -/
theorem inorder_discharge_full_with_binding {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leavesL leavesR : List (TaggedLeaf β)}
    {rootS rootA rootS' rootA' : α → Prop} {rootAx rootAx' : γ → Prop}
    (hL : InorderDischargedFull subj asm ax bindingOk eqOk leavesL rootS rootA rootAx)
    (hS : ∀ x, rootS x ↔ rootS' x) (hA : ∀ x, rootA x ↔ rootA' x)
    (hAx : ∀ a, rootAx a ↔ rootAx' a)
    (hBindR : ∀ lf ∈ leavesR, bindingOk lf.leaf) :
    InorderDischargedFull subj asm ax bindingOk eqOk
      (leavesL ++ leavesR.map fun lf => ⟨lf.kind.retagBinding, lf.leaf⟩)
      rootS' rootA' rootAx' where
  toInorderDischarged := by
    rw [checkEnvProjection_append, checkEnvProjection_map_retagBinding, List.append_nil]
    exact hL.toInorderDischarged.congr hS hA
  axioms_iff a := by
    rw [← hAx a, hL.axioms_iff]
    constructor
    · rintro ⟨lf, hm, hc, ha⟩
      exact ⟨lf, List.mem_append_left _ hm, hc, ha⟩
    · rintro ⟨lf, hm, hc, ha⟩
      rcases List.mem_append.mp hm with hmL | hmR
      · exact ⟨lf, hmL, hc, ha⟩
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hmR
        simp [SemanticLeafKind.retagBinding, SemanticLeafKind.isAxContributor] at hc
  binding_aux_ok lf hm hk := by
    rcases List.mem_append.mp hm with hmL | hmR
    · exact hL.binding_aux_ok lf hmL hk
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmR
      exact hBindR g hg
  eqCheck_aux_ok lf hm hk := by
    rcases List.mem_append.mp hm with hmL | hmR
    · exact hL.eqCheck_aux_ok lf hmL hk
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hmR
      simp [SemanticLeafKind.retagBinding] at hk

/-- Attach an `@Eq` `Claim.check` auxiliary leaf tree (Shape `18` Mode 2): preserves
`(rootS, rootA)` from the left `evalAssumed` subtree, retags right-child axiom contributors as
`.eqCheckAux`, preserves right-child `.bindingAux` leaves, and merges `AxL ∪ AxR = AxOut`. -/
theorem inorder_discharge_full_with_eqCheck {α : Type u} {β : Type v} {γ : Type w}
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leavesL leavesR : List (TaggedLeaf β)}
    {rootS rootA rootS' rootA' SR AR : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hL : InorderDischargedFull subj asm ax bindingOk eqOk leavesL rootS rootA AxL)
    (hR : InorderDischargedFull subj asm ax bindingOk eqOk leavesR SR AR AxR)
    (hS : ∀ x, rootS x ↔ rootS' x) (hA : ∀ x, rootA x ↔ rootA' x)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hEqR : ∀ lf ∈ leavesR, lf.kind.isAxContributor = true → eqOk lf.leaf) :
    InorderDischargedFull subj asm ax bindingOk eqOk
      (leavesL ++ leavesR.map fun lf => ⟨lf.kind.retagEqCheck, lf.leaf⟩)
      rootS' rootA' AxOut where
  toInorderDischarged := by
    rw [checkEnvProjection_append, checkEnvProjection_map_retagEqCheck, List.append_nil]
    exact hL.toInorderDischarged.congr hS hA
  axioms_iff a := by
    rw [hAx a, hL.axioms_iff, hR.axioms_iff]
    constructor
    · rintro (⟨lf, hm, hc, ha⟩ | ⟨lf, hm, hc, ha⟩)
      · exact ⟨lf, List.mem_append_left _ hm, hc, ha⟩
      · exact ⟨⟨lf.kind.retagEqCheck, lf.leaf⟩,
          List.mem_append_right _ (List.mem_map_of_mem hm), by simpa using hc, ha⟩
    · rintro ⟨lf, hm, hc, ha⟩
      rcases List.mem_append.mp hm with hmL | hmR
      · exact Or.inl ⟨lf, hmL, hc, ha⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmR
        exact Or.inr ⟨g, hg, by simpa using hc, ha⟩
  binding_aux_ok lf hm hk := by
    rcases List.mem_append.mp hm with hmL | hmR
    · exact hL.binding_aux_ok lf hmL hk
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmR
      have hgk : g.kind = .bindingAux := by
        cases hkk : g.kind <;> simp [hkk, SemanticLeafKind.retagEqCheck] at hk
        rfl
      exact hR.binding_aux_ok g hg hgk
  eqCheck_aux_ok lf hm hk := by
    rcases List.mem_append.mp hm with hmL | hmR
    · exact hL.eqCheck_aux_ok lf hmL hk
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmR
      have hgc : g.kind.isAxContributor = true := by
        cases hkk : g.kind <;> simp [hkk, SemanticLeafKind.retagEqCheck] at hk
        · rfl
        · rfl
      exact hEqR g hg hgc

/-! ### Explicit Binary Join Trees & `AggrDerivation` Extraction -/

/-- Binary aggregation tree with leaf payload `β`, pass-through wraps, and `JoinRel` nodes. -/
inductive JoinTree {α : Type u} {β : Type v} (subj asm : β → α → Prop) :
    (α → Prop) → (α → Prop) → Type (max u v) where
  | leaf (lf : β) : JoinTree subj asm (subj lf) (asm lf)
  | wrap {S A S' A' : α → Prop} :
      (∀ x, S x ↔ S' x) → (∀ x, A x ↔ A' x) →
      JoinTree subj asm S A → JoinTree subj asm S' A'
  | join {SL AL SR AR Sout Aout : α → Prop} :
      JoinTree subj asm SL AL → JoinTree subj asm SR AR →
      JoinRel SL AL SR AR Sout Aout →
      JoinTree subj asm Sout Aout

/-- Left-to-right in-order flattening of a `JoinTree`'s leaves. -/
@[expose] def JoinTree.leaves {α : Type u} {β : Type v} {subj asm : β → α → Prop}
    {S A : α → Prop} : JoinTree subj asm S A → List β
  | .leaf lf => [lf]
  | .wrap _ _ t => t.leaves
  | .join tL tR _ => tL.leaves ++ tR.leaves

/-- Every `JoinTree` has at least one leaf. -/
theorem JoinTree.leaves_ne_nil {α : Type u} {β : Type v} {subj asm : β → α → Prop}
    {S A : α → Prop} (t : JoinTree subj asm S A) : t.leaves ≠ [] := by
  induction t with
  | leaf _ => simp [JoinTree.leaves]
  | wrap _ _ _ ih => exact ih
  | join _ _ _ ihL _ =>
    simp only [JoinTree.leaves, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h ihL

/-- Every `JoinTree`'s in-order leaf list satisfies `InorderDischarged`. -/
theorem JoinTree.inorder_discharged {α : Type u} {β : Type v} {subj asm : β → α → Prop}
    {S A : α → Prop} (t : JoinTree subj asm S A) :
    InorderDischarged subj asm t.leaves S A := by
  induction t with
  | leaf lf => exact InorderDischarged.singleton subj asm lf
  | wrap hS hA _ ih => exact ih.congr hS hA
  | join _ _ hJoin ihL ihR => exact inorder_discharge_of_joinRel ihL ihR hJoin

/-- Every `AggrDerivation` admits a non-empty in-order list of valid leaves satisfying
`InorderDischarged`, with no `WellFounded` or disjointness assumption. -/
theorem aggrDerivation_inorder_discharged {α : Type u}
    {Checked : α → Prop} {Dep : α → α → Prop} {S A : α → Prop}
    (h : AggrDerivation Checked Dep S A) :
    ∃ leaves : List ((α → Prop) × (α → Prop)),
      leaves ≠ [] ∧
      InorderDischarged Prod.fst Prod.snd leaves S A ∧
      ∀ lf ∈ leaves, LeafValid Checked Dep lf.1 lf.2 := by
  induction h with
  | @leaf S₀ A₀ hLeaf =>
    refine ⟨[(S₀, A₀)], List.cons_ne_nil _ _, InorderDischarged.singleton _ _ (S₀, A₀), ?_⟩
    intro lf hlf
    rcases List.mem_singleton.mp hlf with rfl
    exact hLeaf
  | wrap _ ih => exact ih
  | join _ _ hJoin ihL ihR =>
    obtain ⟨lL, hneL, hOrdL, hvL⟩ := ihL
    obtain ⟨lR, _, hOrdR, hvR⟩ := ihR
    refine ⟨lL ++ lR, fun heq => hneL (List.append_eq_nil_iff.mp heq).1,
      inorder_discharge_of_joinRel hOrdL hOrdR hJoin, ?_⟩
    intro lf hlf
    rcases List.mem_append.mp hlf with hL | hR
    · exact hvL lf hL
    · exact hvR lf hR

/-! ## 3. Cut-Closed Predicate Composition & Stateful Folds -/

/-- Convert an exact-difference cut rule `Holds (SL ∪ SR) (AL ∪ (AR \ SL))` (together with
monotonicity) into the sequential discharge step rule used below. -/
theorem cut_step_of_diff {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR},
      Holds SL AL → Holds SR AR →
      Holds (fun x => SL x ∨ SR x) (fun x => AL x ∨ (AR x ∧ ¬ SL x)))
    {SL AL SR AR : α → Prop} (hSub : ∀ x, AR x → AL x ∨ SL x)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds (fun x => SL x ∨ SR x) AL :=
  hMono (fun _ h => h) (fun x hx => hx.elim id fun ⟨hAR, hNotSL⟩ =>
    (hSub x hAR).elim id fun hSL => absurd hSL hNotSL) (hCut hL hR)

/-- **Binary cut composition (`cut_compose_of_joinRel`):**
Any monotonic (downward in `S`, upward in `A`), cut-closed predicate `Holds S A` is preserved
by any `JoinRel`. -/
theorem cut_compose_of_joinRel {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout Aout := by
  have hL' : Holds SL Aout := hMono (fun _ h => h) hJoin.left_preserved hL
  have hMid := hCut (fun _ hx => hJoin.right_sub hx) hL' hR
  exact hMono (fun x hx => (hJoin.subjects_iff x).mp hx) (fun _ h => h) hMid

/-- Closed-root specialization of `cut_compose_of_joinRel` (`Aout = ∅`). -/
theorem cut_compose_of_joinRel_closed {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hEmpty : ∀ x, ¬ Aout x)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout (fun _ => False) :=
  hMono (fun _ h => h) (fun x hx => False.elim (hEmpty x hx))
    (cut_compose_of_joinRel hMono hCut hJoin hL hR)

/-- Specialization of `cut_compose_of_joinRel` to `StructuralJoinRel`. -/
theorem cut_compose_of_structuralJoinRel {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout Aout :=
  cut_compose_of_joinRel hMono hCut hJoin.toJoinRel hL hR

/-- Closed-root specialization of `cut_compose_of_structuralJoinRel`. -/
theorem cut_compose_of_structuralJoinRel_closed {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hEmpty : ∀ x, ¬ Aout x)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout (fun _ => False) :=
  cut_compose_of_joinRel_closed hMono hCut hJoin.toJoinRel hEmpty hL hR

/-- Specialization of `cut_compose_of_joinRel` to a closed subject union. -/
theorem cut_compose_of_closed_union {α : Type u}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {SL SR Sout : α → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hL : Holds SL (fun _ => False)) (hR : Holds SR (fun _ => False)) :
    Holds Sout (fun _ => False) :=
  cut_compose_of_joinRel hMono hCut (JoinRel.of_closed_union hSubj) hL hR

private theorem cut_compose_prefix_aux {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf))
    {k : Nat} (hk : k ≤ leaves.length) (hpos : 0 < k) :
    Holds (prefixSubjects subj leaves k) rootA := by
  induction k with
  | zero => exact nomatch hpos
  | succ k ih =>
    have hkLt : k < leaves.length := Nat.lt_of_succ_le hk
    have hCur : Holds (subj leaves[k]) (asm leaves[k]) := hLeaves _ (List.getElem_mem hkLt)
    have hSub : ∀ x, asm leaves[k] x → rootA x ∨ prefixSubjects subj leaves k x := by
      intro x hx
      rcases hOrd.discharged_left k hkLt x hx with hr | ⟨j, hj, hs⟩
      · exact Or.inl hr
      · exact Or.inr ⟨j, hj, Nat.lt_trans hj hkLt, hs⟩
    have hStep : Holds (prefixSubjects subj leaves k) rootA →
        Holds (prefixSubjects subj leaves (k + 1)) rootA := by
      intro hPrev
      refine hMono (fun x hx => ?_) (fun _ h => h) (hCut hSub hPrev hCur)
      obtain ⟨j, hj, hjLen, hs⟩ := hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Or.inl ⟨j, hlt, hjLen, hs⟩
      · exact Or.inr hs
    cases k with
    | zero =>
      refine hMono (fun x hx => ?_) (fun x hx => ?_) hCur
      · obtain ⟨j, hj, _, hs⟩ := hx
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact hs
      · exact hOrd.first_assumptions_sub hkLt hx
    | succ k' =>
      exact hStep (ih (Nat.le_of_lt hkLt) (Nat.zero_lt_succ k'))

/-- **In-order leaf-list fold (non-empty, no `empty` axiom needed):**
Folding a monotonic, cut-closed predicate `Holds` left-to-right over a non-empty list of leaves
satisfying `InorderDischarged` establishes `Holds rootS rootA`. -/
theorem cut_compose_of_inorder_nonempty {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hne : leaves ≠ [])
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS rootA := by
  have hpos : 0 < leaves.length := by
    cases leaves with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Nat.zero_lt_succ _
  have hAll := cut_compose_prefix_aux hMono hCut hOrd hLeaves (Nat.le_refl _) hpos
  refine hMono (fun x hx => ?_) (fun _ h => h) hAll
  obtain ⟨i, hi, hs⟩ := (hOrd.subjects_iff_getElem x).mp hx
  exact ⟨i, hi, hi, hs⟩

/-- **In-order leaf-list fold (`cut_compose_of_inorder`):**
Folding a monotonic, cut-closed predicate `Holds` left-to-right over any leaf list satisfying
`InorderDischarged` (including `[]`, given `hEmpty : Holds ∅ ∅`) yields `Holds rootS rootA`. -/
theorem cut_compose_of_inorder {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hEmpty : Holds (fun _ => False) (fun _ => False))
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS rootA := by
  cases leaves with
  | nil =>
    refine hMono (fun x hx => ?_) (fun _ h => False.elim h) hEmpty
    obtain ⟨_, hm, _⟩ := (hOrd.subjects_iff x).mp hx
    exact nomatch hm
  | cons lf rest =>
    exact cut_compose_of_inorder_nonempty hMono hCut hOrd (List.cons_ne_nil lf rest) hLeaves

/-- Closed-root specialization of `cut_compose_of_inorder` (`rootA = ∅`). -/
theorem cut_compose_of_inorder_closed {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hEmpty : Holds (fun _ => False) (fun _ => False))
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS (fun _ => False) :=
  hMono (fun _ h => h) (fun x hx => False.elim (hRootEmpty x hx))
    (cut_compose_of_inorder hMono hCut hEmpty hOrd hLeaves)

/-- Closed-root, non-empty specialization of `cut_compose_of_inorder_nonempty`. -/
theorem cut_compose_of_inorder_closed_nonempty {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hne : leaves ≠ [])
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS (fun _ => False) :=
  hMono (fun _ h => h) (fun x hx => False.elim (hRootEmpty x hx))
    (cut_compose_of_inorder_nonempty hMono hCut hOrd hne hLeaves)

/-- Fold over a `JoinTree`'s in-order leaves preserves `Holds S A` without requiring `Holds ∅ ∅`. -/
theorem cut_compose_of_joinTree {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {subj asm : β → α → Prop} {S A : α → Prop}
    (t : JoinTree subj asm S A)
    (hLeaves : ∀ lf ∈ t.leaves, Holds (subj lf) (asm lf)) :
    Holds S A :=
  cut_compose_of_inorder_nonempty hMono hCut t.inorder_discharged t.leaves_ne_nil hLeaves

/-- Closed-root specialization of `cut_compose_of_joinTree`. -/
theorem cut_compose_of_joinTree_closed {α : Type u} {β : Type v}
    {Holds : (α → Prop) → (α → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    {subj asm : β → α → Prop} {S A : α → Prop}
    (t : JoinTree subj asm S A)
    (hRootEmpty : ∀ x, ¬ A x)
    (hLeaves : ∀ lf ∈ t.leaves, Holds (subj lf) (asm lf)) :
    Holds S (fun _ => False) :=
  cut_compose_of_inorder_closed_nonempty hMono hCut t.inorder_discharged t.leaves_ne_nil
    hRootEmpty hLeaves

/-! ### Axiom-Monotone Cut Composition (`AxiomMergeRel`) -/

/-- Binary cut composition with `A7` axiom-set union (`AxiomMergeRel`). -/
theorem cut_compose_ax_of_joinRel {α : Type u} {γ : Type w}
    {Holds : (γ → Prop) → (α → Prop) → (α → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hL : Holds AxL SL AL) (hR : Holds AxR SR AR) :
    Holds AxOut Sout Aout :=
  cut_compose_of_joinRel (Holds := Holds AxOut) hMono hCut hJoin
    (hMonoAx (fun _ ha => hAx.left_sub ha) hL)
    (hMonoAx (fun _ ha => hAx.right_sub ha) hR)

/-- Specialization of `cut_compose_ax_of_joinRel` to `StructuralJoinRel`. -/
theorem cut_compose_ax_of_structuralJoinRel {α : Type u} {γ : Type w}
    {Holds : (γ → Prop) → (α → Prop) → (α → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : γ → Prop}
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hL : Holds AxL SL AL) (hR : Holds AxR SR AR) :
    Holds AxOut Sout Aout :=
  cut_compose_ax_of_joinRel (Holds := Holds) hMonoAx hMono hCut hJoin.toJoinRel hAx hL hR

/-- In-order leaf-list cut composition with `A7` axiom-set union. -/
theorem cut_compose_ax_of_inorder {α : Type u} {β : Type v} {γ : Type w}
    {Holds : (γ → Prop) → (α → Prop) → (α → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    (hEmpty : ∀ Ax, Holds Ax (fun _ => False) (fun _ => False))
    {subj asm : β → α → Prop} {ax : β → γ → Prop}
    {leaves : List β} {rootS rootA : α → Prop} {rootAx : γ → Prop}
    (hOrd : InorderDischargedAx subj asm ax leaves rootS rootA rootAx)
    (hLeaves : ∀ lf ∈ leaves, Holds (ax lf) (subj lf) (asm lf)) :
    Holds rootAx rootS rootA :=
  cut_compose_of_inorder (Holds := Holds rootAx) hMono hCut (hEmpty rootAx)
    hOrd.toInorderDischarged fun lf hlf =>
      hMonoAx (fun a ha => (hOrd.axioms_iff a).mpr ⟨lf, hlf, ha⟩) (hLeaves lf hlf)

/-- Closed-root specialization of `cut_compose_ax_of_inorder`. -/
theorem cut_compose_ax_of_inorder_closed {α : Type u} {β : Type v} {γ : Type w}
    {Holds : (γ → Prop) → (α → Prop) → (α → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    (hEmpty : ∀ Ax, Holds Ax (fun _ => False) (fun _ => False))
    {subj asm : β → α → Prop} {ax : β → γ → Prop}
    {leaves : List β} {rootS rootA : α → Prop} {rootAx : γ → Prop}
    (hOrd : InorderDischargedAx subj asm ax leaves rootS rootA rootAx)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hLeaves : ∀ lf ∈ leaves, Holds (ax lf) (subj lf) (asm lf)) :
    Holds rootAx rootS (fun _ => False) :=
  hMono (fun _ h => h) (fun x hx => False.elim (hRootEmpty x hx))
    (cut_compose_ax_of_inorder (Holds := Holds) hMonoAx hMono hCut hEmpty hOrd hLeaves)

/-- Axiom-monotone in-order cut composition over `InorderDischargedFull`: every `checkEnv` leaf
contributes its axioms to `rootAx` (alongside any `eqCheckAux` leaves), so folding `Holds` across
`checkEnvProjection leaves` yields `Holds rootAx rootS rootA`. -/
theorem cut_compose_ax_of_inorder_full {α : Type u} {β : Type v} {γ : Type w}
    {Holds : (γ → Prop) → (α → Prop) → (α → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    (hEmpty : ∀ Ax, Holds Ax (fun _ => False) (fun _ => False))
    {subj asm : β → α → Prop} {ax : β → γ → Prop} {bindingOk eqOk : β → Prop}
    {leaves : List (TaggedLeaf β)} {rootS rootA : α → Prop} {rootAx : γ → Prop}
    (hOrd : InorderDischargedFull subj asm ax bindingOk eqOk leaves rootS rootA rootAx)
    (hLeaves : ∀ lf ∈ checkEnvProjection leaves, Holds (ax lf) (subj lf) (asm lf)) :
    Holds rootAx rootS rootA :=
  cut_compose_of_inorder (Holds := Holds rootAx) hMono hCut (hEmpty rootAx)
    hOrd.toInorderDischarged fun b hb => by
      obtain ⟨lf, hflt, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hm, hce⟩ := List.mem_filter.mp hflt
      have hkeq : lf.kind = .checkEnv := beq_iff_eq.mp hce
      exact hMonoAx
        (fun a ha => (hOrd.axioms_iff a).mpr ⟨lf, hm, by simp [hkeq, SemanticLeafKind.isAxContributor], ha⟩)
        (hLeaves lf.leaf hb)

/-! ### Stateful Extension (`Base` / `Ext`) Folds -/

/-- Binary stateful extension composition (`Holds S A := ∀ X₀, Base X₀ A → ∃ X₁, Ext X₀ X₁ S`)
along a `JoinRel`. -/
theorem state_compose_of_joinRel {α : Type u} {State : Type z}
    {Base : State → (α → Prop) → Prop}
    {Ext : State → State → (α → Prop) → Prop}
    (hBaseMono : ∀ {X A A'}, (∀ a, A a → A' a) → Base X A' → Base X A)
    (hExtMono : ∀ {X Y S S'}, (∀ s, S' s → S s) → Ext X Y S → Ext X Y S')
    (hAdvance : ∀ {X Y S A1 A2}, (∀ a, A2 a → A1 a ∨ S a) →
      Base X A1 → Ext X Y S → Base Y A2)
    (hTrans : ∀ {X Y Z S1 S2}, Ext X Y S1 → Ext Y Z S2 → Ext X Z (fun s => S1 s ∨ S2 s))
    {SL AL SR AR Sout Aout : α → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hL : ∀ X₀, Base X₀ AL → ∃ X₁, Ext X₀ X₁ SL)
    (hR : ∀ X₀, Base X₀ AR → ∃ X₁, Ext X₀ X₁ SR) :
    ∀ X₀, Base X₀ Aout → ∃ X₁, Ext X₀ X₁ Sout :=
  cut_compose_of_joinRel
    (Holds := fun S A => ∀ X₀, Base X₀ A → ∃ X₁, Ext X₀ X₁ S)
    (fun hS hA h X₀ hb =>
      let ⟨X₁, he⟩ := h X₀ (hBaseMono hA hb)
      ⟨X₁, hExtMono hS he⟩)
    (fun hSub h1 h2 X₀ hb =>
      let ⟨X₁, he1⟩ := h1 X₀ hb
      let ⟨X₂, he2⟩ := h2 X₁ (hAdvance hSub hb he1)
      ⟨X₂, hTrans he1 he2⟩)
    hJoin hL hR

/-- In-order stateful extension fold (`∀ X₀, Base X₀ A → ∃ X₁, Ext X₀ X₁ S`). -/
theorem state_compose_of_inorder {α : Type u} {β : Type v} {State : Type z}
    {Base : State → (α → Prop) → Prop}
    {Ext : State → State → (α → Prop) → Prop}
    (hBaseMono : ∀ {X A A'}, (∀ a, A a → A' a) → Base X A' → Base X A)
    (hExtMono : ∀ {X Y S S'}, (∀ s, S' s → S s) → Ext X Y S → Ext X Y S')
    (hRefl : ∀ X, Base X (fun _ => False) → Ext X X (fun _ => False))
    (hAdvance : ∀ {X Y S A1 A2}, (∀ a, A2 a → A1 a ∨ S a) →
      Base X A1 → Ext X Y S → Base Y A2)
    (hTrans : ∀ {X Y Z S1 S2}, Ext X Y S1 → Ext Y Z S2 → Ext X Z (fun s => S1 s ∨ S2 s))
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hLeaves : ∀ lf ∈ leaves, ∀ X₀, Base X₀ (asm lf) → ∃ X₁, Ext X₀ X₁ (subj lf)) :
    ∀ X₀, Base X₀ rootA → ∃ X₁, Ext X₀ X₁ rootS :=
  cut_compose_of_inorder
    (Holds := fun S A => ∀ X₀, Base X₀ A → ∃ X₁, Ext X₀ X₁ S)
    (fun hS hA h X₀ hb =>
      let ⟨X₁, he⟩ := h X₀ (hBaseMono hA hb)
      ⟨X₁, hExtMono hS he⟩)
    (fun hSub h1 h2 X₀ hb =>
      let ⟨X₁, he1⟩ := h1 X₀ hb
      let ⟨X₂, he2⟩ := h2 X₁ (hAdvance hSub hb he1)
      ⟨X₂, hTrans he1 he2⟩)
    (fun X₀ hb => ⟨X₀, hRefl X₀ hb⟩)
    hOrd hLeaves

/-- Closed-root stateful extension fold: starting from any `X₀` satisfying `Base X₀ ∅`, yields
an extended state `X₁` with `Ext X₀ X₁ rootS`. -/
theorem state_compose_of_inorder_closed {α : Type u} {β : Type v} {State : Type z}
    {Base : State → (α → Prop) → Prop}
    {Ext : State → State → (α → Prop) → Prop}
    (hBaseMono : ∀ {X A A'}, (∀ a, A a → A' a) → Base X A' → Base X A)
    (hExtMono : ∀ {X Y S S'}, (∀ s, S' s → S s) → Ext X Y S → Ext X Y S')
    (hRefl : ∀ X, Base X (fun _ => False) → Ext X X (fun _ => False))
    (hAdvance : ∀ {X Y S A1 A2}, (∀ a, A2 a → A1 a ∨ S a) →
      Base X A1 → Ext X Y S → Base Y A2)
    (hTrans : ∀ {X Y Z S1 S2}, Ext X Y S1 → Ext Y Z S2 → Ext X Z (fun s => S1 s ∨ S2 s))
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hLeaves : ∀ lf ∈ leaves, ∀ X₀, Base X₀ (asm lf) → ∃ X₁, Ext X₀ X₁ (subj lf))
    {X₀ : State} (hBase₀ : Base X₀ (fun _ => False)) :
    ∃ X₁, Ext X₀ X₁ rootS :=
  state_compose_of_inorder (Base := Base) (Ext := Ext)
    hBaseMono hExtMono hRefl hAdvance hTrans hOrd hLeaves X₀
    (hBaseMono (fun x hx => False.elim (hRootEmpty x hx)) hBase₀)

/-- Environment-extension fold specialization with a reflexive-transitive extension preorder
`Ext`, state validity invariant `Valid`, and monotone membership predicate `In`. -/
theorem ext_fold_of_inorder {α : Type u} {β : Type v} {State : Type z}
    {In : State → α → Prop} {Valid : State → Prop} {Ext : State → State → Prop}
    (hRefl : ∀ X, Ext X X)
    (hTrans : ∀ {X Y Z}, Ext X Y → Ext Y Z → Ext X Z)
    (hInMono : ∀ {X Y x}, Ext X Y → In X x → In Y x)
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hStep : ∀ lf ∈ leaves, ∀ X₀, Valid X₀ → (∀ a, asm lf a → In X₀ a) →
      ∃ X₁, Ext X₀ X₁ ∧ Valid X₁ ∧ ∀ s, subj lf s → In X₁ s)
    {X₀ : State} (hV₀ : Valid X₀) (hIn₀ : ∀ a, rootA a → In X₀ a) :
    ∃ X₁, Ext X₀ X₁ ∧ Valid X₁ ∧ ∀ s, rootS s → In X₁ s :=
  state_compose_of_inorder
    (Base := fun X A => Valid X ∧ ∀ a, A a → In X a)
    (Ext := fun X Y S => Ext X Y ∧ Valid Y ∧ ∀ s, S s → In Y s)
    (fun hA ⟨hv, hi⟩ => ⟨hv, fun a ha => hi a (hA a ha)⟩)
    (fun hS ⟨he, hv, hi⟩ => ⟨he, hv, fun s hs => hi s (hS s hs)⟩)
    (fun X ⟨hv, _⟩ => ⟨hRefl X, hv, fun _ h => False.elim h⟩)
    (fun hSub ⟨_, hiX⟩ ⟨he, hvY, hiY⟩ => ⟨hvY, fun a ha =>
      (hSub a ha).elim (fun h1 => hInMono he (hiX a h1)) (hiY a)⟩)
    (fun ⟨he1, _, hi1⟩ ⟨he2, hv2, hi2⟩ => ⟨hTrans he1 he2, hv2, fun s hs =>
      hs.elim (fun h1 => hInMono he2 (hi1 s h1)) (hi2 s)⟩)
    hOrd (fun lf hlf X₀ ⟨hv, hi⟩ => hStep lf hlf X₀ hv hi) X₀ ⟨hV₀, hIn₀⟩

/-- Closed-root specialization of `ext_fold_of_inorder`. -/
theorem ext_fold_of_inorder_closed {α : Type u} {β : Type v} {State : Type z}
    {In : State → α → Prop} {Valid : State → Prop} {Ext : State → State → Prop}
    (hRefl : ∀ X, Ext X X)
    (hTrans : ∀ {X Y Z}, Ext X Y → Ext Y Z → Ext X Z)
    (hInMono : ∀ {X Y x}, Ext X Y → In X x → In Y x)
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hRootEmpty : ∀ x, ¬ rootA x)
    (hStep : ∀ lf ∈ leaves, ∀ X₀, Valid X₀ → (∀ a, asm lf a → In X₀ a) →
      ∃ X₁, Ext X₀ X₁ ∧ Valid X₁ ∧ ∀ s, subj lf s → In X₁ s)
    {X₀ : State} (hV₀ : Valid X₀) :
    ∃ X₁, Ext X₀ X₁ ∧ Valid X₁ ∧ ∀ s, rootS s → In X₁ s :=
  ext_fold_of_inorder (In := In) (Valid := Valid) (Ext := Ext)
    hRefl hTrans hInMono hOrd hStep hV₀
    (fun a ha => False.elim (hRootEmpty a ha))

/-! ## 4. `Membership`-Generic & Concrete `List` Set Variants -/

/-- `JoinRel` lifted to any container type `γ` with `Membership α γ` (such as `List α`,
`Array α`, `Std.HashSet α`, or Mathlib's `Finset α` / `Set α`). -/
abbrev MemJoinRel {α : Type u} {γ : Type v} [Membership α γ]
    (SL AL SR AR Sout Aout : γ) : Prop :=
  JoinRel (· ∈ SL) (· ∈ AL) (· ∈ SR) (· ∈ AR) (· ∈ Sout) (· ∈ Aout)

/-- Construct `MemJoinRel` from membership-level unidirectional discharge conditions. -/
theorem memJoinRel_of_spec {α : Type u} {γ : Type v} [Membership α γ]
    {SL AL SR AR Sout Aout : γ}
    (hSubj : ∀ x, x ∈ Sout ↔ x ∈ SL ∨ x ∈ SR)
    (hLeft : ∀ x, x ∈ AL → x ∈ Aout)
    (hRight : ∀ x, x ∈ AR → x ∈ Aout ∨ x ∈ SL)
    (hOut : ∀ x, x ∈ Aout → x ∈ AL ∨ x ∈ AR) :
    MemJoinRel SL AL SR AR Sout Aout :=
  JoinRel.of_unidirectional hSubj hLeft hRight hOut

/-- Binary in-order discharge for `Membership`-equipped containers. -/
theorem inorder_discharge_of_memJoin {α : Type u} {β : Type v} {γ : Type w} [Membership α γ]
    {subj asm : β → γ} {leavesL leavesR : List β} {SL AL SR AR Sout Aout : γ}
    (hL : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leavesL (· ∈ SL) (· ∈ AL))
    (hR : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leavesR (· ∈ SR) (· ∈ AR))
    (hJoin : MemJoinRel SL AL SR AR Sout Aout) :
    InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      (leavesL ++ leavesR) (· ∈ Sout) (· ∈ Aout) :=
  inorder_discharge_of_joinRel hL hR hJoin

/-- Binary cut composition for a predicate `Holds : γ → γ → Prop` over any `Membership` container
equipped with a binary union `union` (e.g. `Finset.union` or `List.append`). -/
theorem cut_compose_of_memJoin {α : Type u} {γ : Type v} [Membership α γ]
    {union : γ → γ → γ}
    {Holds : γ → γ → Prop}
    (hUnion : ∀ s t x, x ∈ union s t ↔ x ∈ s ∨ x ∈ t)
    (hMono : ∀ {S S' A A' : γ}, (∀ x, x ∈ S' → x ∈ S) → (∀ x, x ∈ A → x ∈ A') →
      Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR : γ}, (∀ x, x ∈ AR → x ∈ AL ∨ x ∈ SL) →
      Holds SL AL → Holds SR AR → Holds (union SL SR) AL)
    {SL AL SR AR Sout Aout : γ}
    (hJoin : MemJoinRel SL AL SR AR Sout Aout)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout Aout := by
  have hL' : Holds SL Aout := hMono (fun _ h => h) hJoin.left_preserved hL
  have hMid := hCut (fun _ hx => hJoin.right_sub hx) hL' hR
  exact hMono (fun x hx => (hUnion SL SR x).mpr ((hJoin.subjects_iff x).mp hx)) (fun _ h => h) hMid

/-- In-order fold composition for a predicate `Holds : γ → γ → Prop` over any `Membership`
container with an empty element `empty` and union `union` (e.g. `Finset` with `∅`, `∪`, or
`List` with `[]`, `++`). -/
theorem cut_compose_of_mem_inorder {α : Type u} {β : Type v} {γ : Type w} [Membership α γ]
    {empty : γ} {union : γ → γ → γ}
    {Holds : γ → γ → Prop}
    (hEmptyMem : ∀ x, x ∉ empty)
    (hUnion : ∀ s t x, x ∈ union s t ↔ x ∈ s ∨ x ∈ t)
    (hMono : ∀ {S S' A A' : γ}, (∀ x, x ∈ S' → x ∈ S) → (∀ x, x ∈ A → x ∈ A') →
      Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR : γ}, (∀ x, x ∈ AR → x ∈ AL ∨ x ∈ SL) →
      Holds SL AL → Holds SR AR → Holds (union SL SR) AL)
    (hEmptyHolds : Holds empty empty)
    {subj asm : β → γ} {leaves : List β} {rootS rootA : γ}
    (hOrd : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leaves (· ∈ rootS) (· ∈ rootA))
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS rootA := by
  have hPref : ∀ (k : Nat), k ≤ leaves.length →
      ∃ acc : γ,
        (∀ x, x ∈ acc ↔ prefixSubjects (fun lf y => y ∈ subj lf) leaves k x) ∧
        Holds acc rootA := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨empty, fun x => ⟨fun h => absurd h (hEmptyMem x), fun ⟨_, hj, _, _⟩ => nomatch hj⟩,
        hMono (fun _ h => h) (fun x hx => absurd hx (hEmptyMem x)) hEmptyHolds⟩
    | succ k ih =>
      have hkLt : k < leaves.length := Nat.lt_of_succ_le hk
      obtain ⟨acc, hAcc, hAccHolds⟩ := ih (Nat.le_of_lt hkLt)
      refine ⟨union acc (subj leaves[k]), fun x => ?_, ?_⟩
      · rw [hUnion, hAcc]
        constructor
        · rintro (⟨j, hj, hjLen, hs⟩ | hs)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hjLen, hs⟩
          · exact ⟨k, Nat.lt_succ_self k, hkLt, hs⟩
        · rintro ⟨j, hj, hjLen, hs⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact Or.inl ⟨j, hlt, hjLen, hs⟩
          · exact Or.inr hs
      · refine hCut (fun x hx => ?_) hAccHolds (hLeaves _ (List.getElem_mem hkLt))
        rw [hAcc]
        rcases hOrd.discharged_left k hkLt x hx with hr | ⟨j, hj, hs⟩
        · exact Or.inl hr
        · exact Or.inr ⟨j, hj, Nat.lt_trans hj hkLt, hs⟩
  obtain ⟨acc, hAcc, hAccHolds⟩ := hPref leaves.length (Nat.le_refl _)
  refine hMono (fun x hx => (hAcc x).mpr ?_) (fun _ h => h) hAccHolds
  obtain ⟨i, hi, hs⟩ := (hOrd.subjects_iff_getElem x).mp hx
  exact ⟨i, hi, hi, hs⟩

/-- `JoinRel` specialized to `List α` sets. -/
abbrev ListJoinRel {α : Type u} (SL AL SR AR Sout Aout : List α) : Prop :=
  MemJoinRel SL AL SR AR Sout Aout

/-- Exact list-level flat merge (`Sout = SL ++ SR`, `Aout = AL ++ AR.filter (· ∉ SL)`)
satisfies `ListJoinRel`. -/
theorem listJoinRel_of_exact_filter {α : Type u} [DecidableEq α]
    (SL AL SR AR : List α) :
    ListJoinRel SL AL SR AR (SL ++ SR) (AL ++ AR.filter (fun x => decide (x ∉ SL))) :=
  JoinRel.of_exact
    (fun _ => List.mem_append)
    (fun _ => by simp only [List.mem_append, List.mem_filter, decide_eq_true_eq])

/-- Binary in-order discharge for `List α` sets. -/
theorem inorder_discharge_of_listJoin {α : Type u} {β : Type v}
    {subj asm : β → List α} {leavesL leavesR : List β} {SL AL SR AR Sout Aout : List α}
    (hL : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leavesL (· ∈ SL) (· ∈ AL))
    (hR : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leavesR (· ∈ SR) (· ∈ AR))
    (hJoin : ListJoinRel SL AL SR AR Sout Aout) :
    InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      (leavesL ++ leavesR) (· ∈ Sout) (· ∈ Aout) :=
  inorder_discharge_of_memJoin hL hR hJoin

/-- Binary cut composition for `Holds : List α → List α → Prop`. -/
theorem cut_compose_of_listJoin {α : Type u}
    {Holds : List α → List α → Prop}
    (hMono : ∀ {S S' A A' : List α}, (∀ x, x ∈ S' → x ∈ S) → (∀ x, x ∈ A → x ∈ A') →
      Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR : List α}, (∀ x, x ∈ AR → x ∈ AL ∨ x ∈ SL) →
      Holds SL AL → Holds SR AR → Holds (SL ++ SR) AL)
    {SL AL SR AR Sout Aout : List α}
    (hJoin : ListJoinRel SL AL SR AR Sout Aout)
    (hL : Holds SL AL) (hR : Holds SR AR) :
    Holds Sout Aout :=
  cut_compose_of_memJoin (fun _ _ _ => List.mem_append) hMono hCut hJoin hL hR

/-- In-order fold composition for `Holds : List α → List α → Prop`. -/
theorem cut_compose_of_list_inorder {α : Type u} {β : Type v}
    {Holds : List α → List α → Prop}
    (hMono : ∀ {S S' A A' : List α}, (∀ x, x ∈ S' → x ∈ S) → (∀ x, x ∈ A → x ∈ A') →
      Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR : List α}, (∀ x, x ∈ AR → x ∈ AL ∨ x ∈ SL) →
      Holds SL AL → Holds SR AR → Holds (SL ++ SR) AL)
    (hEmpty : Holds [] [])
    {subj asm : β → List α} {leaves : List β} {rootS rootA : List α}
    (hOrd : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leaves (· ∈ rootS) (· ∈ rootA))
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS rootA :=
  cut_compose_of_mem_inorder (empty := []) (union := (· ++ ·)) (Holds := Holds)
    (fun _ => List.not_mem_nil) (fun _ _ _ => List.mem_append) hMono hCut hEmpty hOrd hLeaves

/-- Closed-root specialization of `cut_compose_of_list_inorder` (`rootA = []`). -/
theorem cut_compose_of_list_inorder_closed {α : Type u} {β : Type v}
    {Holds : List α → List α → Prop}
    (hMono : ∀ {S S' A A' : List α}, (∀ x, x ∈ S' → x ∈ S) → (∀ x, x ∈ A → x ∈ A') →
      Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR : List α}, (∀ x, x ∈ AR → x ∈ AL ∨ x ∈ SL) →
      Holds SL AL → Holds SR AR → Holds (SL ++ SR) AL)
    (hEmpty : Holds [] [])
    {subj asm : β → List α} {leaves : List β} {rootS : List α}
    (hOrd : InorderDischarged (fun lf x => x ∈ subj lf) (fun lf x => x ∈ asm lf)
      leaves (· ∈ rootS) (· ∈ ([] : List α)))
    (hLeaves : ∀ lf ∈ leaves, Holds (subj lf) (asm lf)) :
    Holds rootS [] :=
  cut_compose_of_list_inorder hMono hCut hEmpty hOrd hLeaves

/-! ## 5. Deterministic Leaf-Acyclic Soundness for `AggrDerivation` and `AggrDerivation19`

These theorems prove well-foundedness and soundness of closed `AggrDerivation` and
`AggrDerivation19` roots from leaf-local acyclicity alone (no global `WellFounded Dep` and no
oracle log). Their signatures match Section 2b of `Ix.Cert.Aggr.HashAcyclicity`, factored here
over `Ix.Aggr.Verification` alone so callers in `Ix.Cert.Aggr.EndToEnd` and
`IxCCAiur.Compression.*` do not transitively import `Ix.Cert.Aggr.IxVMAConditionalShardBridge`. -/

/-- Node-level acyclicity invariant carried across all 19 aggregation shapes:
at every `.checkEnv _ S A _ _ _` node, the dependency relation restricted to proved subjects
`S` whose targets are not left open in `A` is well-founded. -/
@[expose] def CheckEnvAcyclic {α β γ δ ε κ ι : Type} (sem : AggrSemantics α β γ δ ε κ ι) :
    AggrNodeStmt α β γ δ ε κ ι → Prop
  | .checkEnv _ S A _ _ _ => WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y)
  | _ => True

/-- Unidirectional discharge (`JoinRel`) preserves node-local well-foundedness of `Dep` on
`S` away from open assumptions `A`, with no global `WellFounded Dep` or disjointness hypothesis. -/
theorem wellFounded_of_unidirectional_join {α : Type u} {Dep : α → α → Prop}
    {SL AL SR AR Sout Aout : α → Prop}
    (hClL : ∀ x y, SL x → Dep x y → SL y ∨ AL y)
    (hClR : ∀ x y, SR x → Dep x y → SR y ∨ AR y)
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hWfL : WellFounded (fun y x => SL x ∧ SL y ∧ ¬ AL y ∧ Dep x y))
    (hWfR : WellFounded (fun y x => SR x ∧ SR y ∧ ¬ AR y ∧ Dep x y)) :
    WellFounded (fun y x => Sout x ∧ Sout y ∧ ¬ Aout y ∧ Dep x y) := by
  let Rout : α → α → Prop := fun y x => Sout x ∧ Sout y ∧ ¬ Aout y ∧ Dep x y
  have hAccL : ∀ x, SL x → Acc Rout x := by
    intro x
    induction x using hWfL.induction with
    | h x ih =>
      intro hxL
      refine Acc.intro x fun y hy => ?_
      obtain ⟨_, _, hNotAout, hDep⟩ := hy
      have hNotAL : ¬ AL y := fun hAL => hNotAout (hJoin.left_preserved y hAL)
      have hyL : SL y := (hClL x y hxL hDep).elim id (fun hAL => absurd hAL hNotAL)
      exact ih y ⟨hxL, hyL, hNotAL, hDep⟩ hyL
  have hAccR : ∀ x, SR x → Acc Rout x := by
    intro x
    induction x using hWfR.induction with
    | h x ih =>
      intro hxR
      refine Acc.intro x fun y hy => ?_
      obtain ⟨_, _, hNotAout, hDep⟩ := hy
      by_cases hAR : AR y
      · exact hAccL y (hJoin.discharge_right y hAR hNotAout)
      · have hyR : SR y := (hClR x y hxR hDep).elim id (fun h => absurd h hAR)
        exact ih y ⟨hxR, hyR, hAR, hDep⟩ hyR
  refine WellFounded.intro fun x => Acc.intro x fun y hy => ?_
  rcases (hJoin.subjects_iff y).mp hy.2.1 with hyL | hyR
  · exact hAccL y hyL
  · exact hAccR y hyR

/-- Closed subject union (`AL = AR = Aout = ∅`) preserves node-local well-foundedness of `Dep`. -/
theorem wellFounded_of_closed_union {α : Type u} {Dep : α → α → Prop}
    {SL SR Sout : α → Prop}
    (hClL : ∀ x y, SL x → Dep x y → SL y ∨ False)
    (hClR : ∀ x y, SR x → Dep x y → SR y ∨ False)
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hWfL : WellFounded (fun y x => SL x ∧ SL y ∧ ¬ False ∧ Dep x y))
    (hWfR : WellFounded (fun y x => SR x ∧ SR y ∧ ¬ False ∧ Dep x y)) :
    WellFounded (fun y x => Sout x ∧ Sout y ∧ ¬ False ∧ Dep x y) :=
  wellFounded_of_unidirectional_join hClL hClR (JoinRel.of_closed_union hSubj) hWfL hWfR

/-- Leaf-local acyclicity yields node-local well-foundedness for every `AggrDerivation`. -/
theorem aggrDerivation_wellFounded_of_leafAcyclic {α : Type u}
    {Checked : α → Prop} {Dep : α → α → Prop}
    (hLeafWf : ∀ S A, LeafValid Checked Dep S A →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ Dep x y))
    {S A : α → Prop} (hDeriv : AggrDerivation Checked Dep S A) :
    WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ Dep x y) := by
  induction hDeriv with
  | leaf hLeaf => exact hLeafWf _ _ hLeaf
  | wrap _ ih => exact ih
  | join hL hR hJoin ihL ihR =>
    exact wellFounded_of_unidirectional_join
      (aggrDerivation_closed_union hL)
      (aggrDerivation_closed_union hR)
      hJoin ihL ihR

/-- Deterministic `AggrDerivation` soundness from leaf-local acyclicity (no global
`WellFounded Dep`). -/
theorem aggrDerivation_sound_of_leafAcyclic {α : Type u}
    {Checked Valid : α → Prop} {Dep : α → α → Prop} {S A : α → Prop}
    (hLeafWf : ∀ S₀ A₀, LeafValid Checked Dep S₀ A₀ →
      WellFounded (fun y x => S₀ x ∧ S₀ y ∧ ¬ A₀ y ∧ Dep x y))
    (hStep : ∀ x, Checked x → (∀ y, Dep x y → Valid y) → Valid x)
    (hDeriv : AggrDerivation Checked Dep S A)
    (hEmpty : ∀ x, ¬ A x) :
    ∀ x, S x → Valid x := by
  have hWf := aggrDerivation_wellFounded_of_leafAcyclic hLeafWf hDeriv
  have hClosed := aggrDerivation_unconditional_closed hDeriv hEmpty
  have hChecked := aggrDerivation_subject_checked hDeriv
  intro x
  induction x using hWf.induction with
  | h x ih =>
    intro hx
    exact hStep x (hChecked x hx) fun y hDep =>
      let hy := hClosed x y hx hDep
      ih y ⟨hx, hy, hEmpty y, hDep⟩ hy

/-- Deterministic DAG acyclicity by structural induction on `AggrDerivation19`:
given leaf-local acyclicity for individual leaves (`hLeafWf`) and range-root batches
(`hBatchWf`), every derived node satisfies `CheckEnvAcyclic`. -/
theorem aggrDerivation19_wellFounded_of_leafAcyclic
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    {stmt : AggrNodeStmt α β γ δ ε κ ι}
    (hDeriv : AggrDerivation19 sem batchClaim stmt) :
    CheckEnvAcyclic sem stmt := by
  induction hDeriv with
  | leaf hLeaf => exact hLeafWf _ _ _ _ _ hLeaf
  | bindingLeaf _ => trivial
  | evalDischargerLeaf _ => trivial
  | wrap _ ih => exact ih
  | pairFlat _ hL hR hJoin _ ihL ihR =>
    exact wellFounded_of_unidirectional_join
      (aggrDerivation19_invariant hL).2.1
      (aggrDerivation19_invariant hR).2.1
      hJoin ihL ihR
  | pairStructural _ hL hR hJoin _ ihL ihR =>
    exact wellFounded_of_unidirectional_join
      (aggrDerivation19_invariant hL).2.1
      (aggrDerivation19_invariant hR).2.1
      hJoin.toJoinRel ihL ihR
  | rangeLeaf _ => trivial
  | rangeJoin _ _ _ _ => trivial
  | rangeRoot _ _ _ hClaim _ => exact hBatchWf _ _ _ _ _ _ hClaim
  | dischargeBinding _ _ ihC _ => exact ihC
  | crossBinding hL hR _ _ _ _ hSubj _ ihL ihR =>
    exact wellFounded_of_closed_union
      (aggrDerivation19_invariant hL).2.1
      (aggrDerivation19_invariant hR).2.1
      hSubj ihL ihR
  | catalogJoin _ _ _ _ _ _ _ => trivial
  | dynamicLink _ => trivial
  | dischargeEvalStep _ _ _ _ _ ihC _ => exact ihC
  | dischargeEvalAll _ _ _ _ _ ihC _ => exact ihC
  | dischargeEvalViaDynamicLink _ _ _ _ _ _ ihC _ => exact ihC

/-- Deterministic 19-shape unlinked `CheckEnv` soundness from leaf-local acyclicity:
for any closed, unlinked, binding-discharged `CheckEnv` root (`validator ∈ {3, 5}`, `A = ∅`,
`EvalA = ∅`, `Linked = ∅`) derived by `AggrDerivation19`, every subject `x ∈ S` satisfies
`Valid mode.bindingOf Ax x`, assuming only leaf-local acyclicity (`hLeafWf`, `hBatchWf`) and
`hStep` — with no global `WellFounded sem.Dep` hypothesis. -/
theorem aggrDerivation19_checkEnv_sound_deterministic
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode δ} {S : α → Prop} {Ax : β → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    ∀ x, S x → Valid mode.bindingOf Ax x := by
  have hWf : WellFounded (fun y x => S x ∧ S y ∧ ¬ False ∧ sem.Dep x y) :=
    aggrDerivation19_wellFounded_of_leafAcyclic hLeafWf hBatchWf hDeriv
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  have hCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.bindingCond] at hDis ⊢
  have hChecked := hChk hCond
  have hClosed : ∀ x y, S x → sem.Dep x y → S y := fun x y hx hDep =>
    (hCl x y hx hDep).elim id False.elim
  intro x
  induction x using hWf.induction with
  | h x ih =>
    intro hx
    exact hStep _ _ x (hChecked x hx) fun y hDep =>
      ih y ⟨hx, hClosed x y hx hDep, not_false, hDep⟩ (hClosed x y hx hDep)

/-- Deterministic 19-shape linked `CheckEnv` soundness from leaf-local acyclicity:
for any closed Mode-3a validator `12` (`linked b`) root with `A = ∅`, `EvalA = ∅`, and
explicit `Linked` accumulator, every subject `x ∈ S` satisfies `Valid b Ax Linked x`,
assuming only leaf-local acyclicity (`hLeafWf`, `hBatchWf`) and `hStep`. -/
theorem aggrDerivation19_linked_checkEnv_sound_deterministic
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → (ι → Prop) → α → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : δ} {S : α → Prop} {Ax : β → Prop} {Linked : ι → Prop}
    (hDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x := by
  have hWf : WellFounded (fun y x => S x ∧ S y ∧ ¬ False ∧ sem.Dep x y) :=
    aggrDerivation19_wellFounded_of_leafAcyclic hLeafWf hBatchWf hDeriv
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  have hChecked := hChk trivial
  have hClosed : ∀ x y, S x → sem.Dep x y → S y := fun x y hx hDep =>
    (hCl x y hx hDep).elim id False.elim
  intro x
  induction x using hWf.induction with
  | h x ih =>
    intro hx
    exact hStep _ _ _ x (hChecked x hx) fun y hDep =>
      ih y ⟨hx, hClosed x y hx hDep, not_false, hDep⟩ (hClosed x y hx hDep)

end Aggr
end

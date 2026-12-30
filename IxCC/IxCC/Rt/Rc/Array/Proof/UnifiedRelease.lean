import IxCC.Rt.Rc.Array.Proof.UnifiedReleaseFrame
import IxCC.Rt.Rc.Array.Proof.UnifiedHeap
import IxCC.Rt.Rc.Array.Proof.DecArr
import IxCC.Own.Rc.Reuse

/-! # Complete Soundness of `Gen.decArr` Over the Unified Counted Heap

Proves that `IxCC.Rt.Rc.Gen.decArr` implements `Own.Rc.dropAll` completely and
soundly over any `UnifiedAllocatorReady` heap containing arbitrary nested
combinations of ordinary constructor cells (`scan ≤ 254`) and boxed array cells
(`scan = 255 = arrayScan`).

Highlights:
* `dropAll_sameRefs`: `Own.Rc.dropAll` is invariant under multiset-equivalent
  (`refsIn`-equal) pending worklists under `Balance`, bridging `decArr`'s
  backwards array scan (`fields.length - 1` down to `0`) directly to
  `Own.Rc.dropAll`.
* `decArr_release_unified` / `decArr_returns_unified`: running `Gen.decArr` on
  any value `v` with `valueWord addresses v = some w` and
  `Balance H (holdRoots external [v]) []` terminates cleanly in `Sem.Star`,
  producing the exact `Own.Rc.dropAll H [v] = some H'`, preserving
  `UnifiedAllocatorReady`, and satisfying `Gen.ProtectedFrame`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell setCell_cell dropAll releaseOne
  mass mass_free_lt mass_dec_lt balance_free balance_shared refsIn_append
  releaseOne_balance edgeCount edgeCount_free)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes classWords_pos)
open IxCC.Rt.Rc.Gen (decArr arrayScan ProtectedFrame protected_write)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind FreeChain freeHeadAddress
  storeCount countAddress storeCount_frame recycleParent recycled_head cell_offset4)
open IxCC.X86 (Memory Width)

/-! ## Part A: Order-independence of `Own.Rc.dropAll` under `Balance` -/

private theorem setCell_comm {H : Heap nc} {l₁ l₂ : Nat} (hne : l₁ ≠ l₂) (c₁ c₂ : Cell) :
    setCell (setCell H l₁ c₁) l₂ c₂ = setCell (setCell H l₂ c₂) l₁ c₁ := by
  cases H with
  | mk cells =>
    simp only [setCell, Heap.mk.injEq, Array.set!_eq_setIfInBounds]
    by_cases h1 : l₁ < cells.size
    · by_cases h2 : l₂ < cells.size
      · apply Array.ext
        · simp
        · intro i hi₁ hi₂
          simp only [Array.setIfInBounds, h1, h2, Array.size_set, ↓reduceDIte, Array.getElem_set]
          by_cases he1 : l₁ = i
          · subst he1; simp [hne.symm]
          · by_cases he2 : l₂ = i
            · subst he2; simp [he1]
            · simp [he1, he2]
      · simp [Array.setIfInBounds, h1, h2]
    · by_cases h2 : l₂ < cells.size <;> simp [Array.setIfInBounds, h1, h2]

private theorem exists_remove_loc {l : Nat} : ∀ {ps : List RVal}, 0 < refsIn l ps →
    ∃ ps', ps'.length + 1 = ps.length ∧ ∀ k, refsIn k ps = refsIn k (.loc l :: ps')
  | [], h => by simp [refsIn] at h
  | v :: ps, h => by
    by_cases hv : v = .loc l
    · subst hv
      exact ⟨ps, rfl, fun _ => rfl⟩
    · have hpos : 0 < refsIn l ps := by simp [refsIn, hv] at h; exact h
      obtain ⟨ps', hlen, hrefs⟩ := exists_remove_loc hpos
      refine ⟨v :: ps', by simp [hlen], fun k => ?_⟩
      have hk := hrefs k
      simp only [refsIn] at hk ⊢
      omega

private theorem refsIn_nonloc {v : RVal} (h : ∀ l, v ≠ .loc l) (k : Nat) (ps : List RVal) :
    refsIn k (v :: ps) = refsIn k ps := by
  simp [refsIn, h k]

private theorem releaseOne_nonloc {H : Heap nc} {v : RVal} (h : ∀ l, v ≠ .loc l) (ps : List RVal) :
    releaseOne H v ps = some (H, ps) := by
  cases v with
  | loc l => exact absurd rfl (h l)
  | lit _ | ctor0 _ | erased => rfl

private theorem balance_sameRefs {H : Heap nc} {ext : Nat → Nat} {ps₁ ps₂ : List RVal}
    (hb : Balance H ext ps₁) (hs : ∀ k, refsIn k ps₁ = refsIn k ps₂) : Balance H ext ps₂ :=
  fun k => by rw [← hs k]; exact hb k

private theorem dropAll_sameRefs_aux : ∀ (m n : Nat) (H : Heap nc) (ext : Nat → Nat)
    (ps₁ ps₂ : List RVal),
    mass H ≤ m → ps₁.length + ps₂.length ≤ n →
    Balance H ext ps₁ → (∀ k, refsIn k ps₁ = refsIn k ps₂) →
    dropAll H ps₁ = dropAll H ps₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro H ext ps₁ ps₂ hm hn hb hs
      cases ps₁ with
      | nil =>
        cases ps₂ with
        | nil => rfl
        | cons w r₂ =>
          have hwn : ∀ l, w ≠ RVal.loc l := fun l heq => by
            have := hs l; rw [heq] at this; simp [refsIn] at this; omega
          have hstep2 : dropAll H (w :: r₂) = dropAll H r₂ := by
            rw [dropAll, releaseOne_nonloc hwn]
          rw [hstep2]
          have hs' : ∀ k, refsIn k [] = refsIn k r₂ := fun k => by
            rw [hs k, refsIn_nonloc hwn]
          exact ihn (0 + r₂.length) (by simp at hn; omega) H ext [] r₂ hm (by simp) hb hs'
      | cons v r₁ =>
        by_cases hvloc : ∃ l₁, v = .loc l₁
        · obtain ⟨l₁, rfl⟩ := hvloc
          cases ps₂ with
          | nil =>
            exfalso
            have := hs l₁; simp [refsIn] at this
          | cons w r₂ =>
            by_cases hwloc : ∃ l₂, w = .loc l₂
            · obtain ⟨l₂, rfl⟩ := hwloc
              have hdy₁ : 0 < dynCount H l₁ := by
                have := hb l₁; simp [refsIn] at this; omega
              have hdy₂ : 0 < dynCount H l₂ := by
                have := (balance_sameRefs hb hs) l₂; simp [refsIn] at this; omega
              cases hc₁ : H.cell? l₁ with
              | none => simp [dynCount, hc₁] at hdy₁
              | some c₁ =>
                cases c₁ with
                | dead => simp [dynCount, hc₁] at hdy₁
                | live rc₁ m₁ b₁ =>
                  cases m₁ with
                  | static => simp [dynCount, hc₁] at hdy₁
                  | dyn =>
                    cases rc₁ with
                    | zero => simp [dynCount, hc₁] at hdy₁
                    | succ rc₁ =>
                      by_cases heq : l₁ = l₂
                      · subst heq
                        have hs' : ∀ k, refsIn k r₁ = refsIn k r₂ := fun k => by
                          have := hs k; simp [refsIn] at this; omega
                        cases rc₁ with
                        | zero =>
                          have hr1 : releaseOne H (.loc l₁) r₁ = some (setCell H l₁ .dead, b₁.fields ++ r₁) := by
                            simp [releaseOne, hc₁]
                          have hr2 : releaseOne H (.loc l₁) r₂ = some (setCell H l₁ .dead, b₁.fields ++ r₂) := by
                            simp [releaseOne, hc₁]
                          rw [dropAll, hr1]
                          conv => rhs; rw [dropAll, hr2]
                          dsimp only
                          exact ihm (mass (setCell H l₁ .dead)) (Nat.lt_of_lt_of_le (mass_free_lt hc₁) hm)
                            ((b₁.fields ++ r₁).length + (b₁.fields ++ r₂).length) _ ext _ _
                            (Nat.le_refl _) (Nat.le_refl _) (balance_free hc₁ hb)
                            (fun k => by simp [refsIn_append, hs' k])
                        | succ rc₁ =>
                          have hr1 : releaseOne H (.loc l₁) r₁ = some (setCell H l₁ (.live (rc₁ + 1) .dyn b₁), r₁) := by
                            simp [releaseOne, hc₁]
                          have hr2 : releaseOne H (.loc l₁) r₂ = some (setCell H l₁ (.live (rc₁ + 1) .dyn b₁), r₂) := by
                            simp [releaseOne, hc₁]
                          rw [dropAll, hr1]
                          conv => rhs; rw [dropAll, hr2]
                          dsimp only
                          exact ihm (mass (setCell H l₁ (.live (rc₁ + 1) .dyn b₁)))
                            (Nat.lt_of_lt_of_le (mass_dec_lt hc₁) hm)
                            (r₁.length + r₂.length) _ ext _ _
                            (Nat.le_refl _) (Nat.le_refl _) (balance_shared hc₁ hb) hs'
                      · have hr₁pos : 0 < refsIn l₂ r₁ := by
                          have := hs l₂
                          have hne' : RVal.loc l₁ ≠ RVal.loc l₂ := fun e => by cases e; exact heq rfl
                          simp [refsIn, hne'] at this; omega
                        have hr₂pos : 0 < refsIn l₁ r₂ := by
                          have := hs l₁
                          have hne' : RVal.loc l₂ ≠ RVal.loc l₁ := fun e => by cases e; exact heq rfl
                          simp [refsIn, hne'] at this; omega
                        obtain ⟨r₁', _, hr₁'⟩ := exists_remove_loc hr₁pos
                        obtain ⟨r₂', _, hr₂'⟩ := exists_remove_loc hr₂pos
                        have hr12 : ∀ k, refsIn k r₁' = refsIn k r₂' := fun k => by
                          have h0 := hs k; have h1 := hr₁' k; have h2 := hr₂' k
                          simp [refsIn] at h0 h1 h2; omega
                        cases hc₂ : H.cell? l₂ with
                        | none => simp [dynCount, hc₂] at hdy₂
                        | some c₂ =>
                          cases c₂ with
                          | dead => simp [dynCount, hc₂] at hdy₂
                          | live rc₂ m₂ b₂ =>
                            cases m₂ with
                            | static => simp [dynCount, hc₂] at hdy₂
                            | dyn =>
                              cases rc₂ with
                              | zero => simp [dynCount, hc₂] at hdy₂
                              | succ rc₂ =>
                                have hl₁ : l₁ < H.size := (Array.getElem?_eq_some_iff.mp hc₁).1
                                have hl₂ : l₂ < H.size := (Array.getElem?_eq_some_iff.mp hc₂).1
                                have hb₂ := balance_sameRefs hb hs
                                obtain ⟨H₁, q₁, hst₁, hb₁, hlt₁, hq₁, hc₂_in_H₁⟩ :
                                    ∃ H₁ q₁, releaseOne H (.loc l₁) r₁ = some (H₁, q₁) ∧
                                      Balance H₁ ext q₁ ∧ mass H₁ < mass H ∧
                                      (∀ k, refsIn k q₁ = refsIn k (.loc l₂ :: (if rc₁ = 0 then b₁.fields else []) ++ r₁')) ∧
                                      H₁.cell? l₂ = some (.live (rc₂ + 1) .dyn b₂) := by
                                  cases rc₁ with
                                  | zero =>
                                    refine ⟨setCell H l₁ .dead, b₁.fields ++ r₁,
                                      by simp [releaseOne, hc₁], balance_free hc₁ hb, mass_free_lt hc₁,
                                      fun k => by
                                        have := hr₁' k
                                        simp only [↓reduceIte, refsIn_append, refsIn] at this ⊢; omega,
                                      by simp [setCell_cell H l₁ .dead hl₁ l₂, heq, hc₂]⟩
                                  | succ rc₁ =>
                                    refine ⟨setCell H l₁ (.live (rc₁ + 1) .dyn b₁), r₁,
                                      by simp [releaseOne, hc₁], balance_shared hc₁ hb, mass_dec_lt hc₁,
                                      fun k => by
                                        have := hr₁' k
                                        simp only [Nat.succ_ne_zero, ↓reduceIte, List.cons_append,
                                          List.nil_append] at this ⊢; exact this,
                                      by simp [setCell_cell H l₁ _ hl₁ l₂, heq, hc₂]⟩
                                obtain ⟨H₂, q₂, hst₂, hb₂', hlt₂, hq₂, hc₁_in_H₂⟩ :
                                    ∃ H₂ q₂, releaseOne H (.loc l₂) r₂ = some (H₂, q₂) ∧
                                      Balance H₂ ext q₂ ∧ mass H₂ < mass H ∧
                                      (∀ k, refsIn k q₂ = refsIn k (.loc l₁ :: (if rc₂ = 0 then b₂.fields else []) ++ r₂')) ∧
                                      H₂.cell? l₁ = some (.live (rc₁ + 1) .dyn b₁) := by
                                  cases rc₂ with
                                  | zero =>
                                    refine ⟨setCell H l₂ .dead, b₂.fields ++ r₂,
                                      by simp [releaseOne, hc₂], balance_free hc₂ hb₂, mass_free_lt hc₂,
                                      fun k => by
                                        have := hr₂' k
                                        simp only [↓reduceIte, refsIn_append, refsIn] at this ⊢; omega,
                                      by simp [setCell_cell H l₂ .dead hl₂ l₁, Ne.symm heq, hc₁]⟩
                                  | succ rc₂ =>
                                    refine ⟨setCell H l₂ (.live (rc₂ + 1) .dyn b₂), r₂,
                                      by simp [releaseOne, hc₂], balance_shared hc₂ hb₂, mass_dec_lt hc₂,
                                      fun k => by
                                        have := hr₂' k
                                        simp only [Nat.succ_ne_zero, ↓reduceIte, List.cons_append,
                                          List.nil_append] at this ⊢; exact this,
                                      by simp [setCell_cell H l₂ _ hl₂ l₁, Ne.symm heq, hc₁]⟩
                                rw [dropAll, hst₁]
                                conv => rhs; rw [dropAll, hst₂]
                                dsimp only
                                let mid₁ := (if rc₁ = 0 then b₁.fields else []) ++ r₁'
                                let mid₂ := (if rc₂ = 0 then b₂.fields else []) ++ r₂'
                                rw [ihm (mass H₁) (Nat.lt_of_lt_of_le hlt₁ hm)
                                  (q₁.length + (.loc l₂ :: mid₁).length) H₁ ext q₁ (.loc l₂ :: mid₁)
                                  (Nat.le_refl _) (Nat.le_refl _) hb₁ hq₁]
                                rw [ihm (mass H₂) (Nat.lt_of_lt_of_le hlt₂ hm)
                                  (q₂.length + (.loc l₁ :: mid₂).length) H₂ ext q₂ (.loc l₁ :: mid₂)
                                  (Nat.le_refl _) (Nat.le_refl _) hb₂' hq₂]
                                have hbm₁ := balance_sameRefs hb₁ hq₁
                                have hbm₂ := balance_sameRefs hb₂' hq₂
                                have hH₁eq : H₁ = setCell H l₁ (if rc₁ = 0 then .dead else .live rc₁ .dyn b₁) := by
                                  cases rc₁ <;> simp [releaseOne, hc₁] at hst₁ <;> exact hst₁.1.symm
                                have hH₂eq : H₂ = setCell H l₂ (if rc₂ = 0 then .dead else .live rc₂ .dyn b₂) := by
                                  cases rc₂ <;> simp [releaseOne, hc₂] at hst₂ <;> exact hst₂.1.symm
                                have hcomm :
                                    setCell H₁ l₂ (if rc₂ = 0 then .dead else .live rc₂ .dyn b₂) =
                                    setCell H₂ l₁ (if rc₁ = 0 then .dead else .live rc₁ .dyn b₁) := by
                                  rw [hH₁eq, hH₂eq]; exact setCell_comm heq _ _
                                cases rc₂ with
                                | zero =>
                                  cases rc₁ with
                                  | zero =>
                                    have hst₁' : releaseOne H₁ (.loc l₂) mid₁ = some (setCell H₁ l₂ .dead, b₂.fields ++ mid₁) := by
                                      simp [releaseOne, hc₂_in_H₁]
                                    have hst₂' : releaseOne H₂ (.loc l₁) mid₂ = some (setCell H₂ l₁ .dead, b₁.fields ++ mid₂) := by
                                      simp [releaseOne, hc₁_in_H₂]
                                    rw [dropAll, hst₁']
                                    conv => rhs; rw [dropAll, hst₂']
                                    dsimp only
                                    simp only [↓reduceIte] at hcomm
                                    rw [hcomm]
                                    exact ihm _ (Nat.lt_of_lt_of_le (Nat.lt_trans (mass_free_lt hc₁_in_H₂) hlt₂) hm)
                                      _ _ ext _ _ (Nat.le_refl _) (Nat.le_refl _)
                                      (hcomm ▸ balance_free hc₂_in_H₁ hbm₁)
                                      (fun k => by simp [mid₁, mid₂, refsIn_append, hr12 k]; omega)
                                  | succ rc₁ =>
                                    have hst₁' : releaseOne H₁ (.loc l₂) mid₁ = some (setCell H₁ l₂ .dead, b₂.fields ++ mid₁) := by
                                      simp [releaseOne, hc₂_in_H₁]
                                    have hst₂' : releaseOne H₂ (.loc l₁) mid₂ = some (setCell H₂ l₁ (.live (rc₁ + 1) .dyn b₁), mid₂) := by
                                      simp [releaseOne, hc₁_in_H₂]
                                    rw [dropAll, hst₁']
                                    conv => rhs; rw [dropAll, hst₂']
                                    dsimp only
                                    simp only [↓reduceIte, Nat.succ_ne_zero] at hcomm
                                    rw [hcomm]
                                    exact ihm _ (Nat.lt_of_lt_of_le (Nat.lt_trans (mass_dec_lt hc₁_in_H₂) hlt₂) hm)
                                      _ _ ext _ _ (Nat.le_refl _) (Nat.le_refl _)
                                      (hcomm ▸ balance_free hc₂_in_H₁ hbm₁)
                                      (fun k => by simp [mid₁, mid₂, refsIn_append, hr12 k])
                                | succ rc₂ =>
                                  cases rc₁ with
                                  | zero =>
                                    have hst₁' : releaseOne H₁ (.loc l₂) mid₁ = some (setCell H₁ l₂ (.live (rc₂ + 1) .dyn b₂), mid₁) := by
                                      simp [releaseOne, hc₂_in_H₁]
                                    have hst₂' : releaseOne H₂ (.loc l₁) mid₂ = some (setCell H₂ l₁ .dead, b₁.fields ++ mid₂) := by
                                      simp [releaseOne, hc₁_in_H₂]
                                    rw [dropAll, hst₁']
                                    conv => rhs; rw [dropAll, hst₂']
                                    dsimp only
                                    simp only [↓reduceIte, Nat.succ_ne_zero] at hcomm
                                    rw [hcomm]
                                    exact ihm _ (Nat.lt_of_lt_of_le (Nat.lt_trans (mass_free_lt hc₁_in_H₂) hlt₂) hm)
                                      _ _ ext _ _ (Nat.le_refl _) (Nat.le_refl _)
                                      (hcomm ▸ balance_shared hc₂_in_H₁ hbm₁)
                                      (fun k => by simp [mid₁, mid₂, refsIn_append, hr12 k])
                                  | succ rc₁ =>
                                    have hst₁' : releaseOne H₁ (.loc l₂) mid₁ = some (setCell H₁ l₂ (.live (rc₂ + 1) .dyn b₂), mid₁) := by
                                      simp [releaseOne, hc₂_in_H₁]
                                    have hst₂' : releaseOne H₂ (.loc l₁) mid₂ = some (setCell H₂ l₁ (.live (rc₁ + 1) .dyn b₁), mid₂) := by
                                      simp [releaseOne, hc₁_in_H₂]
                                    rw [dropAll, hst₁']
                                    conv => rhs; rw [dropAll, hst₂']
                                    dsimp only
                                    simp only [Nat.succ_ne_zero, ↓reduceIte] at hcomm
                                    rw [hcomm]
                                    exact ihm _ (Nat.lt_of_lt_of_le (Nat.lt_trans (mass_dec_lt hc₁_in_H₂) hlt₂) hm)
                                      _ _ ext _ _ (Nat.le_refl _) (Nat.le_refl _)
                                      (hcomm ▸ balance_shared hc₂_in_H₁ hbm₁)
                                      (fun k => by simp [mid₁, mid₂, hr12 k])
            · have hwn : ∀ l, w ≠ RVal.loc l := fun l he => hwloc ⟨l, he⟩
              have hstep2 : dropAll H (w :: r₂) = dropAll H r₂ := by
                rw [dropAll, releaseOne_nonloc hwn]
              rw [hstep2]
              have hs' : ∀ k, refsIn k (.loc l₁ :: r₁) = refsIn k r₂ := fun k => by
                have := hs k; rwa [refsIn_nonloc hwn] at this
              exact ihn ((RVal.loc l₁ :: r₁).length + r₂.length) (by simp at hn ⊢; omega)
                H ext (.loc l₁ :: r₁) r₂ hm (by omega) hb hs'
        · have hvn : ∀ l, v ≠ RVal.loc l := fun l he => hvloc ⟨l, he⟩
          rw [dropAll, releaseOne_nonloc hvn]
          have hb' : Balance H ext r₁ := fun k => by
            have := hb k; rwa [refsIn_nonloc hvn] at this
          have hs' : ∀ k, refsIn k r₁ = refsIn k ps₂ := fun k => by
            have := hs k; rwa [refsIn_nonloc hvn] at this
          exact ihn (r₁.length + ps₂.length) (by simp at hn; omega) H ext r₁ ps₂ hm (by omega) hb' hs'

/-- `Own.Rc.dropAll` depends only on the location-reference multiset (`refsIn`) of
its balanced pending worklist. -/
theorem dropAll_sameRefs {H : Heap nc} {ext : Nat → Nat} {ps₁ ps₂ : List RVal}
    (hb : Balance H ext ps₁) (hs : ∀ k, refsIn k ps₁ = refsIn k ps₂) :
    dropAll H ps₁ = dropAll H ps₂ :=
  dropAll_sameRefs_aux (mass H) (ps₁.length + ps₂.length) H ext ps₁ ps₂
    (Nat.le_refl _) (Nat.le_refl _) hb hs

/-! ## Part B: Slot-update and heap-free helpers -/

private def setSlotKind (slots : List Slot) (idx : Nat) (s : Slot) (k : SlotKind) : List Slot :=
  slots.set idx { s with kind := k }

private theorem setSlotKind_kept {slots : List Slot} {idx : Nat} {s : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s) (hs : s.kind = .reserved → False) :
    ReservedKept slots (setSlotKind slots idx s k) :=
  ReservedKept.set hidx hs _

private theorem setSlotKind_valid {slots : List Slot} {idx : Nat} {s : Slot} {k : SlotKind}
    {P : Slot → Prop}
    (hidx : slots[idx]? = some s)
    (hP : ∀ x ∈ slots, P x)
    (hkeep : P { s with kind := k }) :
    ∀ x ∈ setSlotKind slots idx s k, P x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < slots.length := by simpa [setSlotKind] using hj
  by_cases hji : j = idx
  · subst hji; simpa [setSlotKind] using hkeep
  · simp only [setSlotKind, List.getElem_set_ne (Ne.symm hji)]
    exact hP _ (List.getElem_mem hj')

private theorem setSlotKind_disjoint {slots : List Slot} {idx : Nat} {s : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s)
    (hdisj : ∀ (i j : Nat) (si sj : Slot),
      slots[i]? = some si → slots[j]? = some sj → i ≠ j →
      si.address.toNat + classBytes si.cls ≤ sj.address.toNat ∨
        sj.address.toNat + classBytes sj.cls ≤ si.address.toNat) :
    ∀ (i j : Nat) (si sj : Slot),
      (setSlotKind slots idx s k)[i]? = some si →
      (setSlotKind slots idx s k)[j]? = some sj → i ≠ j →
      si.address.toNat + classBytes si.cls ≤ sj.address.toNat ∨
        sj.address.toNat + classBytes sj.cls ≤ si.address.toNat := by
  intro i j si sj hi hj hij
  have hlen : idx < slots.length := (List.getElem?_eq_some_iff.mp hidx).1
  have h1 : ∃ si', slots[i]? = some si' ∧ si'.address = si.address ∧ si'.cls = si.cls := by
    by_cases h1i : i = idx
    · subst h1i; rw [setSlotKind, List.getElem?_set_self hlen] at hi; cases hi
      exact ⟨s, hidx, rfl, rfl⟩
    · rw [setSlotKind, List.getElem?_set_ne (Ne.symm h1i)] at hi
      exact ⟨si, hi, rfl, rfl⟩
  have h2 : ∃ sj', slots[j]? = some sj' ∧ sj'.address = sj.address ∧ sj'.cls = sj.cls := by
    by_cases h2j : j = idx
    · subst h2j; rw [setSlotKind, List.getElem?_set_self hlen] at hj; cases hj
      exact ⟨s, hidx, rfl, rfl⟩
    · rw [setSlotKind, List.getElem?_set_ne (Ne.symm h2j)] at hj
      exact ⟨sj, hj, rfl, rfl⟩
  obtain ⟨si', hsi', ha₁, hc₁⟩ := h1
  obtain ⟨sj', hsj', ha₂, hc₂⟩ := h2
  rw [← ha₁, ← hc₁, ← ha₂, ← hc₂]
  exact hdisj i j si' sj' hsi' hsj' hij

private theorem setSlotKind_accounted {slots : List Slot} {idx : Nat} {s : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s) {base bump : Word}
    (hacc : ∀ n, base.toNat ≤ n → n < bump.toNat →
      ∃ slot ∈ slots, slot.address.toNat ≤ n ∧ n < slot.address.toNat + classBytes slot.cls) :
    ∀ n, base.toNat ≤ n → n < bump.toNat →
      ∃ slot ∈ setSlotKind slots idx s k,
        slot.address.toNat ≤ n ∧ n < slot.address.toNat + classBytes slot.cls := by
  intro n h1 h2
  obtain ⟨slot, hmem, ha1, ha2⟩ := hacc n h1 h2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  by_cases hji : j = idx
  · subst hji
    have hs : slots[j] = s := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hidx)
    rw [hs] at ha1 ha2
    refine ⟨{ s with kind := k }, ?_, ha1, ha2⟩
    have hlt : j < (setSlotKind slots j s k).length := by simp [setSlotKind, hj]
    have : (setSlotKind slots j s k)[j]'hlt = { s with kind := k } := by simp [setSlotKind]
    rw [← this]; exact List.getElem_mem hlt
  · refine ⟨slots[j], ?_, ha1, ha2⟩
    have hlt : j < (setSlotKind slots idx s k).length := by simp [setSlotKind, hj]
    have : (setSlotKind slots idx s k)[j]'hlt = slots[j] := by
      simp [setSlotKind, List.getElem_set_ne (Ne.symm hji)]
    rw [← this]; exact List.getElem_mem hlt

private theorem setSlotKind_mem_other {slots : List Slot} {idx : Nat} {s x : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s) (hx : x ∈ slots) (hne : x ≠ s) :
    x ∈ setSlotKind slots idx s k := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hji : j ≠ idx := fun e => by
    subst e
    have : slots[j] = s := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hidx)
    exact hne this
  have hlt : j < (setSlotKind slots idx s k).length := by simp [setSlotKind, hj]
  have : (setSlotKind slots idx s k)[j]'hlt = slots[j] := by
    simp [setSlotKind, List.getElem_set_ne (Ne.symm hji)]
  rw [← this]; exact List.getElem_mem hlt

private theorem setSlotKind_mem_self {slots : List Slot} {idx : Nat} {s : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s) :
    { s with kind := k } ∈ setSlotKind slots idx s k := by
  have hlt : idx < (setSlotKind slots idx s k).length := by
    simp [setSlotKind, (List.getElem?_eq_some_iff.mp hidx).1]
  have : (setSlotKind slots idx s k)[idx]'hlt = { s with kind := k } := by simp [setSlotKind]
  rw [← this]; exact List.getElem_mem hlt

private theorem setSlotKind_mem_cases
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {idx : Nat} {s x : Slot} {k : SlotKind}
    (hidx : slots[idx]? = some s) (hx : x ∈ setSlotKind slots idx s k) :
    x = { s with kind := k } ∨ (x ∈ slots ∧ x.address ≠ s.address) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < slots.length := by simpa [setSlotKind] using hj
  by_cases hji : j = idx
  · subst hji; left; simp [setSlotKind]
  · right
    simp only [setSlotKind, List.getElem_set_ne (Ne.symm hji)]
    refine ⟨List.getElem_mem hj',
      fun ha => hji (h.slots_eq_of_address (List.getElem?_eq_getElem hj') hidx ha)⟩

private theorem fields_live_of_free {heap : Heap nc} {external : Nat → Nat} {pending : List RVal}
    {l : Nat} {body : Body}
    (hc : heap.cell? l = some (.live 1 .dyn body))
    (hb : Balance heap external (.loc l :: pending))
    (hfl : ∀ loc r b ch, heap.cell? loc = some (.live r .dyn b) → .loc ch ∈ b.fields →
      ∃ cr cb, heap.cell? ch = some (.live cr .dyn cb)) :
    ∀ loc r b ch, (setCell heap l .dead).cell? loc = some (.live r .dyn b) → .loc ch ∈ b.fields →
      ∃ cr cb, (setCell heap l .dead).cell? ch = some (.live cr .dyn cb) := by
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  intro loc r b ch hloc hmem
  rw [setCell_cell heap l .dead hl loc] at hloc
  by_cases hll : l = loc
  · subst hll; simp at hloc
  · rw [ite_eq_right hll] at hloc
    obtain ⟨cr, cb, hch⟩ := hfl loc r b ch hloc hmem
    have hchne : l ≠ ch := by
      intro heq; subst heq
      have hbf := balance_free hc hb l
      have hdz : dynCount (setCell heap l .dead) l = 0 := by
        simp [dynCount, setCell_cell heap l .dead hl l]
      rw [hdz] at hbf
      have hge := Own.Rc.refsIn_fields_le (H := setCell heap l .dead)
        (by rw [setCell_cell heap l .dead hl loc, ite_eq_right hll]; exact hloc) l
      have hpos : 0 < refsIn l b.fields := Own.Rc.refsIn_pos hmem
      omega
    exact ⟨cr, cb, by rw [setCell_cell heap l .dead hl ch, ite_eq_right hchne]; exact hch⟩

private theorem cursorChain_free_other {addresses : AddressMap} {heap : Heap nc} {mem : Memory}
    {l : Nat} {body : Body} (hc : heap.cell? l = some (.live 1 .dyn body))
    {fs : List UnifiedCursorFrame} (hch : UnifiedCursorChain addresses heap mem fs) :
    UnifiedCursorChain addresses (setCell heap l .dead) mem fs := by
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  induction fs with
  | nil => trivial
  | cons f tail ih =>
    obtain ⟨hd, hcur, htl⟩ := hch
    have hne : l ≠ f.location := fun e => by subst e; rw [hc] at hd; cases hd
    exact ⟨by rw [setCell_cell heap l .dead hl f.location, ite_eq_right hne]; exact hd, hcur, ih htl⟩

private theorem slot_write_protected
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {slot : Slot} (hs : slot ∈ slots) (m : Memory) {off : Nat} {w : X86.Width} (val : Word)
    (hsize : off + w.bytes ≤ classBytes slot.cls) :
    ProtectedFrame m (m.write w (slot.address + UInt64.ofNat off) val) context base bump := by
  have hv := h.slot_valid slot hs
  have hb := h.bounds
  have hwa : (slot.address + UInt64.ofNat off).toNat = slot.address.toNat + off :=
    addr_toNat (by omega)
  apply protected_write
  · rw [hwa]; omega
  · left; rw [hwa]; constructor <;> omega

private theorem head_write_protected
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    (m : Memory) {cls : Nat} (hc1 : 1 ≤ cls) (hc2 : cls ≤ maxClass) (val : Word) :
    ProtectedFrame m (m.write .w64 (freeHeadAddress context (UInt64.ofNat cls)) val) context base bump := by
  apply protected_write
  · exact h.head_fit hc2
  · right
    rw [Gen.freeHead_toNat h.context_fit hc2]
    simp only [X86.Width.bytes]
    constructor <;> omega

/-- Common free-list push proof for recycling a non-free slot `idx` onto its class's free list. -/
private theorem recycle_slot_frame
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {idx : Nat} {slot : Slot} (hidx : slots[idx]? = some slot) (hnf : slot.kind ≠ .free)
    (hacc : ∀ j < 8, mem.readable (slot.address + UInt64.ofNat j) = true ∧
      mem.writable (slot.address + UInt64.ofNat j) = true) :
    let head := (lists slot.cls).headD 0
    let mem' := recycleParent mem context (UInt64.ofNat slot.cls) slot.address head
    let lists' := pushFree lists slot.cls slot.address
    let slots' := setSlotKind slots idx slot .free
    loadWord mem .w64 .zero (freeHeadAddress context (UInt64.ofNat slot.cls)) = some head ∧
    mem.write? .w64 slot.address head = .ok (mem.write .w64 slot.address head) ∧
    (mem.write .w64 slot.address head).write? .w64
      (freeHeadAddress context (UInt64.ofNat slot.cls)) slot.address = .ok mem' ∧
    ProtectedFrame mem mem' context base bump ∧
    MemFrame mem mem' (fun k => (slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
      ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
       k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8)) ∧
    (∀ s ∈ slots', s.kind = .free ↔ s.address ∈ lists' s.cls) ∧
    (∀ c, (lists' c).Nodup) ∧
    (∀ c a, a ∈ lists' c → ∃ s ∈ slots', s.address = a ∧ s.cls = c ∧ s.kind = .free) ∧
    (∀ c, FreeChain mem' (lists' c)) ∧
    (∀ c, 1 ≤ c → c ≤ maxClass →
      WordAt mem' (freeHeadAddress context (UInt64.ofNat c)) ((lists' c).headD 0)) ∧
    (∀ c, 1 ≤ c → c ≤ maxClass → ∀ j < 8,
      mem'.writable (freeHeadAddress context (UInt64.ofNat c) + UInt64.ofNat j) = true) := by
  intro head mem' lists' slots'
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have hv := h.slot_valid slot hsm
  have h8 := h.slot_bytes_pos hsm
  have hb := h.bounds
  have hcf := h.context_fit
  have hcb := h.context_before
  have hhn := Gen.freeHead_toNat hcf hv.2.1
  have hhead : loadWord mem .w64 .zero (freeHeadAddress context (UInt64.ofNat slot.cls)) = some head :=
    wordAt_load64 (h.free_heads slot.cls hv.1 hv.2.1)
  have hnotfree : slot.address ∉ lists slot.cls := fun hm => hnf ((h.free_exact slot hsm).mpr hm)
  have hw1 : mem.write? .w64 slot.address head = .ok (mem.write .w64 slot.address head) :=
    write?_ok (fun j hj => (hacc j (by simp [X86.Width.bytes] at hj; omega)).2)
  have hw2 : (mem.write .w64 slot.address head).write? .w64
      (freeHeadAddress context (UInt64.ofNat slot.cls)) slot.address = .ok mem' := by
    have := write?_ok (m := mem.write .w64 slot.address head) (w := .w64)
      (a := freeHeadAddress context (UInt64.ofNat slot.cls)) (v := slot.address)
      (fun j hj => by
        simp only [Memory.write]
        exact h.head_writable slot.cls hv.1 hv.2.1 j (by simp [X86.Width.bytes] at hj; omega))
    simpa [mem', recycleParent] using this
  have hprot : ProtectedFrame mem mem' context base bump := by
    have hf1 := slot_write_protected h hsm mem (off := 0) (w := .w64) head (by simp [X86.Width.bytes]; omega)
    simp only [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero] at hf1
    have hf2 := head_write_protected h (mem.write .w64 slot.address head) hv.1 hv.2.1 slot.address
    exact hf1.trans hf2
  have hfr : MemFrame mem mem' (fun k => (slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
      ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
       k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8)) := by
    have f1 := MemFrame.write mem .w64 slot.address head (by simp [X86.Width.bytes]; omega)
    have f2 := MemFrame.write (mem.write .w64 slot.address head) .w64
      (freeHeadAddress context (UInt64.ofNat slot.cls)) slot.address (by simp [X86.Width.bytes]; omega)
    exact (f1.mono (fun k hk => Or.inl (by unfold Span at hk; simpa [X86.Width.bytes] using hk))).trans
      (f2.mono (fun k hk => Or.inr (by unfold Span at hk; simpa [X86.Width.bytes] using hk)))
  refine ⟨hhead, hw1, hw2, hprot, hfr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- free_exact
    intro s hs
    rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
    · simp [lists', pushFree]
    · constructor
      · intro hfk
        have hm := (h.free_exact s hso).mp hfk
        by_cases hce : s.cls = slot.cls
        · simp only [lists', pushFree, hce, ite_true, List.mem_cons]
          exact Or.inr (by rwa [← hce])
        · simp [lists', pushFree, hce, hm]
      · intro hm
        by_cases hce : s.cls = slot.cls
        · simp only [lists', pushFree, hce, ite_true, List.mem_cons] at hm
          rcases hm with ha | hm
          · exact absurd ha hne
          · exact (h.free_exact s hso).mpr (by rwa [hce])
        · simp only [lists', pushFree, hce, ite_false] at hm
          exact (h.free_exact s hso).mpr hm
  · -- free_distinct
    intro c
    by_cases hce : c = slot.cls
    · subst hce; simp only [lists', pushFree, ite_true]
      exact List.nodup_cons.mpr ⟨hnotfree, h.free_distinct slot.cls⟩
    · simp only [lists', pushFree, hce, ite_false]; exact h.free_distinct c
  · -- free_placed
    intro c a ha
    by_cases hce : c = slot.cls
    · subst hce
      simp only [lists', pushFree, ite_true, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨{ slot with kind := .free }, setSlotKind_mem_self hidx, rfl, rfl, rfl⟩
      · obtain ⟨s, hsm', rfl, hsc, hfk⟩ := h.free_placed slot.cls a ha
        have hne : s ≠ slot := fun e => by subst e; exact hnf hfk
        exact ⟨s, setSlotKind_mem_other hidx hsm' hne, rfl, hsc, hfk⟩
    · simp only [lists', pushFree, hce, ite_false] at ha
      obtain ⟨s, hsm', rfl, hsc, hfk⟩ := h.free_placed c a ha
      have hne : s ≠ slot := fun e => by subst e; exact hnf hfk
      exact ⟨s, setSlotKind_mem_other hidx hsm' hne, rfl, hsc, hfk⟩
  · -- free_chains
    intro c
    have hfit_chain : ∀ a ∈ lists c, a.toNat + 8 ≤ 2 ^ 64 := by
      intro a ha'
      obtain ⟨s, hsm', rfl, _, _⟩ := h.free_placed c a ha'
      have hvs := h.slot_valid s hsm'; have h8s := h.slot_bytes_pos hsm'; omega
    have hsep_chain : ∀ a ∈ lists c,
        (a.toNat + 8 ≤ slot.address.toNat ∨ slot.address.toNat + 8 ≤ a.toNat) ∧
        (a.toNat + 8 ≤ (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ∨
         (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8 ≤ a.toNat) := by
      intro a ha'
      obtain ⟨s, hsm', rfl, _, hfk⟩ := h.free_placed c a ha'
      have hvs := h.slot_valid s hsm'; have h8s := h.slot_bytes_pos hsm'
      have hne : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hsm' hsm e; subst this; exact hnf hfk
      refine ⟨?_, Or.inr (by omega)⟩
      rcases h.slot_disjoint_of_ne hsm' hsm hne with hd | hd <;> omega
    by_cases hce : c = slot.cls
    · subst hce; simp only [lists', pushFree, ite_true]
      exact (h.free_chains slot.cls).recycle_push (fun j hj => (hacc j hj).1) (by omega)
        (by omega) (Or.inr (by omega)) hfit_chain hsep_chain
    · simp only [lists', pushFree, hce, ite_false]
      exact (h.free_chains c).recycle_frame (by omega) (by omega) hfit_chain hsep_chain
  · -- free_heads
    intro c hc1 hc2
    by_cases hce : c = slot.cls
    · subst hce; simp only [lists', pushFree, ite_true, List.headD_cons]
      exact recycled_head (fun j hj => (h.free_heads slot.cls hc1 hc2).readable j hj)
    · simp only [lists', pushFree, hce, ite_false]
      have hhc := Gen.freeHead_toNat hcf hc2
      exact hfr.wordAt (h.free_heads c hc1 hc2) (by omega) (fun k h1 h2 hk => by
        rcases hk with hk | hk
        · omega
        · have hne : c ≠ slot.cls := hce
          rw [hhc] at h1 h2; rw [hhn] at hk; omega)
  · -- head_writable
    intro c hc1 hc2 j hj
    simp only [mem', recycleParent, Memory.write]
    exact h.head_writable c hc1 hc2 j hj

/-! ## Part C: Cutpoint step theorems for `Gen.decArr` -/

private theorem unified_step_immediate {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {v : RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some v) frames
      context base bump limit slots lists)
    {w : Word} (hw : valueWord addresses v = some w) (hnonloc : ∀ l, v ≠ .loc l) :
    UnifiedReleaseInvariant heap addresses mem external none frames
      context base bump limit slots lists ∧
    ∀ (rest : List Frame) (e : Env),
      e[1]? = some w → e[2]? = some (unifiedCursorHead frames) →
      ∃ e', e'[8]? = some (unifiedCursorHead frames) ∧
        Sem.Star (semStep P)
          (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
          (State.mk mem context ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have htag : w &&& 1 = 1 := by
    cases v with
    | loc l => exact absurd rfl (hnonloc l)
    | lit lit =>
      cases lit with
      | nat n =>
        simp only [valueWord, Rt.natWord] at hw
        split at hw
        · cases hw
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, u64_toNat_ofNat_lt (by unfold Rt.natLimit at *; omega)]
          omega
        · cases hw
      | str _ => simp [valueWord] at hw
    | ctor0 c =>
      simp only [valueWord] at hw
      split at hw
      · cases hw
        unfold Rt.ctor0Word
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, u64_toNat_ofNat_lt (by
            have : c.tag ≤ Rt.maxTag := by simp_all
            unfold Rt.maxTag at this; omega)]
        omega
      · cases hw
    | erased => simp only [valueWord, Option.some.injEq] at hw; subst hw; decide
  refine ⟨{ h with balance := fun k => by have := h.balance k; simpa [refsIn, hnonloc k] using this },
    fun rest e he1 he2 => decArr_step_immediate hfn he1 he2 htag rest⟩

private theorem unified_step_shared {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l rc : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live (rc + 2) .dyn body))
    {w : Word} (hw : addresses l = some w) :
    ∃ mem',
      UnifiedReleaseInvariant (setCell heap l (.live (rc + 1) .dyn body)) addresses mem'
        external none frames context base bump limit slots lists ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved (setCell heap l (.live (rc + 1) .dyn body)) addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      ∀ (rest : List Frame) (e : Env),
        e[1]? = some w → e[2]? = some (unifiedCursorHead frames) →
        ∃ e', e'[8]? = some (unifiedCursorHead frames) ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 0
            (State.mk mem' context ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := h.live_slot hc
  have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
  subst hweq
  have h16 := hcell.classBytes_ge_16
  have hfit := hcell.fit
  have hmax := hcell.bounded
  have hb32 : (2 : Nat) ^ X86.Width.w32.bits = 2 ^ 32 := rfl
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (rc + 2 - 1)) 0 = false := by
    rw [show (0 : Word) = UInt64.ofNat 0 from rfl, cond_eq_ofNat .w32
      (by unfold maxCount at hmax; rw [hb32]; omega) (by decide)]
    simp
  have hsub : BinOp.eval .sub .w32 (UInt64.ofNat (rc + 2 - 1)) 1 = some (UInt64.ofNat rc) := by
    rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
      binOp_sub_ofNat .w32 (by omega) (by unfold maxCount at hmax; rw [hb32]; omega)]
    congr 2
  have hwr : mem.write? .w32 (slot.address + 4) (UInt64.ofNat rc) =
      .ok (storeCount mem slot.address (UInt64.ofNat rc)) :=
    write?_ok (fun j hj => by
      have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
      rw [cell_offset4]; exact (hcell.access (4 + j) (by omega)).2)
  let mem' := storeCount mem slot.address (UInt64.ofNat rc)
  let heap' := setCell heap l (.live (rc + 1) .dyn body)
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hfr := storeCount_frame mem slot.address (UInt64.ofNat rc) (by omega)
  have hmf : MemFrame mem mem' (Span (slot.address.toNat + 4) 4) :=
    ⟨hfr.readable, hfr.writable, fun a ha' => hfr.outside a (by unfold Span at ha'; omega)⟩
  have hprot : ProtectedFrame mem mem' context base bump :=
    slot_write_protected h hsm mem (off := 4) (w := .w32) (UInt64.ofNat rc) (by simp [X86.Width.bytes]; omega)
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ Span (slot.address.toNat + 4) 4 k := by
    intro s hs hne' k hk1 hk2 hsp
    unfold Span at hsp
    rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
  have htagP : LiveTagPreserved heap' addresses mem mem' :=
    LiveTagPreserved.of_same_live h (fun loc r m b hcl => by
      rw [setCell_cell heap l _ hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; exact ⟨rc + 2, .dyn, body, hc⟩
      · rw [ite_eq_right hloc] at hcl; exact ⟨r, m, b, hcl⟩) hmf
      (fun s hs loc _ x hx1 hx2 hsp => by
        by_cases hse : s.address = slot.address
        · unfold Span at hsp; rw [hse] at hx2; omega
        · have h8 := h.slot_bytes_pos hs
          exact hdisj_other s hs hse x (by omega) (by omega) hsp)
  refine ⟨mem', ?_, hprot, htagP,
    h.reservedFrame_span hsm (by rw [hsk]; intro h'; cases h') hmf (by omega), fun rest e he1 he2 =>
    decArr_step_shared hfn he1 he2 hcell.pointer_branch hcell.count_load
      hcell.rc_not_slt_zero hne hsub hwr rest⟩
  refine {
    balance := by simpa [List.append] using balance_shared hc h.balance
    fields_live := fun loc r b child hcl hmem => by
      rw [setCell_cell heap l _ hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc
        simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
        rcases hcl with ⟨_, _, rfl⟩
        obtain ⟨cr, cb, hch⟩ := h.fields_live l (rc + 2) body child hc hmem
        by_cases hcl' : l = child
        · subst hcl'; exact ⟨rc + 1, body, by simp [setCell_cell heap l _ hl l]⟩
        · exact ⟨cr, cb, by simp [setCell_cell heap l _ hl child, hcl', hch]⟩
      · simp only [hloc, ↓reduceIte] at hcl
        obtain ⟨cr, cb, hch⟩ := h.fields_live loc r b child hcl hmem
        by_cases hcl' : l = child
        · subst hcl'; exact ⟨rc + 1, body, by simp [setCell_cell heap l _ hl l]⟩
        · exact ⟨cr, cb, by simp [setCell_cell heap l _ hl child, hcl', hch]⟩
    bounds := h.bounds
    slot_valid := h.slot_valid
    slot_disjoint := h.slot_disjoint
    slot_accounted := h.slot_accounted
    slot_live := fun s hs loc hlk => by
      obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hs loc hlk
      by_cases hloc : l = loc
      · subst hloc
        have hsEq : s = slot := h.slot_unique_by_address hs hsm (Option.some.inj (hal.symm.trans ha))
        subst hsEq; rw [hc] at hcl; cases hcl
        exact ⟨rc + 1, body, by simp [setCell_cell heap l _ hl l], ha,
          by simpa [mem'] using hlc.withCount (refs' := rc + 1) (by omega) (by omega)⟩
      · have hne' : s.address ≠ slot.address := fun heq => by
          have hsEq := h.slot_unique_by_address hs hsm heq
          subst hsEq; rw [hlk] at hsk; cases hsk; exact hloc rfl
        exact ⟨r, b, by rw [setCell_cell heap l _ hl loc, ite_eq_right hloc]; exact hcl, hal,
          hlc.frame hmf (hdisj_other s hs hne')⟩
    placed := fun loc r m b hcl => by
      rw [setCell_cell heap l _ hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl
        exact ⟨hcl.2.1.symm, slot, hsm, hsk⟩
      · rw [ite_eq_right hloc] at hcl; exact h.placed loc r m b hcl
    slot_pending := fun s hs loc suf pred hpk => by
      have hd := h.slot_pending s hs loc suf pred hpk
      have hne' : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
      rw [setCell_cell heap l _ hl loc, ite_eq_right hne']; exact hd
    cursors := by
      have hch : UnifiedCursorChain addresses heap' mem frames := by
        have : ∀ fs, UnifiedCursorChain addresses heap mem fs →
            UnifiedCursorChain addresses heap' mem fs := by
          intro fs hfs
          induction fs with
          | nil => trivial
          | cons f tl ih =>
            have hne' : l ≠ f.location := fun e => by
              subst e; have hd := hfs.1; rw [hc] at hd; cases hd
            exact ⟨by simp [heap', setCell_cell heap l _ hl f.location, hne', hfs.1],
              hfs.2.1, ih hfs.2.2⟩
        exact this frames h.cursors
      refine hch.frame hmf (fun f hf => ?_)
      obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne' : sf.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hsf hsm e
        subst this; rw [hpk] at hsk; cases hsk
      rw [← ha', ← hc']
      exact hdisj_other sf hsf hne'
    cursor_distinct := h.cursor_distinct
    cursors_placed := h.cursors_placed
    pending_exact := h.pending_exact
    free_exact := h.free_exact
    free_distinct := h.free_distinct
    free_placed := h.free_placed
    free_chains := h.freeChains_frame hmf (fun s hs hfk k hk1 hk2 hsp => by
      have hne' : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e
        subst this; rw [hfk] at hsk; cases hsk
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hne' k hk1 (by omega) hsp)
    free_heads := h.freeHeads_frame hmf (fun k hk1 hk2 hsp => by
      unfold Span at hsp
      have hv := h.slot_valid slot hsm; have hcb := h.context_before; omega)
    head_writable := fun c hc1 hc2 j hj => by rw [hfr.writable]; exact h.head_writable c hc1 hc2 j hj
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }

/-- Unique leaf constructor cell (`refs = 1`, `nobj = 0`, all scalar fields) at block 1:
recycled immediately onto its class's free list, moving to block 6. -/
private theorem unified_step_leaf {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hgc : Gen.LiveCell addresses mem slot.address 1 body)
    (hcls : slot.cls = Gen.classOf body.ctor)
    (hnobj : body.ctor.nobj = 0) :
    ∃ mem' slots' lists', ReservedKept slots slots' ∧
      UnifiedReleaseInvariant (setCell heap l .dead) addresses mem' external none frames
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      (∀ k, refsIn k body.fields = 0) ∧
      ∀ (rest : List Frame) (e : Env),
        e[1]? = some slot.address → e[2]? = some (unifiedCursorHead frames) →
        ∃ e', e'[8]? = some (unifiedCursorHead frames) ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have h16 : 16 ≤ classBytes slot.cls := by rw [hcls]; exact hgc.bytes.1
  have hacc : ∀ j < 8, mem.readable (slot.address + UInt64.ofNat j) = true ∧
      mem.writable (slot.address + UInt64.ofNat j) = true := fun j hj => by
    have hcb : classBytes slot.cls = Gen.cellBytesOf body.ctor := by rw [hcls]; rfl
    exact ⟨hgc.readable j (by omega), hgc.writable j (by omega)⟩
  obtain ⟨hhead, hw1, hw2, hprot, hfr, hfex, hfdis, hfpl, hfch, hfhd, hfwr⟩ :=
    recycle_slot_frame h hidx (by rw [hsk]; intro h'; cases h') hacc
  have hscan : loadWord mem .w8 .zero slot.address = some (UInt64.ofNat 0) := by
    rw [← hnobj]; exact hgc.scan_load
  have hclsLoad : loadWord mem .w8 .zero (slot.address + 1) = some (UInt64.ofNat slot.cls) := by
    rw [hcls]; exact hgc.class_load
  have hptr : Cond.holds .tnz .w64 slot.address 1 = false := by
    have hbit : (slot.address &&& 1).toNat = 0 := by
      rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      have := hgc.aligned; omega
    have hbit0 : (slot.address &&& 1) = 0 := UInt64.toNat_inj.mp (by simpa using hbit)
    simp [Cond.holds, Width.truncate, Width.mask, hbit0]
  have hsc : ∀ k, refsIn k body.fields = 0 := by
    intro k
    have hall : ∀ v ∈ body.fields, ∃ n, v = .lit (.nat n) := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hgc.scalar_values j _ (List.getElem?_eq_getElem hj) (by omega)
    clear hprot hfr hhead hw1 hw2
    generalize body.fields = fs at hall ⊢
    induction fs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨n, rfl⟩ := hall v List.mem_cons_self
      simp [refsIn, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcb := h.context_before
  have hcf := h.context_fit
  have hv := h.slot_valid slot hsm
  have hhn := Gen.freeHead_toNat hcf hv.2.1
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ ((slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
           ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
            k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8)) := by
    intro s hs hne' k hk1 hk2 hsp
    have hvs := h.slot_valid s hs
    have h8 := h.slot_bytes_pos hsm
    rcases hsp with hsp | hsp
    · rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
    · omega
  have htagP : LiveTagPreserved (setCell heap l .dead) addresses mem _ :=
    LiveTagPreserved.of_setCell_dead h hl hfr (fun s hs loc hsk' hne x hx1 hx2 => by
      have hneA : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hsk'] at hsk; cases hsk; exact hne rfl
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hneA x (by omega) (by omega))
  refine ⟨_, setSlotKind slots idx slot .free, pushFree lists slot.cls slot.address,
    setSlotKind_kept hidx (fun hk => by rw [hsk] at hk; cases hk), ?_, hprot, htagP,
    h.reservedFrame_push hsm (by rw [hsk]; intro h'; cases h') hfr, hsc, fun rest e he1 he2 =>
      decArr_step_leaf hfn he1 he2 hptr hgc.count_load
        (by decide) (by decide) hscan (by decide) hclsLoad hhead hw1 hw2 rest⟩
  refine {
    balance := fun k => by
      have hb' := balance_free hc h.balance k
      simp only [refsIn_append, hsc k, Nat.zero_add, Option.toList_none, List.nil_append] at hb' ⊢
      exact hb'
    fields_live := fields_live_of_free hc h.balance h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid (h.slot_valid slot hsm)
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        have hlocne : l ≠ loc := fun e => by
          subst e
          have : s.address = slot.address := Option.some.inj (hal.symm.trans ha)
          exact hne this
        exact ⟨r, b, by rw [setCell_cell heap l .dead hl loc, ite_eq_right hlocne]; exact hcl,
          hal, hlc.frame hfr (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      rw [setCell_cell heap l .dead hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; simp at hcl
      · rw [ite_eq_right hloc] at hcl
        obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
        have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hlk; cases hlk; exact hloc rfl
        exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp at hpk
      · have hd := h.slot_pending s hso loc suf pred hpk
        have hne : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
        rw [setCell_cell heap l .dead hl loc, ite_eq_right hne]; exact hd
    cursors := (cursorChain_free_other hc h.cursors).frame hfr (fun f hf => by
      obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hsf hsm e; subst this; rw [hpk] at hsk; cases hsk
      rw [← ha', ← hc']; exact hdisj_other sf hsf hne)
    cursor_distinct := h.cursor_distinct
    cursors_placed := fun earlier f tail heq => by
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf ≠ slot := fun e => by subst e; rw [hpk] at hsk; cases hsk
      exact ⟨sf, setSlotKind_mem_other hidx hsf hne, ha', hc', hpk⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk; cases hk
        · rintro ⟨earlier, f, tail, heq, _, ha', _, _, _⟩
          obtain ⟨sf, hsf, ha'', _, hpk⟩ := h.cursors_placed earlier f tail heq
          have := h.slot_unique_by_address hsf hsm (ha''.trans ha')
          subst this; rw [hpk] at hsk; cases hsk
      · exact h.pending_exact s hso loc suf pred
    free_exact := hfex
    free_distinct := hfdis
    free_placed := hfpl
    free_chains := hfch
    free_heads := hfhd
    head_writable := hfwr
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }

/-- O(1) leaf recycle of a packed array cell (`scan = 0`, zero child references) in `Gen.decArr`. -/
private theorem unified_step_packed_leaf {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l cap : Nat} {w : X86.Width} {xs : List Word} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hac : ArrCell mem slot.address 1 slot.cls cap (.packed w) xs)
    (hsc : ∀ k, refsIn k body.fields = 0) :
    ∃ mem' slots' lists', ReservedKept slots slots' ∧
      UnifiedReleaseInvariant (setCell heap l .dead) addresses mem' external none frames
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      (∀ k, refsIn k body.fields = 0) ∧
      ∀ (rest : List Frame) (e : Env),
        e[1]? = some slot.address → e[2]? = some (unifiedCursorHead frames) →
        ∃ e', e'[8]? = some (unifiedCursorHead frames) ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have h24 : 24 ≤ classBytes slot.cls := hac.shell.classBytes_ge_24
  have hacc : ∀ j < 8, mem.readable (slot.address + UInt64.ofNat j) = true ∧
      mem.writable (slot.address + UInt64.ofNat j) = true := fun j hj =>
    hac.shell.access j (by omega)
  obtain ⟨hhead, hw1, hw2, hprot, hfr, hfex, hfdis, hfpl, hfch, hfhd, hfwr⟩ :=
    recycle_slot_frame h hidx (by rw [hsk]; intro h'; cases h') hacc
  have hscan : loadWord mem .w8 .zero slot.address = some (UInt64.ofNat 0) :=
    hac.shell.scan_load
  have hclsLoad : loadWord mem .w8 .zero (slot.address + 1) = some (UInt64.ofNat slot.cls) :=
    hac.shell.class_load
  have hptr : Cond.holds .tnz .w64 slot.address 1 = false := by
    have hbit : (slot.address &&& 1).toNat = 0 := by
      rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      have := hac.shell.aligned; omega
    have hbit0 : (slot.address &&& 1) = 0 := UInt64.toNat_inj.mp (by simpa using hbit)
    simp [Cond.holds, Width.truncate, Width.mask, hbit0]
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcb := h.context_before
  have hcf := h.context_fit
  have hv := h.slot_valid slot hsm
  have hhn := Gen.freeHead_toNat hcf hv.2.1
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ ((slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
           ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
            k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8)) := by
    intro s hs hne' k hk1 hk2 hsp
    have hvs := h.slot_valid s hs
    have h8 := h.slot_bytes_pos hsm
    rcases hsp with hsp | hsp
    · rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
    · omega
  have htagP : LiveTagPreserved (setCell heap l .dead) addresses mem _ :=
    LiveTagPreserved.of_setCell_dead h hl hfr (fun s hs loc hsk' hne x hx1 hx2 => by
      have hneA : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hsk'] at hsk; cases hsk; exact hne rfl
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hneA x (by omega) (by omega))
  refine ⟨_, setSlotKind slots idx slot .free, pushFree lists slot.cls slot.address,
    setSlotKind_kept hidx (fun hk => by rw [hsk] at hk; cases hk), ?_, hprot, htagP,
    h.reservedFrame_push hsm (by rw [hsk]; intro h'; cases h') hfr, hsc, fun rest e he1 he2 =>
      decArr_step_leaf hfn he1 he2 hptr hac.shell.count_load
        (by decide) (by decide) hscan (by decide) hclsLoad hhead hw1 hw2 rest⟩
  refine {
    balance := fun k => by
      have hb' := balance_free hc h.balance k
      simp only [refsIn_append, hsc k, Nat.zero_add, Option.toList_none, List.nil_append] at hb' ⊢
      exact hb'
    fields_live := fields_live_of_free hc h.balance h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid (h.slot_valid slot hsm)
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        have hlocne : l ≠ loc := fun e => by
          subst e
          have : s.address = slot.address := Option.some.inj (hal.symm.trans ha)
          exact hne this
        exact ⟨r, b, by rw [setCell_cell heap l .dead hl loc, ite_eq_right hlocne]; exact hcl,
          hal, hlc.frame hfr (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      rw [setCell_cell heap l .dead hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; simp at hcl
      · rw [ite_eq_right hloc] at hcl
        obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
        have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hlk; cases hlk; exact hloc rfl
        exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp at hpk
      · have hd := h.slot_pending s hso loc suf pred hpk
        have hne : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
        rw [setCell_cell heap l .dead hl loc, ite_eq_right hne]; exact hd
    cursors := (cursorChain_free_other hc h.cursors).frame hfr (fun f hf => by
      obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hsf hsm e; subst this; rw [hpk] at hsk; cases hsk
      rw [← ha', ← hc']; exact hdisj_other sf hsf hne)
    cursor_distinct := h.cursor_distinct
    cursors_placed := fun earlier f tail heq => by
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf ≠ slot := fun e => by subst e; rw [hpk] at hsk; cases hsk
      exact ⟨sf, setSlotKind_mem_other hidx hsf hne, ha', hc', hpk⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk; cases hk
        · rintro ⟨earlier, f, tail, heq, _, ha', _, _, _⟩
          obtain ⟨sf, hsf, ha'', _, hpk⟩ := h.cursors_placed earlier f tail heq
          have := h.slot_unique_by_address hsf hsm (ha''.trans ha')
          subst this; rw [hpk] at hsk; cases hsk
      · exact h.pending_exact s hso loc suf pred
    free_exact := hfex
    free_distinct := hfdis
    free_placed := hfpl
    free_chains := hfch
    free_heads := hfhd
    head_writable := hfwr
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }

/-- **One free-list push releases a unique leaf** (lane D, the static drop `Gen.freeLeaf`): the
release of the only reference to a live cell whose fields hold no reference, of any layout, leaves
the invariant with the cell dead and its slot on its class's free list, in the memory of exactly two
writes: the old head into the cell's first word, the cell into the head. The same reconstruction as
`unified_step_packed_leaf`, with the memory stated and no step of `decArr`. Every reserved slot
is kept. -/
theorem recycle_unique_leaf_kept
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hacc : ∀ j < 8, mem.readable (slot.address + UInt64.ofNat j) = true ∧
      mem.writable (slot.address + UInt64.ofNat j) = true)
    (hsc : ∀ k, refsIn k body.fields = 0) :
    ∃ slots' lists', ReservedKept slots slots' ∧
      UnifiedReleaseInvariant (setCell heap l .dead) addresses
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0))
        external none frames context base bump limit slots' lists' ∧
      ProtectedFrame mem
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0))
        context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0)) ∧
      loadWord mem .w64 .zero (freeHeadAddress context (UInt64.ofNat slot.cls)) =
        some ((lists slot.cls).headD 0) ∧
      mem.write? .w64 slot.address ((lists slot.cls).headD 0) =
        .ok (mem.write .w64 slot.address ((lists slot.cls).headD 0)) ∧
      (mem.write .w64 slot.address ((lists slot.cls).headD 0)).write? .w64
        (freeHeadAddress context (UInt64.ofNat slot.cls)) slot.address =
        .ok (recycleParent mem context (UInt64.ofNat slot.cls) slot.address
          ((lists slot.cls).headD 0)) := by
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  obtain ⟨hhead, hw1, hw2, hprot, hfr, hfex, hfdis, hfpl, hfch, hfhd, hfwr⟩ :=
    recycle_slot_frame h hidx (by rw [hsk]; intro h'; cases h') hacc
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcb := h.context_before
  have hcf := h.context_fit
  have hv := h.slot_valid slot hsm
  have hhn := Gen.freeHead_toNat hcf hv.2.1
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ ((slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
           ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
            k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8)) := by
    intro s hs hne' k hk1 hk2 hsp
    have hvs := h.slot_valid s hs
    have h8 := h.slot_bytes_pos hsm
    rcases hsp with hsp | hsp
    · rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
    · omega
  have htagP : LiveTagPreserved (setCell heap l .dead) addresses mem _ :=
    LiveTagPreserved.of_setCell_dead h hl hfr (fun s hs loc hsk' hne x hx1 hx2 => by
      have hneA : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hsk'] at hsk; cases hsk; exact hne rfl
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hneA x (by omega) (by omega))
  refine ⟨setSlotKind slots idx slot .free, pushFree lists slot.cls slot.address,
    setSlotKind_kept hidx (fun hk => by rw [hsk] at hk; cases hk), ?_, hprot, htagP, hhead, hw1, hw2⟩
  exact {
    balance := fun k => by
      have hb' := balance_free hc h.balance k
      simp only [refsIn_append, hsc k, Nat.zero_add, Option.toList_none, List.nil_append] at hb' ⊢
      exact hb'
    fields_live := fields_live_of_free hc h.balance h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid (h.slot_valid slot hsm)
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        have hlocne : l ≠ loc := fun e => by
          subst e
          have : s.address = slot.address := Option.some.inj (hal.symm.trans ha)
          exact hne this
        exact ⟨r, b, by rw [setCell_cell heap l .dead hl loc, ite_eq_right hlocne]; exact hcl,
          hal, hlc.frame hfr (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      rw [setCell_cell heap l .dead hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; simp at hcl
      · rw [ite_eq_right hloc] at hcl
        obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
        have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hlk; cases hlk; exact hloc rfl
        exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp at hpk
      · have hd := h.slot_pending s hso loc suf pred hpk
        have hne : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
        rw [setCell_cell heap l .dead hl loc, ite_eq_right hne]; exact hd
    cursors := (cursorChain_free_other hc h.cursors).frame hfr (fun f hf => by
      obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hsf hsm e; subst this; rw [hpk] at hsk; cases hsk
      rw [← ha', ← hc']; exact hdisj_other sf hsf hne)
    cursor_distinct := h.cursor_distinct
    cursors_placed := fun earlier f tail heq => by
      obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
      have hne : sf ≠ slot := fun e => by subst e; rw [hpk] at hsk; cases hsk
      exact ⟨sf, setSlotKind_mem_other hidx hsf hne, ha', hc', hpk⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk; cases hk
        · rintro ⟨earlier, f, tail, heq, _, ha', _, _, _⟩
          obtain ⟨sf, hsf, ha'', _, hpk⟩ := h.cursors_placed earlier f tail heq
          have := h.slot_unique_by_address hsf hsm (ha''.trans ha')
          subst this; rw [hpk] at hsk; cases hsk
      · exact h.pending_exact s hso loc suf pred
    free_exact := hfex
    free_distinct := hfdis
    free_placed := hfpl
    free_chains := hfch
    free_heads := hfhd
    head_writable := hfwr
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }

/-- **One free-list push releases a unique leaf** (lane D, the static drop `Gen.freeLeaf`): the
release of the only reference to a live cell whose fields hold no reference, of any layout, leaves
the invariant with the cell dead and its slot on its class's free list, in the memory of exactly two
writes: the old head into the cell's first word, the cell into the head. The same reconstruction as
`unified_step_packed_leaf`, with the memory stated and no step of `decArr`. -/
theorem recycle_unique_leaf
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hacc : ∀ j < 8, mem.readable (slot.address + UInt64.ofNat j) = true ∧
      mem.writable (slot.address + UInt64.ofNat j) = true)
    (hsc : ∀ k, refsIn k body.fields = 0) :
    ∃ slots' lists',
      UnifiedReleaseInvariant (setCell heap l .dead) addresses
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0))
        external none frames context base bump limit slots' lists' ∧
      ProtectedFrame mem
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0))
        context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem
        (recycleParent mem context (UInt64.ofNat slot.cls) slot.address ((lists slot.cls).headD 0)) ∧
      loadWord mem .w64 .zero (freeHeadAddress context (UInt64.ofNat slot.cls)) =
        some ((lists slot.cls).headD 0) ∧
      mem.write? .w64 slot.address ((lists slot.cls).headD 0) =
        .ok (mem.write .w64 slot.address ((lists slot.cls).headD 0)) ∧
      (mem.write .w64 slot.address ((lists slot.cls).headD 0)).write? .w64
        (freeHeadAddress context (UInt64.ofNat slot.cls)) slot.address =
        .ok (recycleParent mem context (UInt64.ofNat slot.cls) slot.address
          ((lists slot.cls).headD 0)) := by
  obtain ⟨slots', lists', -, hrest⟩ := recycle_unique_leaf_kept h hc hidx hsk ha hacc hsc
  exact ⟨slots', lists', hrest⟩

/-- Helper: build the invariant after detaching a unique cell `l` at slot `idx` into
a new pending cursor frame `newFrame` with dispatched child `child` and two writes
`w1` at `addr + 8` and `w2` at `addr + 4`. -/
private theorem detach_invariant
    {heap : Heap nc} {addresses : AddressMap} {mem m1 m2 : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    {newKind : UnifiedCursorKind} {child : RVal}
    (hm1 : m1 = mem.write .w64 (slot.address + 8) (unifiedCursorHead frames))
    (hm2 : m2 = m1.write .w32 (slot.address + 4) (UInt64.ofNat (match newKind with
      | .ctor v => body.ctor.nobj - v
      | .arr r => r)))
    (h16 : 16 ≤ classBytes slot.cls)
    (hrefs : ∀ k, refsIn k (child :: (UnifiedCursorFrame.mk l slot.address slot.cls body newKind).suffix) =
      refsIn k body.fields)
    (hnewCur : UnifiedPendingCursor addresses m2 slot.address (unifiedCursorHead frames)
      body slot.cls newKind) :
    let nf : UnifiedCursorFrame := ⟨l, slot.address, slot.cls, body, newKind⟩
    UnifiedReleaseInvariant (setCell heap l .dead) addresses m2 external (some child) (nf :: frames)
      context base bump limit (setSlotKind slots idx slot (.pending l nf.suffix (unifiedCursorHead frames))) lists ∧
    ProtectedFrame mem m2 context base bump ∧
    LiveTagPreserved (setCell heap l .dead) addresses mem m2 := by
  intro nf
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have hv := h.slot_valid slot hsm
  have hb := h.bounds
  have hcf := h.context_fit
  have hcb := h.context_before
  have h8a : (slot.address + 8).toNat = slot.address.toNat + 8 := by
    simpa using addr_toNat (a := slot.address) (i := 8) (by omega)
  have h4a : (slot.address + 4).toNat = slot.address.toNat + 4 := countAddress (by omega)
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hf1 : MemFrame mem m1 (Span (slot.address + 8).toNat X86.Width.w64.bytes) := by
    rw [hm1]
    exact MemFrame.write mem .w64 (slot.address + 8) (unifiedCursorHead frames)
      (by rw [h8a]; simp [X86.Width.bytes]; omega)
  have hf2 : MemFrame m1 m2 (Span (slot.address + 4).toNat X86.Width.w32.bytes) := by
    rw [hm2]
    exact MemFrame.write m1 .w32 (slot.address + 4) _ (by rw [h4a]; simp [X86.Width.bytes]; omega)
  have hmf : MemFrame mem m2 (Span (slot.address.toNat + 4) 12) := by
    exact (hf1.mono (fun k hk => by unfold Span at hk ⊢; rw [h8a] at hk; simp [X86.Width.bytes] at hk; omega)).trans
      (hf2.mono (fun k hk => by unfold Span at hk ⊢; rw [h4a] at hk; simp [X86.Width.bytes] at hk; omega))
  have hprot : ProtectedFrame mem m2 context base bump := by
    have p1 : ProtectedFrame mem m1 context base bump := by
      rw [hm1]
      simpa using slot_write_protected h hsm mem (off := 8) (w := .w64) (unifiedCursorHead frames)
        (by simp [X86.Width.bytes]; omega)
    have p2 : ProtectedFrame m1 m2 context base bump := by
      rw [hm2]
      simpa using slot_write_protected h hsm m1 (off := 4) (w := .w32) _
        (by simp [X86.Width.bytes]; omega)
    exact p1.trans p2
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ Span (slot.address.toNat + 4) 12 k := by
    intro s hs hne' k hk1 hk2 hsp
    unfold Span at hsp
    rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
  have hnotInFrames : slot.address ∉ frames.map UnifiedCursorFrame.address := by
    intro hm
    obtain ⟨f, hf, ha'⟩ := List.mem_map.mp hm
    obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
    obtain ⟨sf, hsf, ha'', _, hpk⟩ := h.cursors_placed earlier f tail heq
    have := h.slot_unique_by_address hsf hsm (ha''.trans ha')
    subst this; rw [hpk] at hsk; cases hsk
  let newKindSlot := SlotKind.pending l nf.suffix (unifiedCursorHead frames)
  refine ⟨{
    balance := fun k => by
      have hb' := balance_free hc h.balance k
      have hrk := hrefs k
      dsimp only [nf]
      simp only [Option.toList_some, List.cons_append, List.append, unifiedCursorTokens, List.map_cons,
        List.flatten_cons, refsIn_append, refsIn] at hb' hrk ⊢
      omega
    fields_live := fields_live_of_free hc h.balance h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid (h.slot_valid slot hsm)
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        have hlocne : l ≠ loc := fun e => by
          subst e; exact hne (Option.some.inj (hal.symm.trans ha))
        exact ⟨r, b, by rw [setCell_cell heap l .dead hl loc, ite_eq_right hlocne]; exact hcl,
          hal, hlc.frame hmf (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      rw [setCell_cell heap l .dead hl loc] at hcl
      by_cases hloc : l = loc
      · subst hloc; simp at hcl
      · rw [ite_eq_right hloc] at hcl
        obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
        have hne : s ≠ slot := fun e => by subst e; rw [hsk] at hlk; cases hlk; exact hloc rfl
        exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp only [SlotKind.pending.injEq] at hpk
        obtain ⟨rfl, _, _⟩ := hpk
        simp [setCell_cell heap l .dead hl l]
      · have hd := h.slot_pending s hso loc suf pred hpk
        have hne : l ≠ loc := fun e => by subst e; rw [hc] at hd; cases hd
        rw [setCell_cell heap l .dead hl loc, ite_eq_right hne]; exact hd
    cursors := by
      refine ⟨by simp [nf, setCell_cell heap l .dead hl l], hnewCur, ?_⟩
      exact (cursorChain_free_other hc h.cursors).frame hmf (fun f hf => by
        obtain ⟨earlier, tail, heq⟩ := List.append_of_mem hf
        obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed earlier f tail heq
        have hne : sf.address ≠ slot.address := fun e => by
          have := h.slot_unique_by_address hsf hsm e; subst this; rw [hpk] at hsk; cases hsk
        rw [← ha', ← hc']; exact hdisj_other sf hsf hne)
    cursor_distinct := List.nodup_cons.mpr ⟨hnotInFrames, h.cursor_distinct⟩
    cursors_placed := fun earlier f tail heq => by
      cases earlier with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨{ slot with kind := newKindSlot }, setSlotKind_mem_self hidx, rfl, rfl, rfl⟩
      | cons e0 er =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, heq'⟩ := heq
        obtain ⟨sf, hsf, ha', hc', hpk⟩ := h.cursors_placed er f tail heq'
        have hne : sf ≠ slot := fun e => by subst e; rw [hpk] at hsk; cases hsk
        exact ⟨sf, setSlotKind_mem_other hidx hsf hne, ha', hc', hpk⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk
          simp only [SlotKind.pending.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          exact ⟨[], nf, frames, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨earlier, f, tail, heq, rfl, ha', hc', rfl, rfl⟩
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq; rfl
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            obtain ⟨sf, hsf, ha'', _, hpk⟩ := h.cursors_placed er f tail heq'
            have := h.slot_unique_by_address hsf hsm (ha''.trans ha')
            subst this; rw [hpk] at hsk; cases hsk
      · constructor
        · intro hpk
          obtain ⟨earlier, f, tail, heq, hl', ha', hc', hsuf', hpr'⟩ := (h.pending_exact s hso loc suf pred).mp hpk
          exact ⟨nf :: earlier, f, tail, by simp [heq], hl', ha', hc', hsuf', hpr'⟩
        · rintro ⟨earlier, f, tail, heq, hl', ha', hc', hsuf', hpr'⟩
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact absurd ha'.symm hne
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            exact (h.pending_exact s hso loc suf pred).mpr ⟨er, f, tail, heq', hl', ha', hc', hsuf', hpr'⟩
    free_exact := fun s hs => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · constructor
        · intro hk; simp at hk
        · intro hm
          have hfk := (h.free_exact slot hsm).mpr hm
          rw [hsk] at hfk; cases hfk
      · exact h.free_exact s hso
    free_distinct := h.free_distinct
    free_placed := fun c a ha' => by
      obtain ⟨sf, hsf, rfl, rfl, hfk⟩ := h.free_placed c a ha'
      have hne : sf ≠ slot := fun e => by subst e; rw [hsk] at hfk; cases hfk
      exact ⟨sf, setSlotKind_mem_other hidx hsf hne, rfl, rfl, hfk⟩
    free_chains := h.freeChains_frame hmf (fun s hs hfk k hk1 hk2 hsp => by
      have hne : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hfk] at hsk; cases hsk
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hne k hk1 (by omega) hsp)
    free_heads := h.freeHeads_frame hmf (fun k hk1 hk2 hsp => by
      unfold Span at hsp; omega)
    head_writable := fun c hc1 hc2 j hj => by rw [hmf.writable]; exact h.head_writable c hc1 hc2 j hj
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }, hprot, LiveTagPreserved.of_setCell_dead h hl hmf (fun s hs loc hsk' hne x hx1 hx2 => by
      have hneA : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hsk'] at hsk; cases hsk; exact hne rfl
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hneA x (by omega) (by omega))⟩

/-- Unique constructor cell (`refs = 1`, `nobj > 0`) at block 1: detaches first field,
pushes `.ctor 1` frame onto parent chain, loops to block 1. -/
private theorem unified_step_ctor_detach {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hkey : body.ctor.key ≠ .arr)
    (hgc : Gen.LiveCell addresses mem slot.address 1 body)
    (hcls : slot.cls = Gen.classOf body.ctor)
    (hnobj : 0 < body.ctor.nobj) :
    ∃ first firstW mem' slots', ReservedKept slots slots' ∧
      body.fields[0]? = some first ∧ valueWord addresses first = some firstW ∧
      UnifiedReleaseInvariant (setCell heap l .dead) addresses mem' external (some first)
        (⟨l, slot.address, slot.cls, body, .ctor 1⟩ :: frames)
        context base bump limit slots' lists ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      ∀ (rest : List Frame) (e : Env),
        e[1]? = some slot.address → e[2]? = some (unifiedCursorHead frames) →
        ∃ e', e'[1]? = some firstW ∧ e'[2]? = some slot.address ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  have h16 : 16 ≤ classBytes slot.cls := by rw [hcls]; exact hgc.bytes.1
  have hfit : slot.address.toNat + classBytes slot.cls < 2 ^ 63 := by rw [hcls]; exact hgc.fit
  have h8f : 8 * (1 + body.fields.length) ≤ classBytes slot.cls := by rw [hcls]; exact hgc.bytes.2
  have hnle : body.ctor.nobj ≤ Rt.maxFields := hgc.nobj_le
  have hlen0 : 0 < body.fields.length := by have := hgc.arity; omega
  obtain ⟨first, hfirst⟩ : ∃ first, body.fields[0]? = some first :=
    ⟨body.fields[0]'hlen0, List.getElem?_eq_getElem hlen0⟩
  obtain ⟨firstW, hfw, hat0⟩ := hgc.scanned hfirst hnobj
  have hfirstLoad : loadWord mem .w64 .zero (slot.address + 8) = some firstW := by
    simpa [Nat.mul_zero, Nat.add_zero] using wordAt_load64 hat0
  have hptr : Cond.holds .tnz .w64 slot.address 1 = false := by
    have hbit : (slot.address &&& 1).toNat = 0 := by
      rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      have := hgc.aligned; omega
    have hbit0 : (slot.address &&& 1) = 0 := UInt64.toNat_inj.mp (by simpa using hbit)
    simp [Cond.holds, Width.truncate, Width.mask, hbit0]
  have hnz : Cond.holds .eq .w64 (UInt64.ofNat body.ctor.nobj) 0 = false := by
    rw [show (0 : Word) = UInt64.ofNat 0 from rfl, cond_eq_ofNat .w64
      (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega) (by decide)]
    simp; omega
  have hctor : Cond.holds .eq .w64 (UInt64.ofNat body.ctor.nobj) (UInt64.ofNat arrayScan) = false := by
    rw [cond_eq_ofNat .w64 (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega) (by decide)]
    unfold Rt.maxFields at hnle; unfold arrayScan; simp; omega
  have hsub : BinOp.eval .sub .w64 (UInt64.ofNat body.ctor.nobj) 1 =
      some (UInt64.ofNat (body.ctor.nobj - 1)) := by
    rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
      binOp_sub_ofNat .w64 (by omega) (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega)]
  have hcb : classBytes slot.cls = Gen.cellBytesOf body.ctor := by rw [hcls]; rfl
  have h8a : (slot.address + 8).toNat = slot.address.toNat + 8 := by
    simpa using addr_toNat (a := slot.address) (i := 8) (by omega)
  have h4a : (slot.address + 4).toNat = slot.address.toNat + 4 := countAddress (by omega)
  let m1 := mem.write .w64 (slot.address + 8) (unifiedCursorHead frames)
  let m2 := m1.write .w32 (slot.address + 4) (UInt64.ofNat (body.ctor.nobj - 1))
  have hw1 : mem.write? .w64 (slot.address + 8) (unifiedCursorHead frames) = .ok m1 :=
    write?_ok (fun j hj => by
      have hj8 : j < 8 := by simp [X86.Width.bytes] at hj; omega
      have hja : slot.address + 8 + UInt64.ofNat j = slot.address + UInt64.ofNat (8 + j) := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by rw [h8a]; omega), h8a, addr_toNat (by omega)]; omega
      rw [hja]; exact hgc.writable (8 + j) (by omega))
  have hw2 : m1.write? .w32 (slot.address + 4) (UInt64.ofNat (body.ctor.nobj - 1)) = .ok m2 :=
    write?_ok (fun j hj => by
      have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
      simp only [m1, Memory.write]; rw [cell_offset4]; exact hgc.writable (4 + j) (by omega))
  have hf1 := MemFrame.write mem .w64 (slot.address + 8) (unifiedCursorHead frames)
    (by rw [h8a]; simp [X86.Width.bytes]; omega)
  have hf2 := MemFrame.write m1 .w32 (slot.address + 4) (UInt64.ofNat (body.ctor.nobj - 1))
    (by rw [h4a]; simp [X86.Width.bytes]; omega)
  have hmf : MemFrame mem m2 (Span (slot.address.toNat + 4) 12) :=
    (hf1.mono (fun k hk => by unfold Span at hk ⊢; rw [h8a] at hk; simp [X86.Width.bytes] at hk; omega)).trans
      (hf2.mono (fun k hk => by unfold Span at hk ⊢; rw [h4a] at hk; simp [X86.Width.bytes] at hk; omega))
  have hnewCur : UnifiedPendingCursor addresses m2 slot.address (unifiedCursorHead frames)
      body slot.cls (.ctor 1) := by
    refine .ctor hkey hcls (by omega) hnobj hgc.layout hgc.arity hgc.scalar_values
      hgc.aligned hgc.nonzero hfit
      (fun j hj => by rw [hmf.readable, hmf.writable]; exact ⟨hgc.readable j (by omega), hgc.writable j (by omega)⟩)
      ?_ ?_ ?_ ?_ ?_
    · unfold loadWord
      have hsc := hgc.scan_load; unfold loadWord at hsc
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; rw [hmf.readable]; simpa using hgc.readable 0 (by omega))]
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; simpa using hgc.readable 0 (by omega))] at hsc
      have heq : m2.read .w8 slot.address = mem.read .w8 slot.address := by
        simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
        have : i = 0 := by simp [X86.Width.bytes] at hi; omega
        subst this; exact hmf.bytes _ (fun hsp => by unfold Span at hsp; simp at hsp; omega)
      rw [heq]; exact hsc
    · unfold loadWord
      have hcl := hgc.class_load; rw [← hcls] at hcl; unfold loadWord at hcl
      have h1a : (slot.address + 1).toNat = slot.address.toNat + 1 := by
        simpa using addr_toNat (a := slot.address) (i := 1) (by omega)
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; rw [hmf.readable]; simpa using hgc.readable 1 (by omega))]
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; simpa using hgc.readable 1 (by omega))] at hcl
      have heq : m2.read .w8 (slot.address + 1) = mem.read .w8 (slot.address + 1) := by
        simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
        have : i = 0 := by simp [X86.Width.bytes] at hi; omega
        subst this
        exact hmf.bytes _ (fun hsp => by
          unfold Span at hsp; rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero, h1a] at hsp; omega)
      rw [heq]; exact hcl
    · unfold loadWord
      rw [read?_ok (fun j hj => by
        have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
        rw [hmf.readable, cell_offset4]; exact hgc.readable (4 + j) (by omega))]
      have hrw := X86.MemWord.read_write_same m1 .w32 (slot.address + 4) (UInt64.ofNat (body.ctor.nobj - 1))
      simp only [m2, hrw, truncate_of_lt (show (UInt64.ofNat (body.ctor.nobj - 1)).toNat < 2 ^ X86.Width.w32.bits by
        rw [u64_toNat_ofNat_lt (by unfold Rt.maxFields at hnle; omega)]
        change _ < 2 ^ 32; unfold Rt.maxFields at hnle; omega)]
    · have hlink1 : WordAt m1 (slot.address + 8) (unifiedCursorHead frames) :=
        wordAt_write64 (fun j hj => by
          have hja : slot.address + 8 + UInt64.ofNat j = slot.address + UInt64.ofNat (8 + j) := by
            apply UInt64.toNat_inj.mp; rw [addr_toNat (by rw [h8a]; omega), h8a, addr_toNat (by omega)]; omega
          rw [hja]; exact hgc.readable (8 + j) (by omega))
      exact hf2.wordAt hlink1 (by rw [h8a]; omega)
        (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [h8a] at h1; simp [X86.Width.bytes] at hsp; omega)
    · intro j v hj hj1 hjlt
      obtain ⟨w, hvw, hat⟩ := hgc.scanned hj hjlt
      have hjlen : j < body.fields.length := (List.getElem?_eq_some_iff.mp hj).1
      have hja : (slot.address + UInt64.ofNat (8 + 8 * j)).toNat = slot.address.toNat + (8 + 8 * j) :=
        addr_toNat (by omega)
      exact ⟨w, hvw, hmf.wordAt hat (by rw [hja]; omega)
        (fun x h1 h2 hsp => by unfold Span at hsp; rw [hja] at h1; omega)⟩
  have hrefs : ∀ k, refsIn k (first :: body.fields.drop 1) = refsIn k body.fields := fun k => by
    cases hfs : body.fields with
    | nil => rw [hfs] at hfirst; simp at hfirst
    | cons v vs =>
      rw [hfs] at hfirst; simp at hfirst; subst hfirst; simp
  obtain ⟨hinv', hprot, htagP⟩ := detach_invariant h hc hidx hsk ha (newKind := .ctor 1) (child := first)
    rfl rfl h16 hrefs hnewCur
  exact ⟨first, firstW, m2, _, setSlotKind_kept hidx (fun hk => by rw [hsk] at hk; cases hk),
    hfirst, hfw, hinv', hprot, htagP,
    h.reservedFrame_span (List.mem_of_getElem? hidx) (by rw [hsk]; intro h'; cases h') hmf (by omega),
    fun rest e he1 he2 =>
    decArr_step_ctor_detach hfn he1 he2 hptr hgc.count_load
      (by decide) (by decide) hgc.scan_load hnz hctor hfirstLoad hsub hw1 hw2 rest⟩

/-- Unique non-empty boxed array (`refs = 1`, `fields.length = n + 1`) at block 1:
detaches last element `n`, pushes `.arr n` frame onto parent chain, loops to block 1. -/
private theorem unified_step_array_detach {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {l : Nat} {body : Body} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external (some (.loc l)) frames
      context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn body))
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot) (hsk : slot.kind = .live l)
    (ha : addresses l = some slot.address)
    (hctor : body.ctor = Fir.arrInfo body.fields.length)
    (hne : 0 < body.fields.length)
    {cap : Nat} {xs : List Word}
    (hac : ArrCell mem slot.address 1 slot.cls cap .boxed xs)
    (hwords : ListRel (fun v w => valueWord addresses v = some w) body.fields xs) :
    ∃ last lastW mem' slots', ReservedKept slots slots' ∧
      let n := body.fields.length - 1
      body.fields[n]? = some last ∧ valueWord addresses last = some lastW ∧
      UnifiedReleaseInvariant (setCell heap l .dead) addresses mem' external (some last)
        (⟨l, slot.address, slot.cls, body, .arr n⟩ :: frames)
        context base bump limit slots' lists ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved (setCell heap l .dead) addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      ∀ (rest : List Frame) (e : Env),
        e[1]? = some slot.address → e[2]? = some (unifiedCursorHead frames) →
        ∃ e', e'[1]? = some lastW ∧ e'[2]? = some slot.address ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 1, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  let n := body.fields.length - 1
  have hlen : body.fields.length = n + 1 := by omega
  have hxlen : xs.length = n + 1 := by rw [← hwords.length_eq, hlen]
  have hs := hac.shell
  have h24 := hs.classBytes_ge_24
  have hfit := hs.fit
  have hcapFit : body.fields.length ≤ wordCapOfClass slot.cls := by
    have hc1 := hs.size_le; have hc2 := hs.cap_fit
    rw [ElemKind.boxed_capOfClass] at hc2; rw [hwords.length_eq]; omega
  have hbytes := (arrayBytes_eq_classBytes hs.cls_lo hs.cls_hi).1
  have hn60 : n + 1 < 2 ^ 60 := by
    have hcw := IxCC.Rt.Rc.classWords_le_max hs.cls_hi
    have hmc := IxCC.Rt.Rc.maxCellWords_eq
    unfold wordCapOfClass arrayHeaderWords at hcapFit
    omega
  have hnlt : n < body.fields.length := by omega
  obtain ⟨last, hlast⟩ : ∃ last, body.fields[n]? = some last :=
    ⟨body.fields[n]'hnlt, List.getElem?_eq_getElem hnlt⟩
  obtain ⟨lastW, hxsLast, hlw⟩ := hwords.get hlast
  have hxlast_eq : lastW = xs[n]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega)] at hxsLast
    exact (Option.some.inj hxsLast).symm
  have helem : loadWord mem .w64 .zero (slot.address + UInt64.ofNat (arrayPayloadOffset + 8 * n)) =
      some lastW := by
    rw [hxlast_eq]
    simpa [elemAddr, ElemKind.boxed_bytes] using hac.elem_load (j := n) (by omega)
  have hszLoad : loadWord mem .w64 .zero (slot.address + 8) = some (UInt64.ofNat (n + 1)) := by
    rw [← hxlen]; exact hs.size_load
  have h8a : (slot.address + 8).toNat = slot.address.toNat + 8 := hs.off8
  have h4a : (slot.address + 4).toNat = slot.address.toNat + 4 := countAddress (by omega)
  let m1 := mem.write .w64 (slot.address + 8) (unifiedCursorHead frames)
  let m2 := m1.write .w32 (slot.address + 4) (UInt64.ofNat n)
  have hw1 : mem.write? .w64 (slot.address + 8) (unifiedCursorHead frames) = .ok m1 :=
    hs.write_ok (off := 8) (w := .w64) (by simp [X86.Width.bytes]; omega) _
  have hw2 : m1.write? .w32 (slot.address + 4) (UInt64.ofNat n) = .ok m2 :=
    write?_ok (fun j hj => by
      have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
      simp only [m1, Memory.write]; rw [cell_offset4]; exact (hs.access (4 + j) (by omega)).2)
  have hf1 := MemFrame.write mem .w64 (slot.address + 8) (unifiedCursorHead frames)
    (by rw [h8a]; simp [X86.Width.bytes]; omega)
  have hf2 := MemFrame.write m1 .w32 (slot.address + 4) (UInt64.ofNat n)
    (by rw [h4a]; simp [X86.Width.bytes]; omega)
  have hmf : MemFrame mem m2 (Span (slot.address.toNat + 4) 12) :=
    (hf1.mono (fun k hk => by unfold Span at hk ⊢; rw [h8a] at hk; simp [X86.Width.bytes] at hk; omega)).trans
      (hf2.mono (fun k hk => by unfold Span at hk ⊢; rw [h4a] at hk; simp [X86.Width.bytes] at hk; omega))
  have hnewCur : UnifiedPendingCursor addresses m2 slot.address (unifiedCursorHead frames)
      body slot.cls (.arr n) := by
    refine .arr hctor hne hnlt hs.cls_lo hs.cls_hi hcapFit hs.aligned hs.nonzero hfit
      (fun j hj => by rw [hmf.readable, hmf.writable]; exact hs.access j hj)
      ?_ ?_ ?_ ?_ ?_
    · unfold loadWord
      have hsc := hs.scan_load; unfold loadWord at hsc
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; rw [hmf.readable]; simpa using (hs.access 0 (by omega)).1)]
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; simpa using (hs.access 0 (by omega)).1)] at hsc
      have heq : m2.read .w8 slot.address = mem.read .w8 slot.address := by
        simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
        have : i = 0 := by simp [X86.Width.bytes] at hi; omega
        subst this; exact hmf.bytes _ (fun hsp => by unfold Span at hsp; simp at hsp; omega)
      rw [heq]; exact hsc
    · unfold loadWord
      have hcl := hs.class_load; unfold loadWord at hcl
      have h1a : (slot.address + 1).toNat = slot.address.toNat + 1 := by
        simpa using addr_toNat (a := slot.address) (i := 1) (by omega)
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; rw [hmf.readable]; simpa using (hs.access 1 (by omega)).1)]
      rw [read?_ok (fun j hj => by
        have : j = 0 := by simp [X86.Width.bytes] at hj; omega
        subst this; simpa using (hs.access 1 (by omega)).1)] at hcl
      have heq : m2.read .w8 (slot.address + 1) = mem.read .w8 (slot.address + 1) := by
        simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
        have : i = 0 := by simp [X86.Width.bytes] at hi; omega
        subst this
        exact hmf.bytes _ (fun hsp => by
          unfold Span at hsp; rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero, h1a] at hsp; omega)
      rw [heq]; exact hcl
    · have hmaxC : n < 2 ^ 32 := by
        have hcw := IxCC.Rt.Rc.classWords_le_max hs.cls_hi
        have hmc := IxCC.Rt.Rc.maxCellWords_eq
        unfold wordCapOfClass arrayHeaderWords at hcapFit
        omega
      unfold loadWord
      rw [read?_ok (fun j hj => by
        have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
        rw [hmf.readable, cell_offset4]; exact (hs.access (4 + j) (by omega)).1)]
      have hrw := X86.MemWord.read_write_same m1 .w32 (slot.address + 4) (UInt64.ofNat n)
      simp only [m2, hrw, truncate_of_lt (show (UInt64.ofNat n).toNat < 2 ^ X86.Width.w32.bits by
        rw [u64_toNat_ofNat_lt (by omega)]; change _ < 2 ^ 32; omega)]
    · have hlink1 : WordAt m1 (slot.address + 8) (unifiedCursorHead frames) :=
        wordAt_write64 (fun j hj => by
          have hja : slot.address + 8 + UInt64.ofNat j = slot.address + UInt64.ofNat (8 + j) := by
            apply UInt64.toNat_inj.mp; rw [addr_toNat (by rw [h8a]; omega), h8a, addr_toNat (by omega)]; omega
          rw [hja]; exact (hs.access (8 + j) (by omega)).1)
      exact hf2.wordAt hlink1 (by rw [h8a]; omega)
        (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [h8a] at h1; simp [X86.Width.bytes] at hsp; omega)
    · intro j hj
      have hjf : j < body.fields.length := by omega
      have hfj : body.fields[j]? = some (body.fields[j]'hjf) := List.getElem?_eq_getElem hjf
      obtain ⟨w, hxw, hvw⟩ := hwords.get hfj
      have hweq : w = xs[j]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hxw; exact (Option.some.inj hxw).symm
      have hhat : WordAt mem (slot.address + UInt64.ofNat (arrayPayloadOffset + 8 * j)) w := by
        rw [hweq]; exact (hac.elems j (by omega)).toWordAt
      have hja : (slot.address + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat =
          slot.address.toNat + (arrayPayloadOffset + 8 * j) := addr_toNat (by omega)
      exact ⟨body.fields[j]'hjf, w, hfj, hvw, hmf.wordAt hhat (by rw [hja]; omega)
        (fun x h1 h2 hsp => by unfold Span at hsp; rw [hja] at h1; unfold arrayPayloadOffset at h1; omega)⟩
  have hsplit : body.fields = body.fields.take n ++ [last] := by
    have h1 := List.take_append_drop n body.fields
    have hdrop : body.fields.drop n = [last] := by
      have hdl : (body.fields.drop n).length = 1 := by simp; omega
      cases hd : body.fields.drop n with
      | nil => rw [hd] at hdl; simp at hdl
      | cons x xs' =>
        rw [hd] at hdl; simp at hdl
        subst hdl
        have hx0 : body.fields[n]? = some x := by
          have := congrArg (·[0]?) hd
          simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
          exact this
        rw [hlast] at hx0; cases hx0; rfl
    rw [← hdrop]; exact h1.symm
  have hrefs : ∀ k, refsIn k (last :: body.fields.take n) = refsIn k body.fields := fun k => by
    have hs' := congrArg (refsIn k) hsplit
    simp only [refsIn_append, refsIn] at hs' ⊢; omega
  obtain ⟨hinv', hprot, htagP⟩ := detach_invariant h hc hidx hsk ha (newKind := .arr n) (child := last)
    rfl rfl (by omega) hrefs hnewCur
  exact ⟨last, lastW, m2, _, setSlotKind_kept hidx (fun hk => by rw [hsk] at hk; cases hk),
    hlast, hlw, hinv', hprot, htagP,
    h.reservedFrame_span (List.mem_of_getElem? hidx) (by rw [hsk]; intro h'; cases h') hmf (by omega),
    fun rest e he1 he2 =>
    decArr_step_array_detach hfn he1 he2 hs.pointer_branch hs.count_load hs.rc_not_slt_zero
      (by decide) hs.scan_load (by decide) (by decide) hszLoad hn60 helem hw1 hw2 rest⟩

/-- Helper: advance the head pending frame's `kind` at block 6 → block 1 by writing `newRem`
at `f.address + 4`. -/
private theorem advance_frame_invariant
    {heap : Heap nc} {addresses : AddressMap} {mem m1 : Memory} {external : Nat → Nat}
    {f : UnifiedCursorFrame} {tail : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external none (f :: tail)
      context base bump limit slots lists)
    {slot : Slot} {idx : Nat} (hidx : slots[idx]? = some slot)
    (ha : slot.address = f.address) (hcls : slot.cls = f.cls)
    (hpk : slot.kind = .pending f.location f.suffix (unifiedCursorHead tail))
    {newKind : UnifiedCursorKind} {child : RVal} {newRem : Nat}
    (hm1 : m1 = mem.write .w32 (f.address + 4) (UInt64.ofNat newRem))
    (h16 : 16 ≤ classBytes f.cls)
    (hrefs : ∀ k, refsIn k (child :: ({ f with kind := newKind } : UnifiedCursorFrame).suffix) =
      refsIn k f.suffix)
    (hnewCur : UnifiedPendingCursor addresses m1 f.address (unifiedCursorHead tail)
      f.original f.cls newKind) :
    let nf : UnifiedCursorFrame := { f with kind := newKind }
    UnifiedReleaseInvariant heap addresses m1 external (some child) (nf :: tail)
      context base bump limit
      (setSlotKind slots idx slot (.pending f.location nf.suffix (unifiedCursorHead tail))) lists ∧
    ProtectedFrame mem m1 context base bump ∧
    LiveTagPreserved heap addresses mem m1 := by
  intro nf
  have hsm : slot ∈ slots := List.mem_of_getElem? hidx
  have hv := h.slot_valid slot hsm
  have hb := h.bounds
  have hcf := h.context_fit
  have hcb := h.context_before
  have h4a : (f.address + 4).toNat = f.address.toNat + 4 := countAddress (by rw [← ha]; rw [← hcls] at h16; omega)
  have hmf : MemFrame mem m1 (Span (f.address.toNat + 4) 4) := by
    rw [hm1]
    exact (MemFrame.write mem .w32 (f.address + 4) (UInt64.ofNat newRem)
      (by rw [h4a]; simp [X86.Width.bytes]; rw [← ha]; omega)).mono
      (fun k hk => by unfold Span at hk ⊢; rw [h4a] at hk; simp [X86.Width.bytes] at hk; omega)
  have hprot : ProtectedFrame mem m1 context base bump := by
    rw [hm1, ← ha]
    exact slot_write_protected h hsm mem (off := 4) (w := .w32) (UInt64.ofNat newRem)
      (by simp [X86.Width.bytes]; rw [hcls]; omega)
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ Span (f.address.toNat + 4) 4 k := by
    intro s hs hne' k hk1 hk2 hsp
    unfold Span at hsp
    rw [← ha] at hsp
    have h8 := h.slot_bytes_pos hsm
    rcases h.slot_disjoint_of_ne hs hsm hne' with hd | hd <;> omega
  let newKindSlot := SlotKind.pending f.location nf.suffix (unifiedCursorHead tail)
  refine ⟨{
    balance := fun k => by
      have hb' := h.balance k
      have hrk := hrefs k
      dsimp only [nf]
      simp only [Option.toList_none, List.nil_append, Option.toList_some, List.cons_append,
        unifiedCursorTokens, List.map_cons, List.flatten_cons, refsIn_append, refsIn] at hb' hrk ⊢
      omega
    fields_live := h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid (h.slot_valid slot hsm)
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        exact ⟨r, b, hcl, hal, hlc.frame hmf (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
      have hne : s ≠ slot := fun e => by subst e; rw [hpk] at hlk; cases hlk
      exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk' => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp only [SlotKind.pending.injEq] at hpk'
        obtain ⟨rfl, _, _⟩ := hpk'
        exact h.cursors.1
      · exact h.slot_pending s hso loc suf pred hpk'
    cursors := by
      refine ⟨h.cursors.1, hnewCur, ?_⟩
      exact h.cursors.2.2.frame hmf (fun g hg => by
        obtain ⟨earlier, tl, heq⟩ := List.append_of_mem hg
        obtain ⟨sg, hsg, ha', hc', hpk'⟩ := h.cursors_placed (f :: earlier) g tl (by simp [heq])
        have hne : sg.address ≠ slot.address := fun e => by
          have hnd := List.nodup_cons.mp h.cursor_distinct
          have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
            List.mem_map.mpr ⟨g, hg, rfl⟩
          rw [← ha', e, ha] at hmem
          exact hnd.1 hmem
        rw [← ha', ← hc']; exact hdisj_other sg hsg hne)
    cursor_distinct := by simpa [nf] using h.cursor_distinct
    cursors_placed := fun earlier g tl heq => by
      cases earlier with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨{ slot with kind := newKindSlot }, setSlotKind_mem_self hidx, ha, hcls, rfl⟩
      | cons e0 er =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨_, heq'⟩ := heq
        obtain ⟨sg, hsg, ha', hc', hpk'⟩ := h.cursors_placed (f :: er) g tl (by simp [heq'])
        have hne : sg ≠ slot := fun e => by
          subst e
          have hnd := List.nodup_cons.mp h.cursor_distinct
          have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
            List.mem_map.mpr ⟨g, by rw [heq']; simp, rfl⟩
          rw [← ha', ha] at hmem
          exact hnd.1 hmem
        exact ⟨sg, setSlotKind_mem_other hidx hsg hne, ha', hc', hpk'⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk
          simp only [SlotKind.pending.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          exact ⟨[], nf, tail, rfl, rfl, ha.symm, hcls, rfl, rfl⟩
        · rintro ⟨earlier, g, tl, heq, rfl, ha', _, rfl, rfl⟩
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq; rfl
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            have hnd := List.nodup_cons.mp h.cursor_distinct
            have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
              List.mem_map.mpr ⟨g, by rw [heq']; simp, rfl⟩
            rw [ha', ha] at hmem
            exact absurd hmem hnd.1
      · constructor
        · intro hpk'
          obtain ⟨earlier, g, tl, heq, hl', ha', hc', hsuf', hpr'⟩ := (h.pending_exact s hso loc suf pred).mp hpk'
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact absurd (ha'.symm.trans ha.symm) hne
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            exact ⟨nf :: er, g, tl, by simp [heq'], hl', ha', hc', hsuf', hpr'⟩
        · rintro ⟨earlier, g, tl, heq, hl', ha', hc', hsuf', hpr'⟩
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact absurd (ha'.symm.trans ha.symm) hne
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            exact (h.pending_exact s hso loc suf pred).mpr ⟨f :: er, g, tl, by simp [heq'], hl', ha', hc', hsuf', hpr'⟩
    free_exact := fun s hs => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · constructor
        · intro hk; simp at hk
        · intro hm
          have hfk := (h.free_exact slot hsm).mpr hm
          rw [hpk] at hfk; cases hfk
      · exact h.free_exact s hso
    free_distinct := h.free_distinct
    free_placed := fun c a ha' => by
      obtain ⟨sf, hsf, rfl, rfl, hfk⟩ := h.free_placed c a ha'
      have hne : sf ≠ slot := fun e => by subst e; rw [hpk] at hfk; cases hfk
      exact ⟨sf, setSlotKind_mem_other hidx hsf hne, rfl, rfl, hfk⟩
    free_chains := h.freeChains_frame hmf (fun s hs hfk k hk1 hk2 hsp => by
      have hne : s.address ≠ slot.address := fun e => by
        have := h.slot_unique_by_address hs hsm e; subst this; rw [hfk] at hpk; cases hpk
      have h8 := h.slot_bytes_pos hs
      exact hdisj_other s hs hne k hk1 (by omega) hsp)
    free_heads := h.freeHeads_frame hmf (fun k hk1 hk2 hsp => by
      unfold Span at hsp; rw [← ha] at hsp; omega)
    head_writable := fun c hc1 hc2 j hj => by rw [hmf.writable]; exact h.head_writable c hc1 hc2 j hj
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }, hprot, LiveTagPreserved.of_same_live h (fun _ r m b hc => ⟨r, m, b, hc⟩) hmf
      (fun s hs loc hsk' x hx1 hx2 => by
        have hneA : s.address ≠ slot.address := fun e => by
          have := h.slot_unique_by_address hs hsm e; subst this; rw [hsk'] at hpk; cases hpk
        have h8 := h.slot_bytes_pos hs
        exact hdisj_other s hs hneA x (by omega) (by omega))⟩

/-- Continue at block 6 on a suspended constructor with `visited < nobj`:
dispatches field `visited` and moves to block 1. -/
private theorem unified_step_ctor_next {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {f : UnifiedCursorFrame} {tail : List UnifiedCursorFrame} {visited : Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external none (f :: tail)
      context base bump limit slots lists)
    (hkind : f.kind = .ctor visited) (hlt : visited < f.original.ctor.nobj) :
    ∃ child childW mem' slots', ReservedKept slots slots' ∧
      f.original.fields[visited]? = some child ∧ valueWord addresses child = some childW ∧
      UnifiedReleaseInvariant heap addresses mem' external (some child)
        ({ f with kind := .ctor (visited + 1) } :: tail)
        context base bump limit slots' lists ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      ∀ (rest : List Frame) (e : Env), e[8]? = some f.address →
        ∃ e', e'[1]? = some childW ∧ e'[2]? = some f.address ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 6, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  have hcur := h.cursors.2.1
  rw [hkind] at hcur
  cases hcur with
  | ctor hkey hcls hpos hle hlay harity hsc hal hnz hfit hacc hscan hcl hrem hlink hsuf =>
    have h16 : 16 ≤ classBytes f.cls := by rw [hcls]; exact (Gen.cellBytesOf_le hlay).1
    have hnle : f.original.ctor.nobj ≤ Rt.maxFields := (Gen.layoutOf_bounds hlay).2.1
    have hfl : visited < f.original.fields.length := by omega
    obtain ⟨child, hchild⟩ : ∃ child, f.original.fields[visited]? = some child :=
      ⟨f.original.fields[visited]'hfl, List.getElem?_eq_getElem hfl⟩
    obtain ⟨childW, hcw, hat⟩ := hsuf visited child hchild (Nat.le_refl _) hlt
    have hmore : Cond.holds .eq .w64 (UInt64.ofNat (f.original.ctor.nobj - visited)) 0 = false := by
      rw [show (0 : Word) = UInt64.ofNat 0 from rfl,
        cond_eq_ofNat .w64 (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega) (by decide)]
      simp; omega
    have hctor : Cond.holds .eq .w64 (UInt64.ofNat f.original.ctor.nobj) (UInt64.ofNat arrayScan) = false := by
      rw [cond_eq_ofNat .w64 (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega) (by decide)]
      unfold Rt.maxFields at hnle; unfold arrayScan; simp; omega
    have hidx : BinOp.eval .sub .w64 (UInt64.ofNat f.original.ctor.nobj)
        (UInt64.ofNat (f.original.ctor.nobj - visited)) = some (UInt64.ofNat visited) := by
      rw [binOp_sub_ofNat .w64 (by omega) (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega)]
      congr 2; omega
    have hfieldAddr : f.address + UInt64.ofNat visited * 8 + dispWord 8 =
        f.address + UInt64.ofNat (8 + 8 * visited) := by
      apply UInt64.toNat_inj.mp
      have h8f : 8 * (1 + f.original.fields.length) ≤ classBytes f.cls := by
        have := (Gen.cellBytesOf_le hlay).2.1; rw [hcls, harity]
        change _ ≤ Gen.cellBytesOf f.original.ctor; omega
      have hmul : (UInt64.ofNat visited * 8).toNat = visited * 8 := by
        rw [UInt64.toNat_mul, u64_toNat_ofNat_lt (by unfold Rt.maxFields at hnle; omega),
          show (8 : Word).toNat = 8 from rfl]
        exact Nat.mod_eq_of_lt (by unfold Rt.maxFields at hnle; omega)
      have hadd1 : (f.address + UInt64.ofNat visited * 8).toNat = f.address.toNat + visited * 8 := by
        rw [UInt64.toNat_add, hmul]; exact Nat.mod_eq_of_lt (by omega)
      have hdisp : (dispWord 8).toNat = 8 := by decide
      rw [UInt64.toNat_add, hadd1, hdisp, Nat.mod_eq_of_lt (by omega), addr_toNat (by omega)]
      omega
    have hfieldLoad : loadWord mem .w64 .zero (f.address + UInt64.ofNat visited * 8 + dispWord 8) = some childW := by
      rw [hfieldAddr]; exact wordAt_load64 hat
    have hsub : BinOp.eval .sub .w64 (UInt64.ofNat (f.original.ctor.nobj - visited)) 1 =
        some (UInt64.ofNat (f.original.ctor.nobj - (visited + 1))) := by
      rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
        binOp_sub_ofNat .w64 (by omega) (by simp only [X86.Width.bits]; unfold Rt.maxFields at hnle; omega)]
      congr 2
    let newRem := f.original.ctor.nobj - (visited + 1)
    let m1 := mem.write .w32 (f.address + 4) (UInt64.ofNat newRem)
    have hw : mem.write? .w32 (f.address + 4) (UInt64.ofNat newRem) = .ok m1 :=
      write?_ok (fun j hj => by
        have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
        rw [cell_offset4]; exact (hacc (4 + j) (by omega)).2)
    obtain ⟨slot, hsm, ha', hc', hpk'⟩ := h.cursors_placed [] f tail rfl
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
    have h4a : (f.address + 4).toNat = f.address.toNat + 4 := countAddress (by omega)
    have hmf := MemFrame.write mem .w32 (f.address + 4) (UInt64.ofNat newRem)
      (by rw [h4a]; simp [X86.Width.bytes]; omega)
    have hnewCur : UnifiedPendingCursor addresses m1 f.address (unifiedCursorHead tail)
        f.original f.cls (.ctor (visited + 1)) := by
      refine .ctor hkey hcls (by omega) hlt hlay harity hsc hal hnz hfit
        (fun j hj => by rw [hmf.readable, hmf.writable]; exact hacc j hj)
        ?_ ?_ ?_ ?_ ?_
      · unfold loadWord at hscan ⊢
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; rw [hmf.readable]; simpa using (hacc 0 (by omega)).1)]
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; simpa using (hacc 0 (by omega)).1)] at hscan
        have heq : m1.read .w8 f.address = mem.read .w8 f.address := by
          simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
          have : i = 0 := by simp [X86.Width.bytes] at hi; omega
          subst this; exact hmf.bytes _ (fun hsp => by unfold Span at hsp; rw [h4a] at hsp; simp at hsp; omega)
        rw [heq]; exact hscan
      · unfold loadWord at hcl ⊢
        have h1a : (f.address + 1).toNat = f.address.toNat + 1 := by
          simpa using addr_toNat (a := f.address) (i := 1) (by omega)
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; rw [hmf.readable]; simpa using (hacc 1 (by omega)).1)]
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; simpa using (hacc 1 (by omega)).1)] at hcl
        have heq : m1.read .w8 (f.address + 1) = mem.read .w8 (f.address + 1) := by
          simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
          have : i = 0 := by simp [X86.Width.bytes] at hi; omega
          subst this
          exact hmf.bytes _ (fun hsp => by
            unfold Span at hsp; rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero, h1a, h4a] at hsp; omega)
        rw [heq]; exact hcl
      · unfold loadWord
        rw [read?_ok (fun j hj => by
          have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
          rw [hmf.readable, cell_offset4]; exact (hacc (4 + j) (by omega)).1)]
        have hrw := X86.MemWord.read_write_same mem .w32 (f.address + 4) (UInt64.ofNat newRem)
        simp only [m1, hrw, truncate_of_lt (show (UInt64.ofNat newRem).toNat < 2 ^ X86.Width.w32.bits by
          rw [u64_toNat_ofNat_lt (by unfold Rt.maxFields at hnle; omega)]
          change _ < 2 ^ 32; unfold Rt.maxFields at hnle; omega)]
        rfl
      · have h8a : (f.address + 8).toNat = f.address.toNat + 8 := by
          simpa using addr_toNat (a := f.address) (i := 8) (by omega)
        exact hmf.wordAt hlink (by rw [h8a]; omega)
          (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [h8a] at h1; simp [X86.Width.bytes] at hsp; omega)
      · intro j v hj hjv hjlt
        obtain ⟨w, hvw, hat'⟩ := hsuf j v hj (by omega) hjlt
        have h8f : 8 * (1 + f.original.fields.length) ≤ classBytes f.cls := by
          have := (Gen.cellBytesOf_le hlay).2.1; rw [hcls, harity]
          change _ ≤ Gen.cellBytesOf f.original.ctor; omega
        have hjlen : j < f.original.fields.length := (List.getElem?_eq_some_iff.mp hj).1
        have hja : (f.address + UInt64.ofNat (8 + 8 * j)).toNat = f.address.toNat + (8 + 8 * j) :=
          addr_toNat (by omega)
        exact ⟨w, hvw, hmf.wordAt hat' (by rw [hja]; omega)
          (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [hja] at h1; simp [X86.Width.bytes] at hsp; omega)⟩
    have hrefs : ∀ k, refsIn k (child :: ({ f with kind := .ctor (visited + 1) } : UnifiedCursorFrame).suffix) =
        refsIn k f.suffix := fun k => by
      simp only [UnifiedCursorFrame.suffix, hkind]
      have hdrop : f.original.fields.drop visited = child :: f.original.fields.drop (visited + 1) :=
        List.drop_eq_getElem_cons hfl |>.trans (by
          have : f.original.fields[visited]'hfl = child := Option.some.inj ((List.getElem?_eq_getElem hfl).symm.trans hchild)
          rw [this])
      rw [hdrop]
    have hres : ReservedFrame slots mem m1 := h.reservedFrame_of hmf (fun k hk => by
      have hA := congrArg UInt64.toNat ha'
      have hC := congrArg classBytes hc'
      unfold Span at hk; rw [h4a] at hk; simp only [X86.Width.bytes] at hk
      exact .inl ⟨slots[idx], List.getElem_mem hidxLt, (fun h' => by rw [hpk'] at h'; cases h'),
        (by omega), (by omega)⟩)
    obtain ⟨hinv', hprot, htagP⟩ := advance_frame_invariant h (List.getElem?_eq_getElem hidxLt)
      ha' hc' hpk' (newKind := .ctor (visited + 1)) (child := child) (newRem := newRem)
      rfl h16 hrefs hnewCur
    exact ⟨child, childW, m1, _,
      setSlotKind_kept (List.getElem?_eq_getElem hidxLt) (fun hk => by rw [hpk'] at hk; cases hk), hchild, hcw, hinv', hprot, htagP, hres,
      fun rest e he8 =>
      decArr_step_ctor_next hfn he8 hnz hrem hscan hmore hctor hidx hfieldLoad hsub hw rest⟩

/-- Continue at block 6 on a suspended boxed array with `rem = r + 1`:
dispatches element `r` and moves to block 1. -/
private theorem unified_step_array_next {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {f : UnifiedCursorFrame} {tail : List UnifiedCursorFrame} {r : Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external none (f :: tail)
      context base bump limit slots lists)
    (hkind : f.kind = .arr (r + 1)) :
    ∃ child childW mem' slots', ReservedKept slots slots' ∧
      f.original.fields[r]? = some child ∧ valueWord addresses child = some childW ∧
      UnifiedReleaseInvariant heap addresses mem' external (some child)
        ({ f with kind := .arr r } :: tail)
        context base bump limit slots' lists ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      ∀ (rest : List Frame) (e : Env), e[8]? = some f.address →
        ∃ e', e'[1]? = some childW ∧ e'[2]? = some f.address ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 6, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 1, pos := 0, env := e' } :: rest)) := by
  have hcur := h.cursors.2.1
  rw [hkind] at hcur
  cases hcur with
  | arr hctor hne hlt hclsLo hclsHi hcap hal hnz hfit hacc hscan hcl hrem hlink hsuf =>
    have h24 : 24 ≤ classBytes f.cls := by
      have := classWords_ge_three hclsLo hclsHi; unfold classBytes; omega
    have hbytes := (arrayBytes_eq_classBytes hclsLo hclsHi).1
    have hr32 : r + 1 < 2 ^ 32 := by
      have hcw := IxCC.Rt.Rc.classWords_le_max hclsHi
      have hmc := IxCC.Rt.Rc.maxCellWords_eq
      unfold wordCapOfClass arrayHeaderWords at hcap; omega
    obtain ⟨child, childW, hchild, hcw, hat⟩ := hsuf r (by omega)
    let m1 := mem.write .w32 (f.address + 4) (UInt64.ofNat r)
    have hw : mem.write? .w32 (f.address + 4) (UInt64.ofNat r) = .ok m1 :=
      write?_ok (fun j hj => by
        have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
        rw [cell_offset4]; exact (hacc (4 + j) (by omega)).2)
    obtain ⟨slot, hsm, ha', hc', hpk'⟩ := h.cursors_placed [] f tail rfl
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
    have h4a : (f.address + 4).toNat = f.address.toNat + 4 := countAddress (by omega)
    have hmf := MemFrame.write mem .w32 (f.address + 4) (UInt64.ofNat r)
      (by rw [h4a]; simp [X86.Width.bytes]; omega)
    have hnewCur : UnifiedPendingCursor addresses m1 f.address (unifiedCursorHead tail)
        f.original f.cls (.arr r) := by
      refine .arr hctor hne (by omega) hclsLo hclsHi hcap hal hnz hfit
        (fun j hj => by rw [hmf.readable, hmf.writable]; exact hacc j hj)
        ?_ ?_ ?_ ?_ ?_
      · unfold loadWord at hscan ⊢
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; rw [hmf.readable]; simpa using (hacc 0 (by omega)).1)]
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; simpa using (hacc 0 (by omega)).1)] at hscan
        have heq : m1.read .w8 f.address = mem.read .w8 f.address := by
          simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
          have : i = 0 := by simp [X86.Width.bytes] at hi; omega
          subst this; exact hmf.bytes _ (fun hsp => by unfold Span at hsp; rw [h4a] at hsp; simp at hsp; omega)
        rw [heq]; exact hscan
      · unfold loadWord at hcl ⊢
        have h1a : (f.address + 1).toNat = f.address.toNat + 1 := by
          simpa using addr_toNat (a := f.address) (i := 1) (by omega)
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; rw [hmf.readable]; simpa using (hacc 1 (by omega)).1)]
        rw [read?_ok (fun j hj => by
          have : j = 0 := by simp [X86.Width.bytes] at hj; omega
          subst this; simpa using (hacc 1 (by omega)).1)] at hcl
        have heq : m1.read .w8 (f.address + 1) = mem.read .w8 (f.address + 1) := by
          simp only [Memory.read]; apply X86.Memory.readLittle_congr; intro i hi
          have : i = 0 := by simp [X86.Width.bytes] at hi; omega
          subst this
          exact hmf.bytes _ (fun hsp => by
            unfold Span at hsp; rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero, h1a, h4a] at hsp; omega)
        rw [heq]; exact hcl
      · unfold loadWord
        rw [read?_ok (fun j hj => by
          have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
          rw [hmf.readable, cell_offset4]; exact (hacc (4 + j) (by omega)).1)]
        have hrw := X86.MemWord.read_write_same mem .w32 (f.address + 4) (UInt64.ofNat r)
        simp only [m1, hrw, truncate_of_lt (show (UInt64.ofNat r).toNat < 2 ^ X86.Width.w32.bits by
          rw [u64_toNat_ofNat_lt (by omega)]; change _ < 2 ^ 32; omega)]
      · have h8a : (f.address + 8).toNat = f.address.toNat + 8 := by
          simpa using addr_toNat (a := f.address) (i := 8) (by omega)
        exact hmf.wordAt hlink (by rw [h8a]; omega)
          (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [h8a] at h1; simp [X86.Width.bytes] at hsp; omega)
      · intro j hj
        obtain ⟨v, w, hfj, hvw, hat'⟩ := hsuf j (by omega)
        have hja : (f.address + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat =
            f.address.toNat + (arrayPayloadOffset + 8 * j) := addr_toNat (by omega)
        exact ⟨v, w, hfj, hvw, hmf.wordAt hat' (by rw [hja]; omega)
          (fun x h1 h2 hsp => by unfold Span at hsp; rw [h4a] at hsp; rw [hja] at h1; unfold arrayPayloadOffset at h1; simp [X86.Width.bytes] at hsp; omega)⟩
    have htake : f.original.fields.take (r + 1) = f.original.fields.take r ++ [child] := by
      have hrlen : r < f.original.fields.length := by omega
      rw [List.take_add_one, hchild]; simp
    have hrefs : ∀ k, refsIn k (child :: ({ f with kind := .arr r } : UnifiedCursorFrame).suffix) =
        refsIn k f.suffix := fun k => by
      simp only [UnifiedCursorFrame.suffix, hkind, htake, refsIn_append, refsIn]; omega
    have hres : ReservedFrame slots mem m1 := h.reservedFrame_of hmf (fun k hk => by
      have hA := congrArg UInt64.toNat ha'
      have hC := congrArg classBytes hc'
      unfold Span at hk; rw [h4a] at hk; simp only [X86.Width.bytes] at hk
      exact .inl ⟨slots[idx], List.getElem_mem hidxLt, (fun h' => by rw [hpk'] at h'; cases h'),
        (by omega), (by omega)⟩)
    obtain ⟨hinv', hprot, htagP⟩ := advance_frame_invariant h (List.getElem?_eq_getElem hidxLt)
      ha' hc' hpk' (newKind := .arr r) (child := child) (newRem := r)
      rfl (by omega) hrefs hnewCur
    exact ⟨child, childW, m1, _,
      setSlotKind_kept (List.getElem?_eq_getElem hidxLt) (fun hk => by rw [hpk'] at hk; cases hk), hchild, hcw, hinv', hprot, htagP, hres,
      fun rest e he8 =>
      decArr_step_array_next hfn he8 hnz hrem (by omega) hscan (wordAt_load64 hat) hw rest⟩

/-- Continue at block 6 on a finished parent (`.ctor nobj` or `.arr 0`):
recycles the cell onto its class's free list and resumes `tail`. -/
private theorem unified_step_recycle {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {f : UnifiedCursorFrame} {tail : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external none (f :: tail)
      context base bump limit slots lists)
    (hdone : f.kind = .ctor f.original.ctor.nobj ∨ f.kind = .arr 0) :
    ∃ mem' slots' lists', ReservedKept slots slots' ∧
      UnifiedReleaseInvariant heap addresses mem' external none tail
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap addresses mem mem' ∧
      ReservedFrame slots mem mem' ∧
      (∀ k, refsIn k f.suffix = 0) ∧
      ∀ (rest : List Frame) (e : Env), e[8]? = some f.address →
        ∃ e', e'[8]? = some (unifiedCursorHead tail) ∧
          Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := 6, pos := 0, env := e } :: rest)) 1
            (State.mk mem' context ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have hcur := h.cursors.2.1
  obtain ⟨slot, hsm, ha', hc', hpk'⟩ := h.cursors_placed [] f tail rfl
  obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
  have hidx := List.getElem?_eq_getElem hidxLt
  obtain ⟨scanW, hnz, hrem, hscan, hclsL, hpredL, hacc, hsufZero⟩ :
      ∃ scanW, f.address ≠ 0 ∧
        loadWord mem .w32 .zero (f.address + 4) = some 0 ∧
        loadWord mem .w8 .zero f.address = some scanW ∧
        loadWord mem .w8 .zero (f.address + 1) = some (UInt64.ofNat f.cls) ∧
        loadWord mem .w64 .zero (f.address + 8) = some (unifiedCursorHead tail) ∧
        (∀ j < 8, mem.readable (f.address + UInt64.ofNat j) = true ∧
          mem.writable (f.address + UInt64.ofNat j) = true) ∧
        (∀ k, refsIn k f.suffix = 0) := by
    rcases hdone with hk | hk
    · rw [hk] at hcur
      cases hcur with
      | ctor _ hcls _ _ hlay _ hsc _ hnz _ hacc hscan hcl hrem hlink _ =>
        have h16 : 16 ≤ classBytes f.cls := by rw [hcls]; exact (Gen.cellBytesOf_le hlay).1
        refine ⟨_, hnz, by simpa using hrem, hscan, hcl, wordAt_load64 hlink,
          fun j hj => hacc j (by omega), ?_⟩
        intro k
        have hall : ∀ v ∈ f.original.fields.drop f.original.ctor.nobj, ∃ n, v = .lit (.nat n) := by
          intro v hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [List.getElem_drop]
          have hlt : f.original.ctor.nobj + j < f.original.fields.length := by simp at hj; omega
          exact hsc (f.original.ctor.nobj + j) _ (List.getElem?_eq_getElem hlt) (by omega)
        simp only [UnifiedCursorFrame.suffix, hk]
        clear hrem hscan hcl hlink hacc
        generalize f.original.fields.drop f.original.ctor.nobj = fs at hall ⊢
        induction fs with
        | nil => rfl
        | cons v vs ih =>
          obtain ⟨n, rfl⟩ := hall v List.mem_cons_self
          simp [refsIn, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]
    · rw [hk] at hcur
      cases hcur with
      | arr _ _ _ hclsLo hclsHi _ _ hnz _ hacc hscan hcl hrem hlink _ =>
        have h24 : 24 ≤ classBytes f.cls := by
          have := classWords_ge_three hclsLo hclsHi; unfold classBytes; omega
        refine ⟨_, hnz, hrem, hscan, hcl, wordAt_load64 hlink,
          fun j hj => hacc j (by omega), fun k => by simp [UnifiedCursorFrame.suffix, hk, refsIn]⟩
  have haccSlot : ∀ j < 8, mem.readable (slots[idx].address + UInt64.ofNat j) = true ∧
      mem.writable (slots[idx].address + UInt64.ofNat j) = true := by rw [ha']; exact hacc
  obtain ⟨hhead, hw1, hw2, hprot, hfr, hfex, hfdis, hfpl, hfch, hfhd, hfwr⟩ :=
    recycle_slot_frame h hidx (by rw [hpk']; intro h'; cases h') haccSlot
  have hcb := h.context_before
  have hcf := h.context_fit
  have hv := h.slot_valid slots[idx] (List.getElem_mem hidxLt)
  have hhn := Gen.freeHead_toNat hcf hv.2.1
  have hdisj_other : ∀ s ∈ slots, s.address ≠ slots[idx].address →
      ∀ k, s.address.toNat ≤ k → k < s.address.toNat + classBytes s.cls →
        ¬ ((slots[idx].address.toNat ≤ k ∧ k < slots[idx].address.toNat + 8) ∨
           ((freeHeadAddress context (UInt64.ofNat slots[idx].cls)).toNat ≤ k ∧
            k < (freeHeadAddress context (UInt64.ofNat slots[idx].cls)).toNat + 8)) := by
    intro s hs hne' k hk1 hk2 hsp
    have hvs := h.slot_valid s hs
    have h8 := h.slot_bytes_pos (List.getElem_mem hidxLt)
    rcases hsp with hsp | hsp
    · rcases h.slot_disjoint_of_ne hs (List.getElem_mem hidxLt) hne' with hd | hd <;> omega
    · omega
  have htagP : LiveTagPreserved heap addresses mem _ :=
    LiveTagPreserved.of_same_live h (fun _ r m b hc => ⟨r, m, b, hc⟩) hfr
      (fun s hs loc hsk' x hx1 hx2 => by
        have hneA : s.address ≠ slots[idx].address := fun e => by
          have := h.slot_unique_by_address hs (List.getElem_mem hidxLt) e; subst this
          rw [hsk'] at hpk'; cases hpk'
        have h8 := h.slot_bytes_pos hs
        exact hdisj_other s hs hneA x (by omega) (by omega))
  refine ⟨_, setSlotKind slots idx slots[idx] .free,
    pushFree lists slots[idx].cls slots[idx].address,
    setSlotKind_kept hidx (fun hk => by rw [hpk'] at hk; cases hk), ?_, hprot, htagP,
    h.reservedFrame_push (List.getElem_mem hidxLt) (by rw [hpk']; intro h'; cases h') hfr, hsufZero,
    fun rest e he8 => by
      have hhead' := hhead; have hw1' := hw1; have hw2' := hw2
      rw [hc'] at hhead'
      rw [ha', hc'] at hw1' hw2'
      simpa [ha', hc'] using decArr_step_recycle hfn he8 hnz hrem hscan hclsL hpredL hhead' hw1' hw2' rest⟩
  refine {
    balance := fun k => by
      have hb' := h.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_cons,
        List.flatten_cons, refsIn_append, hsufZero k, Nat.zero_add] at hb' ⊢
      exact hb'
    fields_live := h.fields_live
    bounds := h.bounds
    slot_valid := setSlotKind_valid hidx h.slot_valid hv
    slot_disjoint := setSlotKind_disjoint hidx h.slot_disjoint
    slot_accounted := setSlotKind_accounted hidx h.slot_accounted
    slot_live := fun s hs loc hlk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · simp at hlk
      · obtain ⟨r, b, hcl, hal, hlc⟩ := h.slot_live s hso loc hlk
        exact ⟨r, b, hcl, hal, hlc.frame hfr (hdisj_other s hso hne)⟩
    placed := fun loc r m b hcl => by
      obtain ⟨rfl, s, hso, hlk⟩ := h.placed loc r m b hcl
      have hne : s ≠ slots[idx] := fun e => by subst e; rw [hpk'] at hlk; cases hlk
      exact ⟨rfl, s, setSlotKind_mem_other hidx hso hne, hlk⟩
    slot_pending := fun s hs loc suf pred hpk => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, _⟩
      · simp at hpk
      · exact h.slot_pending s hso loc suf pred hpk
    cursors := h.cursors.2.2.frame hfr (fun g hg => by
      obtain ⟨earlier, tl, heq⟩ := List.append_of_mem hg
      obtain ⟨sg, hsg, ha'', hc'', _⟩ := h.cursors_placed (f :: earlier) g tl (by simp [heq])
      have hne : sg.address ≠ slots[idx].address := fun e => by
        have hnd := List.nodup_cons.mp h.cursor_distinct
        have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
          List.mem_map.mpr ⟨g, hg, rfl⟩
        rw [← ha'', e, ha'] at hmem
        exact hnd.1 hmem
      rw [← ha'', ← hc'']; exact hdisj_other sg hsg hne)
    cursor_distinct := (List.nodup_cons.mp h.cursor_distinct).2
    cursors_placed := fun earlier g tl heq => by
      obtain ⟨sg, hsg, ha'', hc'', hpk''⟩ := h.cursors_placed (f :: earlier) g tl (by simp [heq])
      have hne : sg ≠ slots[idx] := fun e => by
        subst e
        have hnd := List.nodup_cons.mp h.cursor_distinct
        have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
          List.mem_map.mpr ⟨g, by rw [heq]; simp, rfl⟩
        rw [← ha'', ha'] at hmem
        exact hnd.1 hmem
      exact ⟨sg, setSlotKind_mem_other hidx hsg hne, ha'', hc'', hpk''⟩
    pending_exact := fun s hs loc suf pred => by
      rcases setSlotKind_mem_cases h hidx hs with rfl | ⟨hso, hne⟩
      · constructor
        · intro hk; cases hk
        · rintro ⟨earlier, g, tl, heq, _, ha'', _, _, _⟩
          have hnd := List.nodup_cons.mp h.cursor_distinct
          have hmem : g.address ∈ tail.map UnifiedCursorFrame.address :=
            List.mem_map.mpr ⟨g, by rw [heq]; simp, rfl⟩
          rw [ha'', ha'] at hmem
          exact absurd hmem hnd.1
      · constructor
        · intro hpk
          obtain ⟨earlier, g, tl, heq, hl', ha'', hc'', hsuf', hpr'⟩ := (h.pending_exact s hso loc suf pred).mp hpk
          cases earlier with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact absurd (ha''.symm.trans ha'.symm) hne
          | cons e0 er =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, heq'⟩ := heq
            exact ⟨er, g, tl, heq', hl', ha'', hc'', hsuf', hpr'⟩
        · rintro ⟨earlier, g, tl, heq, hl', ha'', hc'', hsuf', hpr'⟩
          exact (h.pending_exact s hso loc suf pred).mpr ⟨f :: earlier, g, tl, by simp [heq], hl', ha'', hc'', hsuf', hpr'⟩
    free_exact := hfex
    free_distinct := hfdis
    free_placed := hfpl
    free_chains := hfch
    free_heads := hfhd
    head_writable := hfwr
    context_lower := h.context_lower
    context_fit := h.context_fit
    context_before := h.context_before
  }

/-! ## Part D: Complete loop induction and top-level release theorems -/

private theorem decArr_loop_aux {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {addresses : AddressMap} {external : Nat → Nat} {context base bump limit : Word} :
    ∀ (m n : Nat) (heap : Heap nc) (mem : Memory) (current : Option RVal)
      (frames : List UnifiedCursorFrame) (slots : List Slot) (lists : Nat → List Word),
      mass heap ≤ m →
      2 * ((current.toList ++ unifiedCursorTokens frames).length + frames.length) +
        (if current.isSome then 0 else 1) ≤ n →
      UnifiedReleaseInvariant heap addresses mem external current frames
        context base bump limit slots lists →
      (∀ v, current = some v → ∃ w, valueWord addresses v = some w) →
      ∃ heap' mem' slots' lists' charges, ReservedKept slots slots' ∧
        dropAll heap (current.toList ++ unifiedCursorTokens frames) = some heap' ∧
        UnifiedReleaseInvariant heap' addresses mem' external none []
          context base bump limit slots' lists' ∧
        ProtectedFrame mem mem' context base bump ∧
        LiveTagPreserved heap' addresses mem mem' ∧
        ReservedFrame slots mem mem' ∧
        ∀ (rest : List Frame) (e : Env),
          (∀ v w, current = some v → valueWord addresses v = some w →
            e[1]? = some w ∧ e[2]? = some (unifiedCursorHead frames)) →
          (current = none → e[8]? = some (unifiedCursorHead frames)) →
          ∃ e', Sem.Star (semStep P)
            (State.mk mem context ({ fn, label := if current.isSome then 1 else 6, pos := 0, env := e } :: rest))
            charges
            (State.mk mem' context ({ fn, label := 10, pos := 0, env := e' } :: rest)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro heap mem current frames slots lists hm hn hinv hval
      cases current with
      | none =>
        cases frames with
        | nil =>
          exact ⟨heap, mem, slots, lists, 0, ReservedKept.refl slots, by simp [unifiedCursorTokens, dropAll], hinv,
            ProtectedFrame.refl mem context base bump, LiveTagPreserved.refl heap addresses mem,
            ReservedFrame.refl slots mem,
            fun rest e _ h6 => ⟨e, decArr_step_finish hfn (mem := mem) (context := context) (h6 rfl) rest⟩⟩
        | cons f tail =>
          cases hkind : f.kind with
          | ctor visited =>
            have hcur := hinv.cursors.2.1; rw [hkind] at hcur
            have hle : visited ≤ f.original.ctor.nobj := by cases hcur; assumption
            by_cases hdone : visited = f.original.ctor.nobj
            · subst hdone
              obtain ⟨mem', slots', lists', hk1, hinv', hprot, htag1, hres1, hsc, hstep⟩ :=
                unified_step_recycle hfn hinv (Or.inl hkind)
              have hn' : 2 * ((unifiedCursorTokens tail).length + tail.length) + 1 < n := by
                simp only [Option.toList_none, List.nil_append, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte, unifiedCursorTokens, List.map_cons, List.flatten_cons, List.length_append,
                  List.length_cons] at hn ⊢
                omega
              obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                ihn _ hn' heap mem' none tail slots' lists' hm (Nat.le_refl _) hinv'
                  (fun _ hc => by cases hc)
              have hdropEq : dropAll heap (unifiedCursorTokens (f :: tail)) =
                  dropAll heap (unifiedCursorTokens tail) := by
                apply dropAll_sameRefs (by simpa using hinv.balance)
                intro k
                simp only [unifiedCursorTokens, List.map_cons, List.flatten_cons, refsIn_append,
                  hsc k, Nat.zero_add]
              refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2,
                by simpa only [Option.toList_none, List.nil_append, hdropEq] using hdrop,
                hinv'', hprot.trans hprot',
                htag1.trans_drop (fun _ _ _ _ hc => dropAll_live_of_live hdrop hc) htag2,
                hres1.trans hk1 hres2,
                fun rest e _ h6 => ?_⟩
              obtain ⟨e', he8', hs1⟩ := hstep rest e (h6 rfl)
              obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc => by cases hc) (fun _ => he8')
              exact ⟨e'', hs1.trans hs2⟩
            · have hlt : visited < f.original.ctor.nobj := by omega
              obtain ⟨child, childW, mem', slots', hk1, hchild, hcw, hinv', hprot, htag1, hres1, hstep⟩ :=
                unified_step_ctor_next hfn hinv hkind hlt
              have hlenDrop : (f.original.fields.drop visited).length =
                  (f.original.fields.drop (visited + 1)).length + 1 := by
                have hfl : visited < f.original.fields.length := (List.getElem?_eq_some_iff.mp hchild).1
                simp; omega
              have hn' : 2 * (((some child).toList ++ unifiedCursorTokens ({ f with kind := .ctor (visited + 1) } :: tail)).length +
                  ({ f with kind := .ctor (visited + 1) } :: tail).length) + 0 < n := by
                simp only [Option.toList_none, List.nil_append, Option.toList_some, List.cons_append,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unifiedCursorTokens,
                  List.map_cons, List.flatten_cons, List.length_cons, List.length_append,
                  UnifiedCursorFrame.suffix, hkind] at hn ⊢
                omega
              obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                ihn _ hn' heap mem' (some child) ({ f with kind := .ctor (visited + 1) } :: tail)
                  slots' lists hm (Nat.le_refl _) hinv'
                  (fun v hv => by cases hv; exact ⟨childW, hcw⟩)
              have hdropEq : dropAll heap (unifiedCursorTokens (f :: tail)) =
                  dropAll heap (child :: unifiedCursorTokens ({ f with kind := .ctor (visited + 1) } :: tail)) := by
                apply dropAll_sameRefs (by simpa using hinv.balance)
                intro k
                have hfl : visited < f.original.fields.length := (List.getElem?_eq_some_iff.mp hchild).1
                have hdrop' : f.original.fields.drop visited = child :: f.original.fields.drop (visited + 1) :=
                  (List.drop_eq_getElem_cons hfl).trans (by
                    have : f.original.fields[visited]'hfl = child :=
                      Option.some.inj ((List.getElem?_eq_getElem hfl).symm.trans hchild)
                    rw [this])
                simp [unifiedCursorTokens, UnifiedCursorFrame.suffix, hkind, hdrop']
              refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2,
                by simpa only [Option.toList_none, List.nil_append, Option.toList_some,
                  List.cons_append, hdropEq] using hdrop,
                hinv'', hprot.trans hprot',
                htag1.trans_drop (fun _ _ _ _ hc => dropAll_live_of_live hdrop hc) htag2,
                hres1.trans hk1 hres2,
                fun rest e _ h6 => ?_⟩
              obtain ⟨e', he1', he2', hs1⟩ := hstep rest e (h6 rfl)
              obtain ⟨e'', hs2⟩ := hrest rest e' (fun v w hv hw' => by
                cases hv
                have : w = childW := Option.some.inj (hw'.symm.trans hcw)
                subst this; exact ⟨he1', he2'⟩) (fun hc => by cases hc)
              exact ⟨e'', hs1.trans hs2⟩
          | arr rem =>
            cases rem with
            | zero =>
              obtain ⟨mem', slots', lists', hk1, hinv', hprot, htag1, hres1, hsc, hstep⟩ :=
                unified_step_recycle hfn hinv (Or.inr hkind)
              have hn' : 2 * ((unifiedCursorTokens tail).length + tail.length) + 1 < n := by
                simp only [Option.toList_none, List.nil_append, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte, unifiedCursorTokens, List.map_cons, List.flatten_cons, List.length_append,
                  List.length_cons] at hn ⊢
                omega
              obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                ihn _ hn' heap mem' none tail slots' lists' hm (Nat.le_refl _) hinv'
                  (fun _ hc => by cases hc)
              have hdropEq : dropAll heap (unifiedCursorTokens (f :: tail)) =
                  dropAll heap (unifiedCursorTokens tail) := by
                apply dropAll_sameRefs (by simpa using hinv.balance)
                intro k
                simp only [unifiedCursorTokens, List.map_cons, List.flatten_cons, refsIn_append,
                  hsc k, Nat.zero_add]
              refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2,
                by simpa only [Option.toList_none, List.nil_append, hdropEq] using hdrop,
                hinv'', hprot.trans hprot',
                htag1.trans_drop (fun _ _ _ _ hc => dropAll_live_of_live hdrop hc) htag2,
                hres1.trans hk1 hres2,
                fun rest e _ h6 => ?_⟩
              obtain ⟨e', he8', hs1⟩ := hstep rest e (h6 rfl)
              obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc => by cases hc) (fun _ => he8')
              exact ⟨e'', hs1.trans hs2⟩
            | succ r =>
              obtain ⟨child, childW, mem', slots', hk1, hchild, hcw, hinv', hprot, htag1, hres1, hstep⟩ :=
                unified_step_array_next hfn hinv hkind
              have hfl : r < f.original.fields.length := (List.getElem?_eq_some_iff.mp hchild).1
              have htake : f.original.fields.take (r + 1) = f.original.fields.take r ++ [child] := by
                rw [List.take_add_one, hchild]; simp
              have hn' : 2 * (((some child).toList ++ unifiedCursorTokens ({ f with kind := .arr r } :: tail)).length +
                  ({ f with kind := .arr r } :: tail).length) + 0 < n := by
                simp only [Option.toList_none, List.nil_append, Option.toList_some, List.cons_append,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unifiedCursorTokens,
                  List.map_cons, List.flatten_cons, List.length_cons, List.length_append,
                  UnifiedCursorFrame.suffix, hkind, htake] at hn ⊢
                omega
              obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                ihn _ hn' heap mem' (some child) ({ f with kind := .arr r } :: tail)
                  slots' lists hm (Nat.le_refl _) hinv'
                  (fun v hv => by cases hv; exact ⟨childW, hcw⟩)
              have hdropEq : dropAll heap (unifiedCursorTokens (f :: tail)) =
                  dropAll heap (child :: unifiedCursorTokens ({ f with kind := .arr r } :: tail)) := by
                apply dropAll_sameRefs (by simpa using hinv.balance)
                intro k
                simp only [unifiedCursorTokens, List.map_cons, List.flatten_cons,
                  UnifiedCursorFrame.suffix, hkind, htake, refsIn_append, refsIn]
                omega
              refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2,
                by simpa only [Option.toList_none, List.nil_append, Option.toList_some,
                  List.cons_append, hdropEq] using hdrop,
                hinv'', hprot.trans hprot',
                htag1.trans_drop (fun _ _ _ _ hc => dropAll_live_of_live hdrop hc) htag2,
                hres1.trans hk1 hres2,
                fun rest e _ h6 => ?_⟩
              obtain ⟨e', he1', he2', hs1⟩ := hstep rest e (h6 rfl)
              obtain ⟨e'', hs2⟩ := hrest rest e' (fun v w hv hw' => by
                cases hv
                have : w = childW := Option.some.inj (hw'.symm.trans hcw)
                subst this; exact ⟨he1', he2'⟩) (fun hc => by cases hc)
              exact ⟨e'', hs1.trans hs2⟩
      | some v =>
        obtain ⟨w, hw⟩ := hval v rfl
        by_cases hvloc : ∃ l, v = .loc l
        · obtain ⟨l, rfl⟩ := hvloc
          have hdy : 0 < dynCount heap l := by
            have := hinv.balance l; simp [refsIn] at this; omega
          cases hc : heap.cell? l with
          | none => simp [dynCount, hc] at hdy
          | some c =>
            cases c with
            | dead => simp [dynCount, hc] at hdy
            | live rc mode body =>
              cases mode with
              | static => simp [dynCount, hc] at hdy
              | dyn =>
                cases rc with
                | zero => simp [dynCount, hc] at hdy
                | succ rc =>
                  cases rc with
                  | succ rc =>
                    obtain ⟨mem', hinv', hprot, htag1, hres1, hstep⟩ := unified_step_shared hfn hinv hc hw
                    have hmlt : mass (setCell heap l (.live (rc + 1) .dyn body)) < m :=
                      Nat.lt_of_lt_of_le (mass_dec_lt hc) hm
                    obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                      ihm _ hmlt _ _ mem' none frames slots lists (Nat.le_refl _) (Nat.le_refl _)
                        hinv' (fun _ hc' => by cases hc')
                    refine ⟨heap'', mem'', slots'', lists'', 0 + ch, hk2, ?_, hinv'',
                      hprot.trans hprot',
                      htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                      hres1.trans_same hres2,
                      fun rest e h1 _ => ?_⟩
                    · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                          some (setCell heap l (.live (rc + 1) .dyn body), unifiedCursorTokens frames) := by
                        simp [releaseOne, hc]
                      rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                      simpa using hdrop
                    · obtain ⟨he1, he2⟩ := h1 _ w rfl hw
                      obtain ⟨e', he8', hs1⟩ := hstep rest e he1 he2
                      obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc' => by cases hc') (fun _ => he8')
                      exact ⟨e'', hs1.trans hs2⟩
                  | zero =>
                    obtain ⟨_, slot, hsm, hsk, ha, hcell⟩ := hinv.live_slot hc
                    have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
                    subst hweq
                    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hsm
                    have hidx := List.getElem?_eq_getElem hidxLt
                    cases hcell with
                    | ctor hkey hcls hgc =>
                      cases hnobj : body.ctor.nobj with
                      | zero =>
                        obtain ⟨mem', slots', lists', hk1, hinv', hprot, htag1, hres1, hsc, hstep⟩ :=
                          unified_step_leaf hfn hinv hc hidx hsk ha hgc hcls hnobj
                        have hmlt : mass (setCell heap l .dead) < m :=
                          Nat.lt_of_lt_of_le (mass_free_lt hc) hm
                        obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                          ihm _ hmlt _ _ mem' none frames slots' lists' (Nat.le_refl _)
                            (Nat.le_refl _) hinv' (fun _ hc' => by cases hc')
                        have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ unifiedCursorTokens frames) =
                            dropAll (setCell heap l .dead) (unifiedCursorTokens frames) := by
                          apply dropAll_sameRefs (balance_free hc hinv.balance)
                          intro k; simp [refsIn_append, hsc k]
                        refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2, ?_, hinv'',
                          hprot.trans hprot',
                          htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                          hres1.trans hk1 hres2,
                          fun rest e h1 _ => ?_⟩
                        · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                              some (setCell heap l .dead, body.fields ++ unifiedCursorTokens frames) := by
                            simp [releaseOne, hc]
                          rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                          dsimp only; rw [hdropEq]; simpa using hdrop
                        · obtain ⟨he1, he2⟩ := h1 _ slots[idx].address rfl ha
                          obtain ⟨e', he8', hs1⟩ := hstep rest e he1 he2
                          obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc' => by cases hc') (fun _ => he8')
                          exact ⟨e'', hs1.trans hs2⟩
                      | succ nobj' =>
                        obtain ⟨first, firstW, mem', slots', hk1, hfirst, hfw, hinv', hprot, htag1, hres1, hstep⟩ :=
                          unified_step_ctor_detach hfn hinv hc hidx hsk ha hkey hgc hcls (by omega)
                        have hmlt : mass (setCell heap l .dead) < m :=
                          Nat.lt_of_lt_of_le (mass_free_lt hc) hm
                        obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                          ihm _ hmlt _ _ mem' (some first)
                            (⟨l, slots[idx].address, slots[idx].cls, body, .ctor 1⟩ :: frames)
                            slots' lists (Nat.le_refl _) (Nat.le_refl _) hinv'
                            (fun v hv => by cases hv; exact ⟨firstW, hfw⟩)
                        have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ unifiedCursorTokens frames) =
                            dropAll (setCell heap l .dead)
                              (first :: unifiedCursorTokens (⟨l, slots[idx].address, slots[idx].cls, body, .ctor 1⟩ :: frames)) := by
                          apply dropAll_sameRefs (balance_free hc hinv.balance)
                          intro k
                          cases hfs : body.fields with
                          | nil => rw [hfs] at hfirst; simp at hfirst
                          | cons x xs' =>
                            rw [hfs] at hfirst; simp at hfirst; subst hfirst
                            simp [hfs, unifiedCursorTokens, UnifiedCursorFrame.suffix]
                        refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2, ?_, hinv'',
                          hprot.trans hprot',
                          htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                          hres1.trans hk1 hres2,
                          fun rest e h1 _ => ?_⟩
                        · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                              some (setCell heap l .dead, body.fields ++ unifiedCursorTokens frames) := by
                            simp [releaseOne, hc]
                          rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                          dsimp only; rw [hdropEq]; simpa using hdrop
                        · obtain ⟨he1, he2⟩ := h1 _ slots[idx].address rfl ha
                          obtain ⟨e', he1', he2', hs1⟩ := hstep rest e he1 he2
                          obtain ⟨e'', hs2⟩ := hrest rest e' (fun v w' hv hw' => by
                            cases hv
                            have : w' = firstW := Option.some.inj (hw'.symm.trans hfw)
                            subst this; exact ⟨he1', he2'⟩) (fun hc' => by cases hc')
                          exact ⟨e'', hs1.trans hs2⟩
                    | nat n hbody cap limbs hlc _ =>
                      obtain ⟨mem', slots', lists', hk1, hinv', hprot, htag1, hres1, hsc, hstep⟩ :=
                        unified_step_packed_leaf hfn hinv hc hidx hsk ha hlc.cell
                          (fun k => by simp [hbody, Own.natBody, refsIn])
                      have hmlt : mass (setCell heap l .dead) < m :=
                        Nat.lt_of_lt_of_le (mass_free_lt hc) hm
                      obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                        ihm _ hmlt _ _ mem' none frames slots' lists' (Nat.le_refl _)
                          (Nat.le_refl _) hinv' (fun _ hc' => by cases hc')
                      have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ unifiedCursorTokens frames) =
                          dropAll (setCell heap l .dead) (unifiedCursorTokens frames) := by
                        apply dropAll_sameRefs (balance_free hc hinv.balance)
                        intro k; simp [refsIn_append, hsc k]
                      refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2, ?_, hinv'',
                        hprot.trans hprot',
                        htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                        hres1.trans hk1 hres2,
                        fun rest e h1 _ => ?_⟩
                      · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                            some (setCell heap l .dead, body.fields ++ unifiedCursorTokens frames) := by
                          simp [releaseOne, hc]
                        rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                        dsimp only; rw [hdropEq]; simpa using hdrop
                      · obtain ⟨he1, he2⟩ := h1 _ slots[idx].address rfl ha
                        obtain ⟨e', he8', hs1⟩ := hstep rest e he1 he2
                        obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc' => by cases hc') (fun _ => he8')
                        exact ⟨e'', hs1.trans hs2⟩
                    | arr hctor hne k _ cap xs hac hwords =>
                      cases k with
                      | packed pw =>
                        obtain ⟨mem', slots', lists', hk1, hinv', hprot, htag1, hres1, hsc, hstep⟩ :=
                          unified_step_packed_leaf hfn hinv hc hidx hsk ha hac (arrElemRel_packed_refsIn hwords)
                        have hmlt : mass (setCell heap l .dead) < m :=
                          Nat.lt_of_lt_of_le (mass_free_lt hc) hm
                        obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                          ihm _ hmlt _ _ mem' none frames slots' lists' (Nat.le_refl _)
                            (Nat.le_refl _) hinv' (fun _ hc' => by cases hc')
                        have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ unifiedCursorTokens frames) =
                            dropAll (setCell heap l .dead) (unifiedCursorTokens frames) := by
                          apply dropAll_sameRefs (balance_free hc hinv.balance)
                          intro k; simp [refsIn_append, hsc k]
                        refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2, ?_, hinv'',
                          hprot.trans hprot',
                          htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                          hres1.trans hk1 hres2,
                          fun rest e h1 _ => ?_⟩
                        · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                              some (setCell heap l .dead, body.fields ++ unifiedCursorTokens frames) := by
                            simp [releaseOne, hc]
                          rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                          dsimp only; rw [hdropEq]; simpa using hdrop
                        · obtain ⟨he1, he2⟩ := h1 _ slots[idx].address rfl ha
                          obtain ⟨e', he8', hs1⟩ := hstep rest e he1 he2
                          obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc' => by cases hc') (fun _ => he8')
                          exact ⟨e'', hs1.trans hs2⟩
                      | boxed =>
                        obtain ⟨last, lastW, mem', slots', hk1, hlast, hlw, hinv', hprot, htag1, hres1, hstep⟩ :=
                          unified_step_array_detach hfn hinv hc hidx hsk ha hctor hne hac hwords
                        have hmlt : mass (setCell heap l .dead) < m :=
                          Nat.lt_of_lt_of_le (mass_free_lt hc) hm
                        obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
                          ihm _ hmlt _ _ mem' (some last)
                            (⟨l, slots[idx].address, slots[idx].cls, body, .arr (body.fields.length - 1)⟩ :: frames)
                            slots' lists (Nat.le_refl _) (Nat.le_refl _) hinv'
                            (fun v hv => by cases hv; exact ⟨lastW, hlw⟩)
                        have hsplit : body.fields = body.fields.take (body.fields.length - 1) ++ [last] := by
                          have h1 := List.take_append_drop (body.fields.length - 1) body.fields
                          have hdl : (body.fields.drop (body.fields.length - 1)).length = 1 := by simp; omega
                          cases hd : body.fields.drop (body.fields.length - 1) with
                          | nil => rw [hd] at hdl; simp at hdl
                          | cons x xs' =>
                            rw [hd] at hdl; simp at hdl
                            subst hdl
                            have hx0 : body.fields[body.fields.length - 1]? = some x := by
                              have := congrArg (·[0]?) hd
                              simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
                              exact this
                            rw [hlast] at hx0; cases hx0
                            rw [← hd]; exact h1.symm
                        have hdropEq : dropAll (setCell heap l .dead) (body.fields ++ unifiedCursorTokens frames) =
                            dropAll (setCell heap l .dead)
                              (last :: unifiedCursorTokens (⟨l, slots[idx].address, slots[idx].cls, body, .arr (body.fields.length - 1)⟩ :: frames)) := by
                          apply dropAll_sameRefs (balance_free hc hinv.balance)
                          intro k
                          have hsp := congrArg (refsIn k) hsplit
                          simp only [unifiedCursorTokens, List.map_cons, List.flatten_cons,
                            UnifiedCursorFrame.suffix, refsIn_append, refsIn, List.append] at hsp ⊢
                          omega
                        refine ⟨heap'', mem'', slots'', lists'', 1 + ch, hk1.trans hk2, ?_, hinv'',
                          hprot.trans hprot',
                          htag1.trans_drop (fun _ _ _ _ hc' => dropAll_live_of_live hdrop hc') htag2,
                          hres1.trans hk1 hres2,
                          fun rest e h1 _ => ?_⟩
                        · have hrel : releaseOne heap (.loc l) (unifiedCursorTokens frames) =
                              some (setCell heap l .dead, body.fields ++ unifiedCursorTokens frames) := by
                            simp [releaseOne, hc]
                          rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, hrel]
                          dsimp only; rw [hdropEq]; simpa using hdrop
                        · obtain ⟨he1, he2⟩ := h1 _ slots[idx].address rfl ha
                          obtain ⟨e', he1', he2', hs1⟩ := hstep rest e he1 he2
                          obtain ⟨e'', hs2⟩ := hrest rest e' (fun v w' hv hw' => by
                            cases hv
                            have : w' = lastW := Option.some.inj (hw'.symm.trans hlw)
                            subst this; exact ⟨he1', he2'⟩) (fun hc' => by cases hc')
                          exact ⟨e'', hs1.trans hs2⟩
        · have hnonloc : ∀ l, v ≠ RVal.loc l := fun l he => hvloc ⟨l, he⟩
          obtain ⟨hinv', hstep⟩ := unified_step_immediate hfn hinv hw hnonloc
          have hn' : 2 * ((unifiedCursorTokens frames).length + frames.length) + 1 < n := by
            simp only [Option.toList_some, List.cons_append, List.nil_append, List.length_cons,
              Option.isSome_some, ↓reduceIte] at hn
            omega
          obtain ⟨heap'', mem'', slots'', lists'', ch, hk2, hdrop, hinv'', hprot', htag2, hres2, hrest⟩ :=
            ihn _ hn' heap mem none frames slots lists hm (Nat.le_refl _) hinv'
              (fun _ hc => by cases hc)
          refine ⟨heap'', mem'', slots'', lists'', 0 + ch, hk2, ?_, hinv'', hprot', htag2, hres2,
            fun rest e h1 _ => ?_⟩
          · rw [Option.toList_some, List.cons_append, List.nil_append, dropAll, releaseOne_nonloc hnonloc]
            simpa using hdrop
          · obtain ⟨he1, he2⟩ := h1 _ w rfl hw
            obtain ⟨e', he8', hs1⟩ := hstep rest e he1 he2
            obtain ⟨e'', hs2⟩ := hrest rest e' (fun _ _ hc => by cases hc) (fun _ => he8')
            exact ⟨e'', hs1.trans hs2⟩

/-- **Complete release over `UnifiedReleaseInvariant` with tag preservation**, keeping every
reserved slot and every byte inside one (`ReservedFrame`). -/
theorem decArr_release_invariant_reserved {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges, ReservedKept slots slots' ∧
      ReservedFrame slots mem mem' ∧
      dropAll heap [value] = some heap' ∧
      UnifiedReleaseInvariant heap' addresses mem' external none []
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  have hbal : Balance heap external ((some value).toList ++ unifiedCursorTokens []) := fun k => by
    have := h.balance k
    simp only [Option.toList_none, Option.toList_some, unifiedCursorTokens, List.map_nil,
      List.flatten_nil, List.append_nil, refsIn] at this ⊢
    omega
  have hstart : UnifiedReleaseInvariant heap addresses mem external (some value) []
      context base bump limit slots lists := { h with balance := hbal }
  obtain ⟨heap', mem', slots', lists', charges, hkept, hdrop, hinv', hprot, htag, hres, hloop⟩ :=
    decArr_loop_aux hfn (mass heap) _ heap mem (some value) [] slots lists
      (Nat.le_refl _) (Nat.le_refl _) hstart (fun v hv => by cases hv; exact ⟨word, hw⟩)
  refine ⟨heap', mem', slots', lists', charges, hkept, hres,
    by simpa [unifiedCursorTokens] using hdrop, hinv', hprot, htag, ?_⟩
  intro caller callers hd
  obtain ⟨e0, he1, he2, hentry⟩ := decArr_entry hfn mem context word (caller :: callers)
  obtain ⟨e', hrun⟩ := hloop (caller :: callers) e0
    (fun v w' hv hw' => by
      cases hv
      have : w' = word := Option.some.inj (hw'.symm.trans hw)
      subst this; exact ⟨he1, he2⟩)
    (fun hc => by cases hc)
  have hret := decArr_ret hfn mem' context e' callers hd
  simpa only [Nat.zero_add, Nat.add_zero] using hentry.trans (hrun.trans hret)

/-- **Complete release over `UnifiedReleaseInvariant` with tag preservation**, keeping every
reserved slot. -/
theorem decArr_release_invariant_tags_kept {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges, ReservedKept slots slots' ∧
      dropAll heap [value] = some heap' ∧
      UnifiedReleaseInvariant heap' addresses mem' external none []
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, hkept, -, hrest⟩ :=
    decArr_release_invariant_reserved hfn h hw
  exact ⟨heap', mem', slots', lists', charges, hkept, hrest⟩

/-- **Complete release over `UnifiedReleaseInvariant` with tag preservation.** -/
theorem decArr_release_invariant_tags {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges,
      dropAll heap [value] = some heap' ∧
      UnifiedReleaseInvariant heap' addresses mem' external none []
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, -, hrest⟩ := decArr_release_invariant_tags_kept hfn h hw
  exact ⟨heap', mem', slots', lists', charges, hrest⟩

/-- **Complete release over `UnifiedReleaseInvariant`**: calling `Gen.decArr` on any
value `v` (`valueWord addresses v = some w`) executes `Own.Rc.dropAll H [v] = some H'`
in `Sem.Star`, preserving `UnifiedReleaseInvariant` and `ProtectedFrame` above any caller stack. -/
theorem decArr_release_invariant {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges,
      dropAll heap [value] = some heap' ∧
      UnifiedReleaseInvariant heap' addresses mem' external none []
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, hdrop, hinv', hprot, _, hret⟩ :=
    decArr_release_invariant_tags hfn h hw
  exact ⟨heap', mem', slots', lists', charges, hdrop, hinv', hprot, hret⟩

/-- **Complete release over `UnifiedAllocatorReady`**, keeping every reserved slot and every
byte inside one (`ReservedFrame`): the release writes only bytes of live, pending and free slots
and the class-head table. -/
theorem decArr_release_unified_reserved {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges, ReservedKept slots slots' ∧
      ReservedFrame slots mem mem' ∧
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, hkept, hres, hdrop, hinv', hprot, htag, hret⟩ :=
    decArr_release_invariant_reserved hfn h.idle hw
  exact ⟨heap', mem', slots', lists', charges, hkept, hres, hdrop, h.after_protected hprot hinv',
    hprot, htag, hret⟩

/-- **Complete release over `UnifiedAllocatorReady` with tag preservation**, keeping every
reserved slot. -/
theorem decArr_release_unified_tags_kept {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges, ReservedKept slots slots' ∧
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, hkept, hdrop, hinv', hprot, htag, hret⟩ :=
    decArr_release_invariant_tags_kept hfn h.idle hw
  exact ⟨heap', mem', slots', lists', charges, hkept, hdrop, h.after_protected hprot hinv', hprot,
    htag, hret⟩

/-- **Complete release over `UnifiedAllocatorReady` with tag preservation.** -/
theorem decArr_release_unified_tags {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges,
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      LiveTagPreserved heap' addresses mem mem' ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, -, hrest⟩ := decArr_release_unified_tags_kept hfn h hw
  exact ⟨heap', mem', slots', lists', charges, hrest⟩

/-- **Complete release over `UnifiedAllocatorReady`**: calling `Gen.decArr` on any
owned value `v` executes `Own.Rc.dropAll H [v] = some H'`, preserving
`UnifiedAllocatorReady` and `ProtectedFrame` above any caller stack. -/
theorem decArr_release_unified {P : Program} {fn : FunId} (hfn : P.funcs[fn]? = some decArr)
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {value : RVal} {word context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (hw : valueWord addresses value = some word) :
    ∃ heap' mem' slots' lists' charges,
      dropAll heap [value] = some heap' ∧
      UnifiedAllocatorReady heap' addresses mem' external
        context base bump limit slots' lists' ∧
      ProtectedFrame mem mem' context base bump ∧
      Returns0 P fn (decArrEnv word) mem context charges mem' := by
  obtain ⟨heap', mem', slots', lists', charges, hdrop, hready', hprot, _, hret⟩ :=
    decArr_release_unified_tags hfn h hw
  exact ⟨heap', mem', slots', lists', charges, hdrop, hready', hprot, hret⟩

end IxCC.Rt.Rc.Array

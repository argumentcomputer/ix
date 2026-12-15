import IxCC.Own.Plain.Proof.NatCtorFree

/-! # A new array cell after an array primitive sits at its result

`evalArr` adds at most one array cell (`arrBody`): the array it returns, allocated fresh by a copy
or by the reuse of a unique cell. Every other cell it leaves live keeps its body, or is a natural's
leaf cell (`ofLimbs`) or a `List.cons` cell (`toList`), neither of which is an array's body as long
as the pinned `List.cons` constructor is not the array constructor of two elements
(`listCtors_cons_ne_arrInfo`). Hence a live array body at `ℓ` after `evalArr` that was not live at
`ℓ` before is the result `.loc ℓ` (`evalArr_newArr_eq_loc`). Either heap mode. -/

set_option autoImplicit false
namespace IxCC.Own.Plain

open Rc
open IxCC.Sem (Result)

variable {nc : Bool}

/-- Every live array body of `H'` that is not live at the same location of `H` (any count and mode)
sits at a location satisfying `S`. -/
def NewArrsAt (H H' : Heap nc) (S : Nat → Prop) : Prop :=
  ∀ ℓ rc m us, H'.cell? ℓ = some (.live rc m (arrBody us)) →
    (∀ rc₀ m₀, H.cell? ℓ ≠ some (.live rc₀ m₀ (arrBody us))) → S ℓ

theorem NewArrsAt.of_kept {H H' : Heap nc} {S : Nat → Prop} (h : BodiesKept H H') :
    NewArrsAt H H' S := by
  intro ℓ rc m us hc hnew
  obtain ⟨rc₀, m₀, h0⟩ := h ℓ rc m _ hc
  exact absurd h0 (hnew rc₀ m₀)

theorem NewArrsAt.trans {H₁ H₂ H₃ : Heap nc} {S : Nat → Prop} (h₁ : NewArrsAt H₁ H₂ S)
    (h₂ : NewArrsAt H₂ H₃ S) : NewArrsAt H₁ H₃ S := by
  intro ℓ rc m us hc hnew
  by_cases h : ∃ rc₂ m₂, H₂.cell? ℓ = some (.live rc₂ m₂ (arrBody us))
  · obtain ⟨rc₂, m₂, h2⟩ := h
    exact h₁ ℓ rc₂ m₂ us h2 hnew
  · exact h₂ ℓ rc m us hc (fun rc₂ m₂ e => h ⟨rc₂, m₂, e⟩)

theorem NewArrsAt.mono {H H' : Heap nc} {S S' : Nat → Prop} (h : NewArrsAt H H' S)
    (hs : ∀ ℓ, S ℓ → S' ℓ) : NewArrsAt H H' S' :=
  fun ℓ rc m us hc hnew => hs ℓ (h ℓ rc m us hc hnew)

/-- An allocation adds one cell, at the location it returns. -/
theorem NewArrsAt.alloc (H : Heap nc) (pol : AllocPol) (b : Body) :
    NewArrsAt H (H.alloc pol b).2
      (fun ℓ => (H.alloc pol b).1 = .loc ℓ ∧ ∃ us, b = arrBody us) := by
  intro ℓ rc m us hc hnew
  simp only [Heap.alloc, Heap.cell?] at hc
  rcases Nat.lt_trichotomy ℓ H.cells.size with hl | rfl | hl
  · rw [Array.getElem?_push_lt hl] at hc
    refine absurd ?_ (hnew rc m)
    simp only [Heap.cell?]
    rw [Array.getElem?_eq_getElem hl]
    exact hc
  · rw [Array.getElem?_push_size] at hc
    simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
    exact ⟨rfl, us, hc.2.2⟩
  · have hn' : (H.cells.push (.live 1 pol.mode b)).size ≤ ℓ := by
      rw [Array.size_push]; omega
    rw [Array.getElem?_eq_none hn'] at hc
    cases hc

/-- An allocation of an array body adds it at the location it returns. -/
theorem NewArrsAt.alloc_at {H H' : Heap nc} {pol : AllocPol} {b : Body} {r : RVal}
    (h : H.alloc pol b = (r, H')) : NewArrsAt H H' (fun ℓ => r = .loc ℓ) := by
  have e := NewArrsAt.alloc H pol b
  rw [h] at e
  exact e.mono fun _ hs => hs.1

/-- An allocation of a body that is no array's adds no array cell. -/
theorem NewArrsAt.alloc_other (H : Heap nc) (pol : AllocPol) {b : Body}
    (hb : ∀ us, b ≠ arrBody us) (S : Nat → Prop) : NewArrsAt H (H.alloc pol b).2 S :=
  (NewArrsAt.alloc H pol b).mono fun _ hs => absurd hs.2.choose_spec (hb _)

theorem NewArrsAt.reuseCell {H H' : Heap nc} {l : Nat} {b : Body} {r : RVal}
    (hr : Rc.reuseCell H l b = some (r, H')) : NewArrsAt H H' (fun ℓ => r = .loc ℓ) := by
  unfold Rc.reuseCell at hr
  split at hr
  · next hc =>
    simp only [Option.some.injEq] at hr
    exact (NewArrsAt.of_kept (setDead_kept (Proof.cell?_some hc))).trans (NewArrsAt.alloc_at hr)
  · cases hr

theorem natBody_ne_arrBody (n : Nat) (us : List RVal) : Own.natBody n ≠ arrBody us := by
  intro h
  have := congrArg (fun b : Body => b.ctor.tag) h
  simp [Own.natBody, Own.natInfo, arrBody, Fir.arrInfo] at this

theorem NewArrsAt.placeNat (H : Heap nc) (n : Nat) (S : Nat → Prop) :
    NewArrsAt H (placeNat H n).2 S := by
  unfold IxCC.Own.Plain.placeNat
  split
  · exact .of_kept (.refl _)
  · exact .alloc_other _ _ (natBody_ne_arrBody n) S

theorem NewArrsAt.placeVal (op : Src.ArrOp) (u : RVal) (H : Heap nc) (S : Nat → Prop) :
    NewArrsAt H (placeVal op u H).2 S := by
  unfold IxCC.Own.Plain.placeVal
  split
  · split
    · exact .placeNat _ _ S
    · exact .of_kept (.refl _)
  · exact .of_kept (.refl _)

theorem consBody_ne_arrBody {consC : Fir.CtorInfo} (hc : consC ≠ Fir.arrInfo 2) (x acc : RVal)
    (us : List RVal) : ({ ctor := consC, fields := [x, acc] } : Body) ≠ arrBody us := by
  intro h
  simp only [arrBody, Body.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  exact hc h1

theorem NewArrsAt.allocListStep {consC : Fir.CtorInfo} (hc : consC ≠ Fir.arrInfo 2)
    (S : Nat → Prop) :
    ∀ {H H' : Heap nc} {acc r : RVal} {xs : List RVal},
      allocListStep consC H acc xs = some (r, H') → NewArrsAt H H' S
  | _, _, _, _, [], he => by
    simp only [IxCC.Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact .of_kept (.refl _)
  | H, _, _, _, x :: xs, he => by
    simp only [IxCC.Own.Plain.allocListStep] at he
    cases hi : Rc.inc H x 1 with
    | none => simp [hi] at he
    | some H₁ =>
      simp only [hi] at he
      exact ((NewArrsAt.of_kept (changeCount_kept hi)).trans
        (.alloc_other _ _ (consBody_ne_arrBody hc _ _) S)).trans
        (NewArrsAt.allocListStep hc S he)

private theorem ofOption_map_ok' {o : Option (Heap nc)} {a v : RVal} {H' : Heap nc}
    (h : Result.ofOption (o.map (a, ·)) = .ok (v, H')) : o = some H' ∧ a = v := by
  cases o <;> simp_all [Result.ofOption]

/-- **The new array cells of an array primitive sit at its result.** -/
theorem evalArr_newArrsAt {H H' : Heap nc} {op : Src.ArrOp} {vs : List RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : RVal}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC ≠ Fir.arrInfo 2)
    (he : evalArr H op vs lc = .ok (r, H')) : NewArrsAt H H' (fun ℓ => r = .loc ℓ) := by
  unfold evalArr at he
  split at he
  · cases hd : Rc.dropAll H (consumedVals (arrSig op).args vs) with
    | none => simp [hd, Result.ofOption] at he
    | some H₁ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at he
      have e := (congrArg Prod.snd he).symm
      simp only at e
      subst e
      exact (NewArrsAt.of_kept (dropAll_kept _ _ hd)).trans (.placeVal op _ H₁ _)
  · split at he
    · next us _ =>
      unfold placeArr at he
      split at he
      · exact .of_kept (dropAll_kept _ _ (ofOption_map_ok' he).1)
      · split at he
        · unfold placeInPlace at he
          split at he
          · next hr =>
            obtain ⟨hd, rfl⟩ := ofOption_map_ok' he
            exact (NewArrsAt.reuseCell hr).trans (.of_kept (dropAll_kept _ _ hd))
          · cases he
        · unfold placeCopy at he
          split at he
          · next hi =>
            obtain ⟨hd, rfl⟩ := ofOption_map_ok' he
            exact ((NewArrsAt.of_kept (incList_kept hi)).trans
              (NewArrsAt.alloc_at rfl)).trans (.of_kept (dropAll_kept _ _ hd))
          · cases he
    · cases he
  · rcases lc with _ | ⟨nilC, consC⟩
    · simp only at he
      cases he
    · next ps _ =>
      cases hp : pvals ps with
      | none => simp only [hp] at he; cases he
      | some us =>
        simp only [hp] at he
        cases hal : allocList nilC consC H us with
        | none => simp only [hal] at he; cases he
        | some p =>
          simp only [hal] at he
          exact (NewArrsAt.allocListStep (hlc nilC consC rfl) _ hal).trans
            (.of_kept (dropAll_kept _ _ (ofOption_map_ok' he).1))
  · cases he
  · cases he
  · cases he
  · cases he

/-- **A new live array body after an array primitive is its result.** -/
theorem evalArr_newArr_eq_loc {H H' : Heap nc} {op : Src.ArrOp} {vs : List RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : RVal} {ℓ rc : Nat} {m : OMode}
    {us : List RVal}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC ≠ Fir.arrInfo 2)
    (he : evalArr H op vs lc = .ok (r, H')) (hc : H'.cell? ℓ = some (.live rc m (arrBody us)))
    (hnew : ∀ rc₀ m₀, H.cell? ℓ ≠ some (.live rc₀ m₀ (arrBody us))) : r = .loc ℓ :=
  evalArr_newArrsAt hlc he ℓ rc m us hc hnew

/-- The pinned `List.cons` constructor is not an array's. -/
theorem listCtors_cons_ne_arrInfo {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {nilC consC : Fir.CtorInfo} (h : Fir.listCtors ctors known = some (nilC, consC)) :
    consC ≠ Fir.arrInfo 2 := by
  intro e
  exact (Fir.listCtors_spec h).2.2.2.1 (by rw [e]; rfl)

/-- `hlc` of `evalArr_newArr_eq_loc` at the pinned `List` constructors `evalRhs` passes. -/
theorem listCtors_hlc (ctors : List Lam.CtorInfo) (known : Lam.Known) :
    ∀ nilC consC, Fir.listCtors ctors known = some (nilC, consC) → consC ≠ Fir.arrInfo 2 :=
  fun _ _ h => listCtors_cons_ne_arrInfo h

end IxCC.Own.Plain

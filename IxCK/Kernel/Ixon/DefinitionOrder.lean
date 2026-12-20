import IxCK.Kernel.Ixon.Reader

/-! # Coverage of definition blocks in dependency order -/

namespace Ix.Kernel.Reader.DefinitionOrder

/-- An invariant of an `Id` loop over `[:n]` holds of its result, so of what
follows it. -/
theorem forIn_range_value_inv {σ ρ : Type} (I : σ → Prop) (Q : ρ → Prop) {n : Nat} {s0 : σ}
    {F : Nat → σ → Id (ForInStep σ)} {K : σ → Id ρ}
    (step : ∀ x < n, ∀ t, I t → I (F x t).value) (start : I s0) (conc : ∀ u, I u → Q (K u)) :
    Q (forIn (m := Id) [:n] s0 F >>= K) := by
  refine conc _ ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have loop : ∀ (l : List Nat) (s : σ), (∀ x ∈ l, x < n) → I s → I (forIn (m := Id) l s F) := by
    intro l
    induction l with
    | nil => intro s _ hs; exact hs
    | cons x l ih =>
      intro s hl hs
      rw [List.forIn_cons]
      have hx := step x (hl x List.mem_cons_self) s hs
      generalize F x s = v at hx ⊢
      cases v with
      | done b => exact hx
      | yield b => exact ih b (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hx
  exact loop _ _ (fun x hx => by simp [Std.Legacy.Range.size] at hx; omega) start

/-- `defOrder`'s marks: `done` has one mark per member, every index pushed is a
member's and marked, and no index is pushed twice. -/
def Marked (n : Nat) (done : Array Bool) (out : Array Nat) : Prop :=
  done.size = n ∧ (∀ i ∈ out, i < n ∧ done[i]? = some true) ∧ out.toList.Nodup

/-- `defOrder`'s outer state: marked, and an early result holds every member once. -/
def OrderMarked (n : Nat) (u : Option (Option (Array Nat)) × Array Bool × Array Nat) : Prop :=
  Marked n u.2.1 u.2.2 ∧
    ∀ o, u.1 = some (some o) → o.size = n ∧ o.toList.Nodup ∧ ∀ i ∈ o, i < n

/-- An array of distinct members, as many as there are, holds every member. -/
theorem all_members {n : Nat} {o : Array Nat} (size : o.size = n) (nodup : o.toList.Nodup)
    (lt : ∀ i ∈ o, i < n) : ∀ j < n, j ∈ o := by
  intro j hj
  refine Classical.byContradiction fun hno => ?_
  have hnd : (j :: o.toList).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hno (Array.mem_toList_iff.mp h), nodup⟩
  have hsub : (j :: o.toList) ⊆ List.range n := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_range.mpr hj
    · exact List.mem_range.mpr (lt x (Array.mem_toList_iff.mp hx))
  have := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_cons, Array.length_toList, List.length_range] at this
  omega

/-- **`defOrder` orders the members once each**: the order it returns has one
index per member, no index twice, and only members' indices. -/
theorem defOrder_perm {deps : Array (Std.HashSet Nat)} {out : Array Nat} (h : defOrder deps = some out) :
    out.size = deps.size ∧ out.toList.Nodup ∧ ∀ i ∈ out, i < deps.size := by
  unfold defOrder at h
  revert h
  apply forIn_range_value_inv (OrderMarked deps.size)
    (fun v => v = some out → out.size = deps.size ∧ out.toList.Nodup ∧ ∀ i ∈ out, i < deps.size)
  · intro x _ t ht
    apply forIn_range_value_inv
      (fun (u : Array Bool × Array Nat × Bool) => Marked deps.size u.1 u.2.1)
      (fun v => OrderMarked deps.size (ForInStep.value v))
    · intro i hi u hu
      dsimp only
      split
      · rename_i hcond
        obtain ⟨hsize, hmarked, hnodup⟩ := hu
        have hlt : i < u.1.size := by rw [hsize]; exact hi
        have hfalse : u.1[i]! = false := by
          have := (Bool.and_eq_true _ _).mp hcond
          simpa using this.1
        have hnot : i ∉ u.2.1 := by
          intro hin
          have hm := (hmarked i hin).2
          rw [Array.getElem?_eq_getElem hlt] at hm
          rw [getElem!_pos u.1 i hlt] at hfalse
          rw [Option.some.inj hm] at hfalse
          cases hfalse
        show Marked deps.size (u.fst.set! i true) (u.snd.fst.push i)
        refine ⟨by simp [hsize], fun j hj => ?_, ?_⟩
        · rw [Array.set!_eq_setIfInBounds]
          rcases Array.mem_push.mp hj with hj | rfl
          · refine ⟨(hmarked j hj).1, ?_⟩
            by_cases hji : i = j
            · subst hji
              exact Array.getElem?_setIfInBounds_self_of_lt hlt
            · rw [Array.getElem?_setIfInBounds_ne hji]
              exact (hmarked j hj).2
          · exact ⟨hi, Array.getElem?_setIfInBounds_self_of_lt hlt⟩
        · rw [Array.toList_push]
          exact List.nodup_append.mpr ⟨hnodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
            fun a ha b hb hab => by
              rw [List.mem_singleton] at hb
              subst hb hab
              exact hnot (Array.mem_toList_iff.mp ha)⟩
      · exact hu
    · exact ht.1
    · intro u hu
      dsimp only
      split
      · rename_i hsz
        exact ⟨hu, fun o ho => by
          cases ho
          exact ⟨beq_iff_eq.mp hsz, hu.2.2, fun i hi => (hu.2.1 i hi).1⟩⟩
      · split
        · exact ⟨hu, fun o ho => by cases ho⟩
        · exact ⟨hu, fun o ho => by cases ho⟩
  · exact ⟨⟨by simp, fun i hi => by simp at hi, by simp⟩, fun o ho => by cases ho⟩
  · intro u hu
    dsimp only
    split
    · rename_i r hr
      intro hro
      cases hro
      exact hu.2 out hr
    · intro hro
      split at hro
      · rename_i hsz
        cases hro
        exact ⟨beq_iff_eq.mp hsz, hu.1.2.2, fun i hi => (hu.1.2.1 i hi).1⟩
      · cases hro

/-- **`defOrder` orders every member**: the order it returns holds every index
below the number of members. -/
theorem defOrder_complete {deps : Array (Std.HashSet Nat)} {out : Array Nat} (h : defOrder deps = some out) :
    ∀ j < deps.size, j ∈ out :=
  have good := defOrder_perm h
  all_members good.1 good.2.1 good.2.2

end Ix.Kernel.Reader.DefinitionOrder

import IxCC.Src.NatMap

/-! # Lookups after an insertion into a `NatMap` -/

namespace IxCC.Src.NatMap

variable {α : Type}

theorem get?_parts (m : NatMap α) (k : Nat) :
    m.get? k = if k == 0 then m.parts.1 else if k % 2 == 0 then m.parts.2.1.get? (k / 2)
      else m.parts.2.2.get? (k / 2) := by
  cases m with
  | leaf => simp [get?, parts]
  | node v z o => exact get?_node_eq v z o k

theorem get?_setF : ∀ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α) (k' : Nat),
    k < fuel → (setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h => by
    rw [get?_parts m k', setF_succ_eq]
    obtain ⟨v, z, o⟩ := m.parts
    dsimp only
    by_cases hk : k = 0
    · subst hk
      simp only [BEq.rfl, ↓reduceIte, get?_node_eq]
      by_cases hk' : k' = 0
      · simp [hk']
      · simp [hk']
    · have hk0 : (k == 0) = false := by simpa using hk
      by_cases he : k % 2 = 0
      · have he' : (k % 2 == 0) = true := by simpa using he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, get?_node_eq]
        rw [get?_setF fuel z (k / 2) x (k' / 2) (by omega)]
        by_cases hk' : k' = 0
        · simp [hk', Ne.symm hk]
        · by_cases he2 : k' % 2 = 0
          · have : (k' / 2 = k / 2) ↔ k' = k := by omega
            simp [hk', he2, this]
          · have : k' ≠ k := by omega
            simp [hk', he2, this]
      · have he' : (k % 2 == 0) = false := by simpa using he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, get?_node_eq]
        rw [get?_setF fuel o (k / 2) x (k' / 2) (by omega)]
        by_cases hk' : k' = 0
        · simp [hk', Ne.symm hk]
        · by_cases he2 : k' % 2 = 0
          · have : k' ≠ k := by omega
            simp [hk', he2, this]
          · have : (k' / 2 = k / 2) ↔ k' = k := by omega
            simp [hk', he2, this]

theorem get?_insert (m : NatMap α) (k : Nat) (x : α) (k' : Nat) :
    (m.insert k x).get? k' = if k' = k then some x else m.get? k' :=
  get?_setF (k + 1) m k (some x) k' (Nat.lt_succ_self k)

theorem get?_insert_self (m : NatMap α) (k : Nat) (x : α) : (m.insert k x).get? k = some x := by
  simp [get?_insert]

theorem get?_insert_ne (m : NatMap α) {k k' : Nat} (x : α) (h : k' ≠ k) :
    (m.insert k x).get? k' = m.get? k' := by
  simp [get?_insert, h]

/-! ## Every entry is listed -/

theorem mem_entriesAux_of_acc : ∀ (m : NatMap α) (k w : Nat) (acc : List (Nat × α))
    (x : Nat × α), x ∈ acc → x ∈ entriesAux m k w acc
  | .leaf, _, _, _, _, h => h
  | .node v z o, k, w, acc, x, h => by
    unfold entriesAux
    have h' := mem_entriesAux_of_acc z k (w + w) _ x
      (mem_entriesAux_of_acc o (k + w) (w + w) acc x h)
    cases v with
    | none => exact h'
    | some y => exact List.mem_cons_of_mem _ h'

theorem mem_entriesAux : ∀ (m : NatMap α) (j k w : Nat) (acc : List (Nat × α)) (x : α),
    m.get? j = some x → (k + w * j, x) ∈ entriesAux m k w acc
  | .leaf, _, _, _, _, _, h => by simp [get?] at h
  | .node v z o, j, k, w, acc, x, h => by
    unfold entriesAux
    simp only [get?_node_eq] at h
    by_cases hj : j = 0
    · subst hj
      simp only [BEq.rfl, ↓reduceIte] at h
      subst h
      simp
    · have hj' : (j == 0) = false := by simpa using hj
      simp only [hj', Bool.false_eq_true, ↓reduceIte] at h
      by_cases he : j % 2 = 0
      · have he' : (j % 2 == 0) = true := by simpa using he
        simp only [he', ↓reduceIte] at h
        have hmem := mem_entriesAux z (j / 2) k (w + w) (entriesAux o (k + w) (w + w) acc) x h
        have hk : k + (w + w) * (j / 2) = k + w * j := by
          generalize hq : j / 2 = q at *
          have hjq : j = 2 * q := by omega
          subst hjq
          have hw2 : w + w = 2 * w := by omega
          rw [hw2, Nat.mul_assoc, Nat.mul_left_comm]
        rw [hk] at hmem
        cases v with
        | none => exact hmem
        | some y => exact List.mem_cons_of_mem _ hmem
      · have he' : (j % 2 == 0) = false := by simpa using he
        simp only [he', Bool.false_eq_true, ↓reduceIte] at h
        have hmem := mem_entriesAux_of_acc z k (w + w) _ _
          (mem_entriesAux o (j / 2) (k + w) (w + w) acc x h)
        have hk : k + w + (w + w) * (j / 2) = k + w * j := by
          generalize hq : j / 2 = q at *
          have hjq : j = 2 * q + 1 := by omega
          subst hjq
          have hw2 : w + w = 2 * w := by omega
          rw [hw2, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm w 2 q]
          omega
        rw [hk] at hmem
        cases v with
        | none => exact hmem
        | some y => exact List.mem_cons_of_mem _ hmem

theorem mem_toList {m : NatMap α} {j : Nat} {x : α} (h : m.get? j = some x) :
    (j, x) ∈ m.toList := by
  have := mem_entriesAux m j 0 1 [] x h
  rwa [Nat.zero_add, Nat.one_mul] at this

/-! ## Every listed entry is a lookup (on the tries `insert` builds)

`toList` lists a node's value at its own key, and its zero child's root value at the same key
again: `insert` never writes the latter (a nonzero even key enters the zero child with a nonzero
half), so on the tries built by `insert` and `erase` from `leaf` (`Inv`) every listed entry is
what `get?` returns. -/

/-- No value at the root. -/
def RootFree : NatMap α → Prop
  | .leaf => True
  | .node v _ _ => v = none

/-- No node's zero child holds a value at its root. -/
def Inv : NatMap α → Prop
  | .leaf => True
  | .node _ z o => RootFree z ∧ Inv z ∧ Inv o

theorem get?_zero_of_rootFree {m : NatMap α} (h : RootFree m) : m.get? 0 = none := by
  cases m with
  | leaf => rfl
  | node v z o => simpa [get?, RootFree] using h

theorem rootFree_parts {m : NatMap α} (h : Inv m) :
    RootFree m.parts.2.1 ∧ Inv m.parts.2.1 ∧ Inv m.parts.2.2 := by
  cases m with
  | leaf => exact ⟨trivial, trivial, trivial⟩
  | node v z o => exact h

/-- One step of `setF`, with the node's parts named by `parts`. -/
theorem setF_succ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α) :
    setF (fuel + 1) m k x =
      if k == 0 then .node x m.parts.2.1 m.parts.2.2
      else
        let half := k >>> 1
        if half + half == k then .node m.parts.1 (setF fuel m.parts.2.1 half x) m.parts.2.2
        else .node m.parts.1 m.parts.2.1 (setF fuel m.parts.2.2 half x) := by
  cases m <;> rfl

theorem rootFree_setF : ∀ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α),
    k ≠ 0 → k < fuel → RootFree m → RootFree (setF fuel m k x)
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, hk, _, hm => by
    have hk0 : (k == 0) = false := (beq_eq_false_iff_ne).2 hk
    have hv : m.parts.1 = none := by
      cases m with
      | leaf => rfl
      | node v z o => exact hm
    rw [setF_succ]
    simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    split
    · show m.parts.1 = none
      exact hv
    · show m.parts.1 = none
      exact hv

theorem inv_setF : ∀ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α),
    k < fuel → Inv m → Inv (setF fuel m k x)
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, hlt, hm => by
    obtain ⟨hz, hiz, hio⟩ := rootFree_parts hm
    rw [setF_succ]
    dsimp only
    simp only [shiftRight_one_eq_div_two, double_div_two_beq_eq_mod_two]
    by_cases hk : k = 0
    · have hk0 : (k == 0) = true := (beq_iff_eq).2 hk
      simp only [hk0, ↓reduceIte]
      show RootFree _ ∧ Inv _ ∧ Inv _
      exact ⟨hz, hiz, hio⟩
    · have hk0 : (k == 0) = false := (beq_eq_false_iff_ne).2 hk
      by_cases he : k % 2 = 0
      · have he' : (k % 2 == 0) = true := (beq_iff_eq).2 he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte]
        show RootFree _ ∧ Inv _ ∧ Inv _
        exact ⟨rootFree_setF fuel _ (k / 2) x (by omega) (by omega) hz,
          inv_setF fuel _ (k / 2) x (by omega) hiz, hio⟩
      · have he' : (k % 2 == 0) = false := (beq_eq_false_iff_ne).2 he
        simp only [hk0, he', Bool.false_eq_true, ↓reduceIte]
        show RootFree _ ∧ Inv _ ∧ Inv _
        exact ⟨hz, hiz, inv_setF fuel _ (k / 2) x (by omega) hio⟩

theorem inv_leaf : Inv (.leaf : NatMap α) := trivial

theorem inv_insert {m : NatMap α} (h : Inv m) (k : Nat) (x : α) : Inv (m.insert k x) :=
  inv_setF (k + 1) m k (some x) (Nat.lt_succ_self k) h

theorem inv_erase {m : NatMap α} (h : Inv m) (k : Nat) : Inv (m.erase k) :=
  inv_setF (k + 1) m k none (Nat.lt_succ_self k) h

theorem get?_of_mem_entriesAux : ∀ (m : NatMap α) (k w : Nat) (acc : List (Nat × α)) (j : Nat)
    (x : α), Inv m → (j, x) ∈ entriesAux m k w acc →
      (∃ i, j = k + w * i ∧ m.get? i = some x) ∨ (j, x) ∈ acc
  | .leaf, _, _, _, _, _, _, h => .inr h
  | .node v z o, k, w, acc, j, x, hm, h => by
    have hm' : RootFree z ∧ Inv z ∧ Inv o := hm
    obtain ⟨hz, hiz, hio⟩ := hm'
    have hw2 : w + w = 2 * w := by omega
    have inner : (j, x) ∈ entriesAux z k (w + w) (entriesAux o (k + w) (w + w) acc) →
        (∃ i, j = k + w * i ∧ (NatMap.node v z o).get? i = some x) ∨ (j, x) ∈ acc := by
      intro hin
      rcases get?_of_mem_entriesAux z k (w + w) _ j x hiz hin with ⟨i, hj, hi⟩ | hin
      · have hi0 : i ≠ 0 := by
          rintro rfl
          rw [get?_zero_of_rootFree hz] at hi
          cases hi
        refine .inl ⟨2 * i, ?_, ?_⟩
        · rw [hj, hw2, Nat.mul_assoc, Nat.mul_left_comm w 2 i]
        · have h1 : (2 * i == 0) = false := (beq_eq_false_iff_ne).2 (by omega)
          have h2 : (2 * i % 2 == 0) = true := (beq_iff_eq).2 (by omega)
          simp only [get?_node_eq, h1, h2, Bool.false_eq_true, ↓reduceIte]
          rwa [Nat.mul_div_cancel_left i (by decide : 0 < 2)]
      · rcases get?_of_mem_entriesAux o (k + w) (w + w) acc j x hio hin with ⟨i, hj, hi⟩ | hin
        · refine .inl ⟨2 * i + 1, ?_, ?_⟩
          · rw [hj, hw2, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm w 2 i]
            omega
          · have h1 : (2 * i + 1 == 0) = false := (beq_eq_false_iff_ne).2 (by omega)
            have h2 : ((2 * i + 1) % 2 == 0) = false := (beq_eq_false_iff_ne).2 (by omega)
            simp only [get?_node_eq, h1, h2, Bool.false_eq_true, ↓reduceIte]
            have : (2 * i + 1) / 2 = i := by omega
            rwa [this]
        · exact .inr hin
    cases v with
    | none =>
      have hdef : entriesAux (.node none z o) k w acc =
          entriesAux z k (w + w) (entriesAux o (k + w) (w + w) acc) := rfl
      rw [hdef] at h
      exact inner h
    | some y =>
      have hdef : entriesAux (.node (some y) z o) k w acc =
          (k, y) :: entriesAux z k (w + w) (entriesAux o (k + w) (w + w) acc) := rfl
      rw [hdef] at h
      rcases List.mem_cons.1 h with e | hin
      · cases e
        exact .inl ⟨0, by simp, rfl⟩
      · exact inner hin

/-- On a trie `insert` and `erase` build (`Inv`), every listed entry is the key's value. -/
theorem get?_of_mem_toList {m : NatMap α} (hm : Inv m) {j : Nat} {x : α}
    (h : (j, x) ∈ m.toList) : m.get? j = some x := by
  rcases get?_of_mem_entriesAux m 0 1 [] j x hm h with ⟨i, hj, hi⟩ | h
  · rw [hj, Nat.zero_add, Nat.one_mul]; exact hi
  · cases h

/-! ## Building from a list -/

theorem get?_foldl_insert {f : NatMap α → Nat × α → NatMap α}
    (hf : ∀ m p, f m p = m.insert p.1 p.2) :
    ∀ (xs : List (Nat × α)) (m : NatMap α), (xs.map (·.1)).Nodup →
      (∀ k, k ∉ xs.map (·.1) → (xs.foldl f m).get? k = m.get? k) ∧
        ∀ k x, (k, x) ∈ xs → (xs.foldl f m).get? k = some x
  | [], _, _ => ⟨fun _ _ => rfl, fun _ _ h => by cases h⟩
  | (k₀, x₀) :: xs, m, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h₁, h₂⟩ := get?_foldl_insert hf xs (f m (k₀, x₀)) hn.2
    rw [List.foldl_cons]
    refine ⟨fun k hk => ?_, fun k x hk => ?_⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [h₁ k hk.2, hf, get?_insert_ne _ _ hk.1]
    · rcases List.mem_cons.1 hk with e | hk
      · cases e
        rw [h₁ _ hn.1, hf, get?_insert_self]
      · exact h₂ k x hk

theorem get?_ofList {xs : List (Nat × α)} (hn : (xs.map (·.1)).Nodup) {k : Nat} {x : α}
    (h : (k, x) ∈ xs) : (ofList xs).get? k = some x :=
  (get?_foldl_insert (fun _ _ => rfl) xs .leaf hn).2 k x h

end IxCC.Src.NatMap

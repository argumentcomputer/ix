import IxCC.Src.Proof.NatMap

/-! # Lookups after an insertion into a `NatMap`, without `Classical.choice`

`get?_setF` and `get?_insert` restated with proofs whose axioms are
`propext` and `Quot.sound` only, for checkers whose soundness theorems pin
that axiom set. -/

namespace IxCC.Src.NatMap

variable {α : Type}

theorem get?_setF_pure : ∀ (fuel : Nat) (m : NatMap α) (k : Nat) (x : Option α) (k' : Nat),
    k < fuel → (setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h => by
    rw [get?_parts m k', setF_succ_eq]
    obtain ⟨v, z, o⟩ := m.parts
    dsimp only
    have hz : ((0 : Nat) == 0) = true := rfl
    by_cases hk' : k' = 0
    · subst hk'
      by_cases hk : k = 0
      · subst hk
        rfl
      · have hk0 : (k == 0) = false := by simpa using hk
        rw [ite_eq_right (Ne.symm hk)]
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, get?_node_eq, hz]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, get?_node_eq, hz]
    · have h0 : (k' == 0) = false := by simpa using hk'
      by_cases hk : k = 0
      · subst hk
        simp only [hz, ↓reduceIte, get?_node_eq, h0, Bool.false_eq_true]
        rw [ite_eq_right hk']
      · have hk0 : (k == 0) = false := by simpa using hk
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            simp only [he2', ↓reduceIte]
            rw [get?_setF_pure fuel z (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hne]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', ↓reduceIte]
            rw [ite_eq_right hne]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [get?_setF_pure fuel o (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]

theorem get?_insert_pure (m : NatMap α) (k : Nat) (x : α) (k' : Nat) :
    (m.insert k x).get? k' = if k' = k then some x else m.get? k' :=
  get?_setF_pure (k + 1) m k (some x) k' (Nat.lt_succ_self k)

end IxCC.Src.NatMap

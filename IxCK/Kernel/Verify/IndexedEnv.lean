module

public import IxCK.Kernel.Env.Indexed
public import IxCK.Kernel.Verify.KeyTrie
public import IxCK.Kernel.Verify.EqFast
public import IxCK.Kernel.Verify.EnvWF

public section

/-!
# Correctness of the immutable `FinalTrie` indexed environment (3.2)

Proves:
* `FinalTrieInv` (`allPos` + `uniqueCounters`) holds unconditionally for
  `mkFinalTrieFrom env₀ plannedNew` and `mkFinalTrie planned`.
* `EnvAgree final limit env` (`∀ k, indexedFind? final limit k = env.find? k`)
  holds unconditionally at the initial frontier (`mkFinalTrieFrom_agree`,
  `mkFinalTrie_agree`), is preserved across immutable `slotAdvance?` steps
  (`EnvAgree.step_slot`), and is preserved unconditionally across `overlay`
  and `overlayList` (`EnvAgree.overlay`, `EnvAgree.overlayList`).
* Every first-order `*Idx` environment helper agrees identically with its
  `Env`-based specification under `EnvAgree final limit env`.
-/

namespace Ix.Kernel

/-- Pointwise lookup agreement between `(final, limit)` and a reference `Env`. -/
abbrev EnvAgree (final : FinalTrie md) (limit : Nat) (env : Env md) : Prop :=
  ∀ k : Key md, indexedFind? final limit k = env.find? k

/-- Structural invariant on a `FinalTrie`: every stored counter is strictly
positive (`≥ 1`), globally unique across keys, and stored under its own key name. -/
structure FinalTrieInv (final : FinalTrie md) : Prop where
  allPos : ∀ k c ci, final.find? k = some (c, ci) → 1 ≤ c
  unique : ∀ k₁ k₂ c ci₁ ci₂,
    final.find? k₁ = some (c, ci₁) → final.find? k₂ = some (c, ci₂) → k₁ = k₂
  nameEq : ∀ k c ci, final.find? k = some (c, ci) → ci.name = k

private theorem env_find?_cons (ci : ConstantInfo md) (env : Env md) (k : Key md) :
    (⟨ci :: env.consts⟩ : Env md).find? k = if ci.name = k then some ci else env.find? k := by
  unfold Env.find?
  simp only [List.find?_cons]
  by_cases h : ci.name = k
  · have hb : (ci.name == k) = true := beq_iff_eq.mpr h
    rw [hb, if_pos h]
  · have hb : (ci.name == k) = false := beq_false_of_ne h
    rw [hb, if_neg h]

/-! ## `KeyTrie.WF` preservation for `FinalTrie` constructors -/

theorem FinalTrie.WF_overlay {final : FinalTrie md} (hwf : final.WF) (ci : ConstantInfo md) :
    (final.overlay ci).WF :=
  KeyTrie.WF_insert hwf ci.name (0, ci)

theorem FinalTrie.WF_overlayList {final : FinalTrie md} (hwf : final.WF) :
    ∀ added : List (ConstantInfo md), (final.overlayList added).WF
  | [] => hwf
  | ci :: rest => FinalTrie.WF_overlay (FinalTrie.WF_overlayList hwf rest) ci

theorem mkFinalTrieGo_wf :
    ∀ (l : List (ConstantInfo md)) (t : FinalTrie md) (next : Nat),
      t.WF → (mkFinalTrieGo t next l).WF
  | [], _, _, hwf => hwf
  | ci :: rest, t, next, hwf => by
    simp only [mkFinalTrieGo]
    apply mkFinalTrieGo_wf rest _ (next + 1)
    split
    · exact KeyTrie.WF_insert hwf ci.name (next, ci)
    · exact hwf

theorem mkFinalTrieFrom_wf (env₀ : Env md) (plannedNew : List (ConstantInfo md)) :
    (mkFinalTrieFrom env₀ plannedNew).WF :=
  mkFinalTrieGo_wf plannedNew _ _ (mkFinalTrieGo_wf env₀.consts _ _ KeyTrie.WF_empty)

theorem mkFinalTrie_wf (planned : List (ConstantInfo md)) :
    (mkFinalTrie planned).WF :=
  mkFinalTrieGo_wf planned _ _ KeyTrie.WF_empty

/-! ## `TrieSlotInv` and unconditional `FinalTrieInv` / `EnvAgree` -/

/-- Stronger induction invariant for `mkFinalTrieGo t next l`. -/
private structure TrieSlotInv (t : FinalTrie md) (next : Nat) : Prop where
  wf : t.WF
  bound : ∀ k c ci, t.find? k = some (c, ci) → 1 ≤ c ∧ c < next
  unique : ∀ k₁ k₂ c ci₁ ci₂,
    t.find? k₁ = some (c, ci₁) → t.find? k₂ = some (c, ci₂) → k₁ = k₂
  nameEq : ∀ k c ci, t.find? k = some (c, ci) → ci.name = k

private theorem trieSlotInv_empty : TrieSlotInv (KeyTrie.empty : FinalTrie md) 1 where
  wf := KeyTrie.WF_empty
  bound := fun k _ _ h => by rw [KeyTrie.find?_empty] at h; exact nomatch h
  unique := fun k₁ _ _ _ _ h₁ _ => by rw [KeyTrie.find?_empty] at h₁; exact nomatch h₁
  nameEq := fun k _ _ h => by rw [KeyTrie.find?_empty] at h; exact nomatch h

private theorem trieSlotInv_step {t : FinalTrie md} {next : Nat} (hnext : 1 ≤ next)
    (hinv : TrieSlotInv t next) (ci : ConstantInfo md) :
    TrieSlotInv (if (t.find? ci.name).isNone then t.insert ci.name (next, ci) else t)
      (next + 1) := by
  by_cases hnone : (t.find? ci.name).isNone = true
  · rw [if_pos hnone]
    refine ⟨KeyTrie.WF_insert hinv.wf ci.name (next, ci), ?_, ?_, ?_⟩
    · intro k c ci' hk
      rw [KeyTrie.find?_insert hinv.wf] at hk
      by_cases heq : k = ci.name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, _⟩ := hk
        exact ⟨hnext, Nat.lt_succ_self _⟩
      · have hne : (k == ci.name) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨h1, h2⟩ := hinv.bound k c ci' hk
        exact ⟨h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩
    · intro k₁ k₂ c ci₁ ci₂ h₁ h₂
      rw [KeyTrie.find?_insert hinv.wf] at h₁ h₂
      by_cases heq₁ : k₁ = ci.name
      · by_cases heq₂ : k₂ = ci.name
        · exact heq₁.trans heq₂.symm
        · subst heq₁
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁
          have hne₂ : (k₂ == ci.name) = false := beq_false_of_ne heq₂
          simp only [hne₂, Bool.false_eq_true, ↓reduceIte] at h₂
          have hlt := (hinv.bound k₂ c ci₂ h₂).2
          omega
      · by_cases heq₂ : k₂ = ci.name
        · subst heq₂
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₂
          have hne₁ : (k₁ == ci.name) = false := beq_false_of_ne heq₁
          simp only [hne₁, Bool.false_eq_true, ↓reduceIte] at h₁
          have hlt := (hinv.bound k₁ c ci₁ h₁).2
          omega
        · have hne₁ : (k₁ == ci.name) = false := beq_false_of_ne heq₁
          have hne₂ : (k₂ == ci.name) = false := beq_false_of_ne heq₂
          simp only [hne₁, Bool.false_eq_true, ↓reduceIte] at h₁
          simp only [hne₂, Bool.false_eq_true, ↓reduceIte] at h₂
          exact hinv.unique k₁ k₂ c ci₁ ci₂ h₁ h₂
    · intro k c ci' hk
      rw [KeyTrie.find?_insert hinv.wf] at hk
      by_cases heq : k = ci.name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨_, rfl⟩ := hk
        rfl
      · have hne : (k == ci.name) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
        exact hinv.nameEq k c ci' hk
  · rw [if_neg hnone]
    refine ⟨hinv.wf, ?_, hinv.unique, hinv.nameEq⟩
    intro k c ci' hk
    obtain ⟨h1, h2⟩ := hinv.bound k c ci' hk
    exact ⟨h1, Nat.lt_trans h2 (Nat.lt_succ_self _)⟩

private theorem mkFinalTrieGo_slotInv :
    ∀ (l : List (ConstantInfo md)) (t : FinalTrie md) (next : Nat),
      1 ≤ next → TrieSlotInv t next →
      TrieSlotInv (mkFinalTrieGo t next l) (next + l.length)
  | [], t, next, _, hinv => by simpa [mkFinalTrieGo] using hinv
  | ci :: rest, t, next, hnext, hinv => by
    simp only [mkFinalTrieGo, List.length_cons]
    have h1 := trieSlotInv_step hnext hinv ci
    have h2 := mkFinalTrieGo_slotInv rest _ (next + 1) (by omega) h1
    have heq : next + 1 + rest.length = next + (rest.length + 1) := by omega
    rw [heq] at h2
    exact h2

/-- Existing entries in `t` are never overwritten by `mkFinalTrieGo`. -/
theorem mkFinalTrieGo_preserves :
    ∀ (l : List (ConstantInfo md)) (t : FinalTrie md) (next : Nat)
      (k : Key md) (v : Nat × ConstantInfo md),
      t.WF → t.find? k = some v → (mkFinalTrieGo t next l).find? k = some v
  | [], _, _, _, _, _, hk => hk
  | ci :: rest, t, next, k, v, hwf, hk => by
    simp only [mkFinalTrieGo]
    by_cases hnone : (t.find? ci.name).isNone = true
    · rw [if_pos hnone]
      apply mkFinalTrieGo_preserves rest _ (next + 1) k v (KeyTrie.WF_insert hwf _ _)
      rw [KeyTrie.find?_insert hwf]
      by_cases heq : k = ci.name
      · rw [← heq, hk] at hnone; exact nomatch hnone
      · have hne : (k == ci.name) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hk
    · rw [if_neg hnone]
      exact mkFinalTrieGo_preserves rest t (next + 1) k v hwf hk

/-- Any new entry added by `mkFinalTrieGo t next l` has counter `≥ next`. -/
theorem mkFinalTrieGo_new_ge :
    ∀ (l : List (ConstantInfo md)) (t : FinalTrie md) (next : Nat)
      (k : Key md) (c : Nat) (ci : ConstantInfo md),
      t.WF → t.find? k = none → (mkFinalTrieGo t next l).find? k = some (c, ci) → next ≤ c
  | [], _, _, _, _, _, _, hnone, hsome => by rw [mkFinalTrieGo, hnone] at hsome; exact nomatch hsome
  | hd :: rest, t, next, k, c, ci, hwf, hnone, hsome => by
    simp only [mkFinalTrieGo] at hsome
    by_cases hhd : (t.find? hd.name).isNone = true
    · rw [if_pos hhd] at hsome
      have hwf' := KeyTrie.WF_insert hwf hd.name (next, hd)
      by_cases heq : k = hd.name
      · have hins : (t.insert hd.name (next, hd)).find? k = some (next, hd) := by
          rw [KeyTrie.find?_insert hwf, beq_iff_eq.mpr heq]; rfl
        have hpres := mkFinalTrieGo_preserves rest _ (next + 1) k (next, hd) hwf' hins
        rw [hpres] at hsome
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hsome)
        exact Nat.le_refl _
      · have hnone' : (t.insert hd.name (next, hd)).find? k = none := by
          rw [KeyTrie.find?_insert hwf, beq_false_of_ne heq]; exact hnone
        exact Nat.le_trans (Nat.le_succ next)
          (mkFinalTrieGo_new_ge rest _ (next + 1) k c ci hwf' hnone' hsome)
    · rw [if_neg hhd] at hsome
      exact Nat.le_trans (Nat.le_succ next)
        (mkFinalTrieGo_new_ge rest t (next + 1) k c ci hwf hnone hsome)

/-- For any list `l` of constants, `mkFinalTrieGo t next l` matches `l.find?`
on keys not already in `t`, assigning counters in `[next, next + l.length)`. -/
private theorem mkFinalTrieGo_find?_spec :
    ∀ (l : List (ConstantInfo md)) (t : FinalTrie md) (next : Nat) (k : Key md),
      t.WF → t.find? k = none →
      match l.find? (fun c => c.name == k) with
      | some ci =>
        ∃ c, next ≤ c ∧ c < next + l.length ∧
          (mkFinalTrieGo t next l).find? k = some (c, ci)
      | none => (mkFinalTrieGo t next l).find? k = none
  | [], _, _, _, _, hnone => by simpa [mkFinalTrieGo] using hnone
  | hd :: rest, t, next, k, hwf, hnone => by
    simp only [mkFinalTrieGo, List.find?_cons, List.length_cons]
    by_cases heq : hd.name = k
    · have hbeq : (hd.name == k) = true := beq_iff_eq.mpr heq
      have hbeq' : (k == hd.name) = true := beq_iff_eq.mpr heq.symm
      have hhdNone : (t.find? hd.name).isNone = true := by rw [heq, hnone]; rfl
      simp only [hbeq, hhdNone, ↓reduceIte]
      have hins : (t.insert hd.name (next, hd)).find? k = some (next, hd) := by
        rw [KeyTrie.find?_insert hwf, hbeq']; rfl
      exact ⟨next, Nat.le_refl _, by omega,
        mkFinalTrieGo_preserves rest _ (next + 1) k (next, hd)
          (KeyTrie.WF_insert hwf _ _) hins⟩
    · have hbeq : (hd.name == k) = false := beq_false_of_ne heq
      have hbeq' : (k == hd.name) = false := beq_false_of_ne (Ne.symm heq)
      simp only [hbeq]
      have hwf' : (if (t.find? hd.name).isNone then t.insert hd.name (next, hd) else t).WF := by
        split
        · exact KeyTrie.WF_insert hwf _ _
        · exact hwf
      have hnone' :
          (if (t.find? hd.name).isNone then t.insert hd.name (next, hd) else t).find? k = none := by
        split
        · rw [KeyTrie.find?_insert hwf, hbeq']; exact hnone
        · exact hnone
      have ih := mkFinalTrieGo_find?_spec rest _ (next + 1) k hwf' hnone'
      cases hf : rest.find? (fun c => c.name == k) with
      | none => rw [hf] at ih; exact ih
      | some ci =>
        rw [hf] at ih
        obtain ⟨c, h1, h2, h3⟩ := ih
        exact ⟨c, by omega, by omega, h3⟩

/-- `mkFinalTrieFrom` unconditionally satisfies `FinalTrieInv`. -/
theorem mkFinalTrieFrom_inv (env₀ : Env md) (plannedNew : List (ConstantInfo md)) :
    FinalTrieInv (mkFinalTrieFrom env₀ plannedNew) := by
  unfold mkFinalTrieFrom
  have h1 := mkFinalTrieGo_slotInv env₀.consts KeyTrie.empty 1 (Nat.le_refl 1) trieSlotInv_empty
  have heq : 1 + env₀.consts.length = env₀.consts.length + 1 := Nat.add_comm _ _
  rw [heq] at h1
  have h2 := mkFinalTrieGo_slotInv plannedNew _ (env₀.consts.length + 1) (by omega) h1
  exact ⟨fun k c ci hk => (h2.bound k c ci hk).1, h2.unique, h2.nameEq⟩

/-- Every counter in `mkFinalTrieFrom env₀ plannedNew` is bounded by `env₀.consts.length + plannedNew.length`. -/
theorem mkFinalTrieFrom_bound (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    {k : Key md} {c : Nat} {ci : ConstantInfo md}
    (hk : (mkFinalTrieFrom env₀ plannedNew).find? k = some (c, ci)) :
    c ≤ env₀.consts.length + plannedNew.length := by
  unfold mkFinalTrieFrom at hk
  have h1 := mkFinalTrieGo_slotInv env₀.consts KeyTrie.empty 1 (Nat.le_refl 1) trieSlotInv_empty
  have heq : 1 + env₀.consts.length = env₀.consts.length + 1 := Nat.add_comm _ _
  rw [heq] at h1
  have h2 := mkFinalTrieGo_slotInv plannedNew _ (env₀.consts.length + 1) (by omega) h1
  have hlt := (h2.bound k c ci hk).2
  omega

/-- `mkFinalTrie` unconditionally satisfies `FinalTrieInv`. -/
theorem mkFinalTrie_inv (planned : List (ConstantInfo md)) :
    FinalTrieInv (mkFinalTrie planned) := by
  have h := mkFinalTrieGo_slotInv planned KeyTrie.empty 1 (Nat.le_refl 1) trieSlotInv_empty
  exact ⟨fun k c ci hk => (h.bound k c ci hk).1, h.unique, h.nameEq⟩

/-- Every counter in `mkFinalTrie planned` is bounded by `planned.length`. -/
theorem mkFinalTrie_bound (planned : List (ConstantInfo md))
    {k : Key md} {c : Nat} {ci : ConstantInfo md}
    (hk : (mkFinalTrie planned).find? k = some (c, ci)) :
    c ≤ planned.length := by
  have h := mkFinalTrieGo_slotInv planned KeyTrie.empty 1 (Nat.le_refl 1) trieSlotInv_empty
  have hlt := (h.bound k c ci hk).2
  omega

/-- `mkFinalTrieFrom env₀ plannedNew` agrees with `env₀` at `limit = env₀.consts.length`
unconditionally (for ANY `env₀` and ANY `plannedNew`). -/
theorem mkFinalTrieFrom_agree (env₀ : Env md) (plannedNew : List (ConstantInfo md)) :
    EnvAgree (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀ := by
  intro k
  unfold mkFinalTrieFrom indexedFind? Env.find?
  have hwfBase : (mkFinalTrieGo KeyTrie.empty 1 env₀.consts).WF :=
    mkFinalTrieGo_wf env₀.consts _ _ KeyTrie.WF_empty
  have hbase := mkFinalTrieGo_find?_spec env₀.consts KeyTrie.empty 1 k
    KeyTrie.WF_empty (KeyTrie.find?_empty k)
  cases hf : env₀.consts.find? (fun c => c.name == k) with
  | some ci =>
    rw [hf] at hbase
    obtain ⟨c, _, hlt, hfind⟩ := hbase
    have hpres := mkFinalTrieGo_preserves plannedNew _ (env₀.consts.length + 1) k (c, ci)
      hwfBase hfind
    rw [hpres]
    have hle : c ≤ env₀.consts.length := by omega
    simp only [hle, ↓reduceIte]
  | none =>
    rw [hf] at hbase
    cases hfin : (mkFinalTrieGo (mkFinalTrieGo KeyTrie.empty 1 env₀.consts)
        (env₀.consts.length + 1) plannedNew).find? k with
    | none => rfl
    | some p =>
      obtain ⟨pc, pci⟩ := p
      have hge := mkFinalTrieGo_new_ge plannedNew _ (env₀.consts.length + 1) k pc pci
        hwfBase hbase hfin
      have hnot : ¬ (pc ≤ env₀.consts.length) := by omega
      simp only [hnot, ↓reduceIte]

/-- `mkFinalTrie planned` agrees with `Env.empty` at `limit = 0`. -/
theorem mkFinalTrie_agree (planned : List (ConstantInfo md)) :
    EnvAgree (mkFinalTrie planned) 0 Env.empty := by
  intro k
  unfold indexedFind? Env.find? Env.empty
  cases hf : (mkFinalTrie planned).find? k with
  | none => rfl
  | some p =>
    obtain ⟨pc, pci⟩ := p
    have hpos := (mkFinalTrie_inv planned).allPos k pc pci hf
    have hnot : ¬ (pc ≤ 0) := by omega
    simp only [hnot, ↓reduceIte]
    rfl

/-! ## `EnvAgree` preservation theorems -/

/-- `EnvAgree` preserves `findProj?`. -/
theorem EnvAgree.findProj?_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (T : Key md) (idx : Nat) :
    indexedFindProj? final limit T idx = env.findProj? T idx := by
  unfold indexedFindProj? Env.findProj?
  rw [hag (projTableName T)]
  cases env.find? (projTableName T) with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- Advancing `limit → limit + 1` via a verified `slotAdvance?` step extends
`EnvAgree` to `⟨ci :: env.consts⟩` without mutating `final`. -/
theorem EnvAgree.step_slot {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hinv : FinalTrieInv final) (hag : EnvAgree final limit env)
    {ci : ConstantInfo md} {limit' : Nat}
    (hs : slotAdvance? final limit ci = some limit') :
    limit' = limit + 1 ∧ EnvAgree final limit' ⟨ci :: env.consts⟩ := by
  unfold slotAdvance? at hs
  cases hfind : final.find? ci.name with
  | none => rw [hfind] at hs; exact nomatch hs
  | some p =>
    rw [hfind] at hs
    dsimp only at hs
    by_cases hhit : (Nat.beq p.1 (limit + 1) && constantInfoEqFO p.2 ci) = true
    · rw [if_pos hhit] at hs
      obtain rfl := Option.some.inj hs
      simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hhit
      obtain ⟨hp1, hp2⟩ := hhit
      have hfind' : final.find? ci.name = some (limit + 1, ci) := by
        cases p; dsimp only at hp1 hp2; subst hp1; subst hp2; exact hfind
      refine ⟨rfl, fun k => ?_⟩
      rw [env_find?_cons]
      by_cases heq : ci.name = k
      · subst heq
        unfold indexedFind?
        rw [hfind']
        simp
      · rw [if_neg heq, ← hag k]
        unfold indexedFind?
        cases hfk : final.find? k with
        | none => rfl
        | some q =>
          obtain ⟨pc, pci⟩ := q
          by_cases hcle : pc ≤ limit
          · have hcle1 : pc ≤ limit + 1 := Nat.le_succ_of_le hcle
            simp only [hcle, hcle1, ↓reduceIte]
          · have hneq : pc ≠ limit + 1 := by
              intro hpeq
              rw [hpeq] at hfk
              exact heq (hinv.unique ci.name k (limit + 1) ci pci hfind' hfk)
            have hnot1 : ¬ (pc ≤ limit + 1) := by omega
            simp only [hcle, hnot1, ↓reduceIte]
    · rw [if_neg hhit] at hs; exact nomatch hs

/-- Advancing across a chronological list of constants extends `EnvAgree`. -/
theorem EnvAgree.step_slots {final : FinalTrie md} (hinv : FinalTrieInv final) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env : Env md},
      EnvAgree final limit env →
      slotAdvanceList? final limit cis = some limit' →
      EnvAgree final limit' ⟨cis.reverse ++ env.consts⟩
  | [], limit, limit', env, hag, hs => by
    simp only [slotAdvanceList?, Option.some.injEq] at hs
    subst hs
    simpa using hag
  | ci :: rest, limit, limit', env, hag, hs => by
    simp only [slotAdvanceList?] at hs
    cases h1 : slotAdvance? final limit ci with
    | none => rw [h1] at hs; exact nomatch hs
    | some mid =>
      rw [h1] at hs
      obtain ⟨_, hag1⟩ := hag.step_slot hinv h1
      have hag2 := EnvAgree.step_slots hinv hag1 hs
      simpa [List.reverse_cons, List.append_assoc] using hag2

/-- Advancing across a head-first prefix (`env'.consts = added ++ env.consts`)
extends `EnvAgree` cleanly. -/
theorem EnvAgree.step_slots_rev {final : FinalTrie md} (hinv : FinalTrieInv final)
    {added : List (ConstantInfo md)} {limit limit' : Nat} {env : Env md}
    (hag : EnvAgree final limit env)
    (hs : slotAdvanceRev? final limit added = some limit') :
    EnvAgree final limit' ⟨added ++ env.consts⟩ := by
  have h := EnvAgree.step_slots hinv hag hs
  simpa [List.reverse_reverse] using h

/-- Overlaying one constant at counter `0` preserves `EnvAgree` unconditionally
(given `final.WF`). -/
theorem EnvAgree.overlay {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hwf : final.WF) (hag : EnvAgree final limit env) (ci : ConstantInfo md) :
    EnvAgree (final.overlay ci) limit ⟨ci :: env.consts⟩ := by
  intro k
  unfold FinalTrie.overlay indexedFind?
  rw [KeyTrie.find?_insert hwf, env_find?_cons]
  by_cases heq : ci.name = k
  · have hbeq : (k == ci.name) = true := beq_iff_eq.mpr heq.symm
    rw [if_pos hbeq, if_pos heq]
    exact if_pos (Nat.zero_le limit)
  · have hbeq : (k == ci.name) = false := beq_false_of_ne (Ne.symm heq)
    rw [if_neg (by rw [hbeq]; decide), if_neg heq]
    exact hag k

/-- Overlaying a head-first list preserves `EnvAgree` unconditionally
(given `final.WF`). -/
theorem EnvAgree.overlayList {final : FinalTrie md} {limit : Nat} (hwf : final.WF) :
    ∀ (added : List (ConstantInfo md)) {env : Env md},
      EnvAgree final limit env →
      EnvAgree (final.overlayList added) limit ⟨added ++ env.consts⟩
  | [], _, hag => hag
  | ci :: rest, env, hag => by
    simp only [FinalTrie.overlayList, List.cons_append]
    exact (EnvAgree.overlayList hwf rest hag).overlay (FinalTrie.WF_overlayList hwf rest) ci

/-! ## Agreement of all `*Idx` helpers under `EnvAgree` -/

section Helpers

variable {final : FinalTrie md} {limit : Nat} {env : Env md}

private theorem natBle_max_eq_and (a b limit : Nat) :
    Nat.ble (if Nat.ble a b then b else a) limit = (Nat.ble a limit && Nat.ble b limit) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  by_cases hab : Nat.ble a b = true
  · rw [if_pos hab]
    have hle : a ≤ b := Nat.le_of_ble_eq_true hab
    exact ⟨fun h => ⟨Nat.ble_eq_true_of_le (Nat.le_trans hle (Nat.le_of_ble_eq_true h)), h⟩,
      fun h => h.2⟩
  · rw [if_neg hab]
    have hgt : b < a := by
      cases h : Nat.ble a b with
      | true => exact absurd h hab
      | false =>
        have hnot : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact nomatch h
        omega
    exact ⟨fun h => ⟨h, Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_lt hgt) (Nat.le_of_ble_eq_true h))⟩,
      fun h => h.1⟩

private theorem optBle_find? (hag : EnvAgree final limit env) (k : Key md) :
    (match final.find? k with | some p => Nat.ble p.1 limit | none => false) =
      (env.find? k).isSome := by
  rw [← hag k]
  unfold indexedFind?
  cases final.find? k with
  | none => rfl
  | some p =>
    dsimp only
    by_cases hle : p.1 ≤ limit
    · rw [if_pos hle, Nat.ble_eq_true_of_le hle, Option.isSome_some]
    · rw [if_neg hle, Option.isSome_none]
      cases hb : Nat.ble p.1 limit with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) hle

private theorem optBle_bind_max (o₁ o₂ : Option Nat) (limit : Nat) :
    (match (match o₁ with
            | none => none
            | some m₁ =>
              match o₂ with
              | none => none
              | some m₂ => some (if Nat.ble m₁ m₂ then m₂ else m₁)) with
     | some m => Nat.ble m limit
     | none => false) =
      ((match o₁ with | some m => Nat.ble m limit | none => false) &&
       (match o₂ with | some m => Nat.ble m limit | none => false)) := by
  cases o₁ with
  | none => rfl
  | some m₁ =>
    cases o₂ with
    | none => simp only [Bool.and_false]
    | some m₂ => exact natBle_max_eq_and m₁ m₂ limit

private theorem maxNatLitSlotFinal_ble (hag : EnvAgree final limit env) :
    (match maxNatLitSlotFinal final with | some m => Nat.ble m limit | none => false) =
      ((env.find? natName).isSome &&
       (env.find? natZeroName).isSome &&
       (env.find? natSuccName).isSome) := by
  unfold maxNatLitSlotFinal
  rw [← optBle_find? hag natName, ← optBle_find? hag natZeroName, ← optBle_find? hag natSuccName]
  cases final.find? natName with
  | none => rfl
  | some p0 =>
    cases final.find? natZeroName with
    | none => simp only [Bool.and_false, Bool.false_and]
    | some p1 =>
      cases final.find? natSuccName with
      | none => simp only [Bool.and_false]
      | some p2 =>
        dsimp only
        rw [natBle_max_eq_and, natBle_max_eq_and]

private theorem maxStrLitSlotFinal_ble (hag : EnvAgree final limit env) :
    (match maxStrLitSlotFinal final with | some m => Nat.ble m limit | none => false) =
      ((env.find? natName).isSome &&
       (env.find? natZeroName).isSome &&
       (env.find? natSuccName).isSome &&
       (env.find? stringName).isSome &&
       (env.find? stringOfListName).isSome &&
       (env.find? listName).isSome &&
       (env.find? listNilName).isSome &&
       (env.find? listConsName).isSome &&
       (env.find? charName).isSome &&
       (env.find? charOfNatName).isSome) := by
  unfold maxStrLitSlotFinal
  rw [← maxNatLitSlotFinal_ble hag, ← optBle_find? hag stringName,
    ← optBle_find? hag stringOfListName, ← optBle_find? hag listName,
    ← optBle_find? hag listNilName, ← optBle_find? hag listConsName,
    ← optBle_find? hag charName, ← optBle_find? hag charOfNatName]
  cases maxNatLitSlotFinal final with
  | none => rfl
  | some m0 =>
    cases final.find? stringName with
    | none => simp only [Bool.and_false, Bool.false_and]
    | some p1 =>
      cases final.find? stringOfListName with
      | none => simp only [Bool.and_false, Bool.false_and]
      | some p2 =>
        cases final.find? listName with
        | none => simp only [Bool.and_false, Bool.false_and]
        | some p3 =>
          cases final.find? listNilName with
          | none => simp only [Bool.and_false, Bool.false_and]
          | some p4 =>
            cases final.find? listConsName with
            | none => simp only [Bool.and_false, Bool.false_and]
            | some p5 =>
              cases final.find? charName with
              | none => simp only [Bool.and_false, Bool.false_and]
              | some p6 =>
                cases final.find? charOfNatName with
                | none => simp only [Bool.and_false]
                | some p7 =>
                  dsimp only
                  repeat rw [natBle_max_eq_and]

theorem constsResolveIdx_eq (hag : EnvAgree final limit env) :
    ∀ e : Expr md, constsResolveIdx final limit e = e.constsResolve env
  | .bvar _ | .sort _ => Nat.ble_eq_true_of_le (Nat.zero_le limit)
  | .lit (.natVal _) => maxNatLitSlotFinal_ble hag
  | .lit (.strVal _) => maxStrLitSlotFinal_ble hag
  | .const n _ => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    have h := optBle_find? hag n
    cases hf : final.find? n with
    | none => rw [hf] at h; exact h
    | some p => rw [hf] at h; exact h
  | .fvar _ ty => constsResolveIdx_eq hag ty
  | .app f a => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    rw [optBle_bind_max]
    exact congrArg₂ (· && ·) (constsResolveIdx_eq hag f) (constsResolveIdx_eq hag a)
  | .lam ty b _ => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    rw [optBle_bind_max]
    exact congrArg₂ (· && ·) (constsResolveIdx_eq hag ty) (constsResolveIdx_eq hag b)
  | .forallE ty b _ => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    rw [optBle_bind_max]
    exact congrArg₂ (· && ·) (constsResolveIdx_eq hag ty) (constsResolveIdx_eq hag b)
  | .letE ty v b _ => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    rw [← constsResolveIdx_eq hag ty, ← constsResolveIdx_eq hag v, ← constsResolveIdx_eq hag b]
    unfold constsResolveIdx
    cases maxConstSlotFinal final ty with
    | none => rfl
    | some mt =>
      cases maxConstSlotFinal final v with
      | none => simp only [Bool.and_false, Bool.false_and]
      | some mv =>
        cases maxConstSlotFinal final b with
        | none => simp only [Bool.and_false]
        | some mb =>
          dsimp only
          rw [natBle_max_eq_and, natBle_max_eq_and]
  | .proj s _ e => by
    unfold constsResolveIdx maxConstSlotFinal Expr.constsResolve
    rw [← optBle_find? hag s, ← constsResolveIdx_eq hag e]
    unfold constsResolveIdx
    cases final.find? s with
    | none => rfl
    | some ps =>
      cases maxConstSlotFinal final e with
      | none => simp only [Bool.and_false]
      | some me => exact natBle_max_eq_and ps.1 me limit

theorem natLitSupportedIdx_eq (hag : EnvAgree final limit env) :
    natLitSupportedIdx final limit = natLitSupported env := by
  simp only [natLitSupportedIdx, natLitSupported, natIndOkFO_eq, natZeroOkFO_eq,
    natSuccOkFO_eq, hag]

theorem strLitSupportedIdx_eq (hag : EnvAgree final limit env) :
    strLitSupportedIdx final limit = strLitSupported env := by
  simp only [strLitSupportedIdx, strLitSupported, natLitSupportedIdx_eq hag,
    simpleTypeOneOkFO_eq_string, stringOfListTyOkFO_eq,
    listTyOkFO_eq, listNilTyOkFO_eq, listConsTyOkFO_eq, charOfNatTyOkFO_eq, hag]
  have hsc : stringTyOk (env.find? charName) = charTyOk (env.find? charName) :=
    (simpleTypeOneOkFO_eq_string _).symm.trans (simpleTypeOneOkFO_eq_char _)
  rw [hsc]

theorem litToCtorIfNatIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    litToCtorIfNatIdx final limit e = litToCtorIfNat env e := by
  cases e with
  | lit l =>
    cases l with
    | natVal _ => simp only [litToCtorIfNatIdx, litToCtorIfNat, natLitSupportedIdx_eq hag]
    | strVal _ => rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => rfl

theorem isCtorAppIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    isCtorAppIdx final limit e = isCtorApp env e := by
  unfold isCtorAppIdx isCtorApp
  cases e.getAppFn with
  | const c _ =>
    dsimp only
    rw [hag c]
    cases env.find? c with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem isUnitLikeTyIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    isUnitLikeTyIdx final limit e = isUnitLikeTy env e := by
  cases e with
  | const c _ =>
    unfold isUnitLikeTyIdx isUnitLikeTy
    simp only [keyEqFO_eq, hag]
    congr 1
    · congr 1
      cases env.find? punitName with
      | none => rfl
      | some ci => cases ci <;> rfl
    · cases env.find? punitRecName with
      | none => rfl
      | some ci =>
        cases ci with
        | recInfo _ _ _ rules =>
          cases rules with
          | nil => rfl
          | cons _ rest => cases rest <;> simp only [natBeq_eq_beq]
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
        | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldDefinitionIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    unfoldDefinitionIdx final limit e = unfoldDefinition env e := by
  unfold unfoldDefinitionIdx unfoldDefinition
  cases e.getAppFn with
  | const n us =>
    dsimp only
    rw [hag n, Expr.getAppArgsFast_eq]
    cases env.find? n with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo cv value _ =>
        simp only [exprInstLevelParamsFO_eq, natBeq_eq_true]
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldableHeadIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    unfoldableHeadIdx final limit e = unfoldableHead env e := by
  unfold unfoldableHeadIdx unfoldableHead
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    rw [hag n]
    cases env.find? n with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo _ _ _ => exact natBeq_eq_beq _ _
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem headHintIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    headHintIdx final limit e = headHint env e := by
  unfold headHintIdx headHint
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    rw [hag n]
    cases env.find? n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldInfoIdx_unfold_eq (hag : EnvAgree final limit env) {e : Expr md}
    {info : UnfoldInfo md} (h : unfoldInfoIdx final limit e = some info) :
    unfoldDefinition env e = some (applyUnfoldInfo info e) := by
  unfold unfoldInfoIdx at h
  unfold unfoldDefinition applyUnfoldInfo
  cases hfn : e.getAppFn with
  | const n us =>
    simp only [hfn] at h
    rw [hag n] at h
    cases hf : env.find? n with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      cases ci with
      | defnInfo cv value hint =>
        dsimp only at h
        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
        · rw [if_pos hlen] at h
          obtain rfl := Option.some.inj h
          have heq : us.length = cv.levelParams.length := Nat.eq_of_beq_eq_true hlen
          simp only [hf, heq, ↓reduceIte, exprInstLevelParamsFO_eq, Expr.getAppArgsFast_eq]
        · rw [if_neg hlen] at h; exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => simp only [hfn] at h; exact nomatch h

theorem natOpCodIdx_eq (hag : EnvAgree final limit env) (c : Key md) (e : Expr md) :
    natOpCodIdx final limit c e = natOpCod env c e := by
  unfold natOpCodIdx natOpCod
  simp only [keyEqFO_eq, isConstNilFO_eq, isSortOneFO_eq, hag, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  by_cases hc : c = natBeqName ∨ c = natBleName
  · simp only [hc, ↓reduceIte]
    cases env.find? boolName <;> rfl
  · simp only [hc, ↓reduceIte]

theorem natOpTyPinnedIdx_eq (hag : EnvAgree final limit env) (c : Key md) (ty : Expr md) :
    natOpTyPinnedIdx final limit c ty = natOpTyPinned env c ty := by
  unfold natOpTyPinnedIdx natOpTyPinned
  simp only [keyEqFO_eq, beq_iff_eq]
  by_cases hc : c = natPredName
  · simp only [hc, ↓reduceIte]
    cases ty with
    | forallE _ _ _ => simp only [isConstNilFO_eq, natOpCodIdx_eq hag]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  · simp only [hc, ↓reduceIte]
    cases ty with
    | forallE _ inner _ =>
      cases inner with
      | forallE _ _ _ => simp only [isConstNilFO_eq, natOpCodIdx_eq hag, Bool.and_assoc]
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => simp
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

theorem natOpStoredOkIdx_eq (hag : EnvAgree final limit env) (n : Key md) :
    natOpStoredOkIdx final limit n = natOpStoredOk env n := by
  unfold natOpStoredOkIdx natOpStoredOk
  rw [hag n]
  cases env.find? n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo _ _ _ => simp only [natOpTyPinnedIdx_eq hag]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem allNatOpDefsEmptyIdx_eq (hag : EnvAgree final limit env) :
    ∀ ks : List (Key md),
      allNatOpDefsEmptyIdx final limit ks =
        ks.all (fun n => match env.find? n with
          | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
          | _ => false)
  | [] => rfl
  | n :: rest => by
    simp only [allNatOpDefsEmptyIdx, List.all_cons, hag n, allNatOpDefsEmptyIdx_eq hag rest]
    cases env.find? n with
    | none => rfl
    | some ci => cases ci <;> rfl

theorem allNatOpStoredOkIdx_eq (hag : EnvAgree final limit env) :
    ∀ ks : List (Key md),
      allNatOpStoredOkIdx final limit ks = ks.all (natOpStoredOk env)
  | [] => rfl
  | n :: rest => by
    simp only [allNatOpStoredOkIdx, List.all_cons, natOpStoredOkIdx_eq hag n,
      allNatOpStoredOkIdx_eq hag rest]

theorem natOpGuardIdx_eq (hag : EnvAgree final limit env) (c : Key md) :
    natOpGuardIdx final limit c = natOpGuard env c := by
  unfold natOpGuardIdx natOpGuard
  simp only [natLitSupportedIdx_eq hag, natOpDepsFO_eq, allNatOpDefsEmptyIdx_eq hag,
    keyEqFO_eq, keyListContainsFO_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hag]
  congr 1

theorem natOpStoredIdx_eq (hag : EnvAgree final limit env) (c : Key md) :
    natOpStoredIdx final limit c = natOpStored env c := by
  unfold natOpStoredIdx natOpStored
  rw [hag c]
  cases env.find? c with
  | none => rfl
  | some ci => cases ci <;> rfl

theorem towerSlotsAllIdx_eq (hag : EnvAgree final limit env) (T : Key md) :
    ∀ nF : Nat, towerSlotsAllIdx final limit T nF = towerSlotsAll env T nF
  | 0 => rfl
  | n + 1 => by
    simp only [towerSlotsAllIdx, towerSlotsAll, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [towerSlotsAllIdx_eq hag T n, hag.findProj?_eq]
    rfl

theorem recSlotsAllIdx_eq (hag : EnvAgree final limit env) (T : Key md) :
    ∀ nF : Nat, recSlotsAllIdx final limit T nF = recSlotsAll env T nF
  | 0 => rfl
  | n + 1 => by
    simp only [recSlotsAllIdx, recSlotsAll, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [recSlotsAllIdx_eq hag T n, hag (projFnName T n)]
    cases env.find? (projFnName T n) with
    | none => rfl
    | some ci => cases ci <;> rfl

private theorem etaProjsTowerAcc_eq (T : Key md) (b : Expr md) :
    ∀ (n : Nat) (acc : List (Expr md)),
      etaProjsTowerAcc T b n acc = ((List.range n).map fun j => Expr.proj T j b) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [etaProjsTowerAcc, etaProjsTowerAcc_eq T b n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem etaProjsRecAcc_eq (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) :
    ∀ (n : Nat) (acc : List (Expr md)),
      etaProjsRecAcc T us targs b n acc =
        ((List.range n).map fun j =>
          Expr.mkAppN (.const (projFnName T j) us) (targs ++ [b])) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [etaProjsRecAcc, etaProjsRecAcc_eq T us targs b n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

theorem etaProjsIdx_eq (hag : EnvAgree final limit env) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjsIdx final limit T us targs b nF = etaProjs env T us targs b nF := by
  simp only [etaProjsIdx, etaProjs, towerSlotsAllIdx_eq hag, etaProjsTowerAcc_eq,
    etaProjsRecAcc_eq, List.append_nil]

theorem etaCtorShapeIdx_eq (hag : EnvAgree final limit env) (a : Expr md) :
    etaCtorShapeIdx final limit a = etaCtorShape env a := by
  unfold etaCtorShapeIdx etaCtorShape
  cases a.getAppFn with
  | const c _ =>
    dsimp only
    rw [hag c, Expr.getAppArgsFast_eq]
    cases env.find? c with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo _ cnP cnF => exact natBeq_eq_beq _ _
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
      | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem etaFabArgsEIdx_eq (hag : EnvAgree final limit env) (T : Key md) (ust : List Level)
    (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsEIdx final limit T ust targs major nF = etaFabArgsE env T ust targs major nF := by
  simp only [etaFabArgsEIdx, etaFabArgsE, etaProjsIdx_eq hag]

private theorem allHypsSubstResolveIdx_eq (hag : EnvAgree final limit env) (c : Key md)
    (annVal : Expr md) :
    ∀ hyps : List (Expr md),
      allHypsSubstResolveIdx final limit c annVal hyps =
        (hyps.map (Expr.substConst0 c annVal)).all (fun h => h.constsResolve env)
  | [] => rfl
  | h :: rest => by
    simp only [allHypsSubstResolveIdx, List.map_cons, List.all_cons, exprSubstConst0FO_eq,
      constsResolveIdx_eq hag, allHypsSubstResolveIdx_eq hag c annVal rest]

theorem divModCertGuardIdx_eq (hag : EnvAgree final limit env) (c : Key md)
    (annVal : Expr md) (hyps : List (Expr md)) (eqE proof : Expr md) :
    divModCertGuardIdx final limit c annVal hyps eqE proof =
      divModCertGuard env c annVal hyps eqE proof := by
  simp only [divModCertGuardIdx, divModCertGuard, looseBVarsBoundedFO_eq, hasFvarFO_eq,
    exprSubstConstAllFO_eq, exprSubstConst0FO_eq, exprAllLevelParamsDefinedFO_eq,
    constsResolveIdx_eq hag, allHypsSubstResolveIdx_eq hag]

theorem divModEnvGuardIdx_eq (hag : EnvAgree final limit env) (c : Key md) :
    divModEnvGuardIdx final limit c = divModEnvGuard env c := by
  unfold divModEnvGuardIdx divModEnvGuard
  simp only [natOpGuardIdx_eq hag, natOpDepsFO_eq, allNatOpStoredOkIdx_eq hag,
    optIsEqAFO_eq, hag]
  cases env.find? boolTrueName <;> cases env.find? boolFalseName <;>
    simp only [isConstNilFO_eq]

private theorem allDivModCertsGuardIdx_eq (hag : EnvAgree final limit env) (c : Key md)
    (annVal : Expr md) :
    ∀ (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)),
      allDivModCertsGuardIdx final limit c annVal stmts proofs =
        (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (hyps, eqE) :: srest, proof :: prest => by
    simp only [allDivModCertsGuardIdx, List.zip_cons_cons, List.all_cons,
      divModCertGuardIdx_eq hag, allDivModCertsGuardIdx_eq hag c annVal srest prest]

theorem divModCertsGuardIdx_eq (hag : EnvAgree final limit env) (proofs : List (Expr md))
    (c : Key md) (annVal : Expr md) :
    divModCertsGuardIdx proofs final limit c annVal = divModCertsGuard proofs env c annVal := by
  simp only [divModCertsGuardIdx, divModCertsGuard, divModCertStmtsFO_eq,
    allDivModCertsGuardIdx_eq hag]

theorem stdAxiomOkIdx_eq (hag : EnvAgree final limit env) (cvA : ConstantVal md) :
    stdAxiomOkIdx final limit cvA = stdAxiomOk env cvA := by
  unfold stdAxiomOkIdx stdAxiomOk
  simp only [keyEqFO_eq, beq_iff_eq, optIsEqAFO_eq, constantValMatchesPinFO_eq, hag]
  by_cases h1 : cvA.name = propextName
  · simp only [h1, ↓reduceIte]
    congr 1; congr 1
    · congr 1
      · congr 1
        · rw [Bool.eq_iff_iff]; simp
        · cases env.find? iffName with
          | none => rfl
          | some ci => cases ci <;> rfl
      · cases env.find? iffIntroName with
        | none => rfl
        | some ci =>
          cases ci with
          | ctorInfo _ nP nF =>
            rcases nP with _ | _ | _ | _ <;> rcases nF with _ | _ | _ | _ <;> rfl
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
          | projInfo _ => rfl
    · cases env.find? iffRecName with
      | none => rfl
      | some ci =>
        cases ci with
        | recInfo _ mI rP _ =>
          rcases mI with _ | _ | _ | _ | _ | _ <;> rcases rP with _ | _ | _ | _ | _ | _ <;> rfl
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
        | projInfo _ => rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cvA.name = choiceName
    · simp only [h2, ↓reduceIte]
      congr 1; congr 1
      · congr 1
        · cases env.find? nonemptyName with
          | none => rfl
          | some ci => cases ci <;> rfl
        · cases env.find? nonemptyIntroName with
          | none => rfl
          | some ci =>
            cases ci with
            | ctorInfo _ nP nF =>
              rcases nP with _ | _ | _ <;> rcases nF with _ | _ | _ <;> rfl
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
            | projInfo _ => rfl
      · cases env.find? nonemptyRecName with
        | none => rfl
        | some ci =>
          cases ci with
          | recInfo _ mI rP _ =>
            rcases mI with _ | _ | _ | _ | _ <;> rcases rP with _ | _ | _ | _ | _ <;> rfl
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
          | projInfo _ => rfl
    · simp only [h2, ↓reduceIte]

theorem headTypePWIdx_eq (hag : EnvAgree final limit env) (e : Expr md) (n : Nat) :
    headTypePWIdx final limit e n = headTypePW env.find? e n := by
  cases e with
  | const I us =>
    unfold headTypePWIdx headTypePW
    dsimp only
    rw [hag I]
    cases env.find? I with
    | none => rfl
    | some ci =>
      dsimp only
      cases ci.isTowerEntry with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · simp only [hlen, natBeq_refl, ↓reduceIte]
          cases residualPW (ci.toConstantVal.type.peelNeverPis n) with
          | none => rfl
          | some pw => simp only [substPWFO_eq]; rfl
        · have hbf : Nat.beq us.length ci.toConstantVal.levelParams.length = false :=
            natBeq_eq_false_of_ne hlen
          simp only [hlen, hbf, Bool.false_eq_true, ↓reduceIte]
  | fvar _ _ | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem typeSortPWIdx_eq (hag : EnvAgree final limit env) (T : Expr md) :
    typeSortPWIdx final limit T = typeSortPW env.find? T := by
  cases T with
  | forallE _ _ _ | sort _ => rfl
  | const _ _ | fvar _ _ | app _ _ =>
    simp only [typeSortPWIdx, typeSortPW, Expr.getAppFn, Expr.numArgs, headTypePWIdx_eq hag]
  | bvar _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp only [typeSortPWIdx, typeSortPW, Expr.getAppFn, Expr.numArgs, headTypePW]

theorem headProofPWIdx_eq (hag : EnvAgree final limit env) (e : Expr md) :
    headProofPWIdx final limit e = headProofPW env.find? e := by
  cases e with
  | const c us =>
    unfold headProofPWIdx headProofPW
    dsimp only
    rw [hag c]
    cases env.find? c with
    | none => rfl
    | some ci =>
      dsimp only
      cases ci.isTowerEntry with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · simp only [hlen, natBeq_refl, ↓reduceIte, typeSortPWIdx_eq hag]
          cases typeSortPW env.find? ci.toConstantVal.type with
          | none => rfl
          | some pw => simp only [substPWFO_eq]; rfl
        · have hbf : Nat.beq us.length ci.toConstantVal.levelParams.length = false :=
            natBeq_eq_false_of_ne hlen
          simp only [hlen, hbf, Bool.false_eq_true, ↓reduceIte]
  | fvar _ ty => exact typeSortPWIdx_eq hag ty
  | sort _ | forallE _ _ _ | lit _ | bvar _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    rfl

theorem proofPWIdx_eq (hag : EnvAgree final limit env) (a : Expr md) :
    proofPWIdx final limit a = proofPW env.find? a := by
  cases a with
  | lam _ _ _ => rfl
  | const _ _ | fvar _ _ | app _ _ =>
    simp only [proofPWIdx, proofPW, Expr.getAppFn, headProofPWIdx_eq hag]
  | sort _ | forallE _ _ _ | lit _ | bvar _ | letE _ _ _ _ | proj _ _ _ =>
    simp only [proofPWIdx, proofPW, Expr.getAppFn, headProofPW]

theorem notProofIdx_eq (hag : EnvAgree final limit env) (a : Expr md) :
    notProofIdx final limit a = notProofFast env.find? a := by
  unfold notProofIdx notProofFast
  rw [proofPWIdx_eq hag]
  cases proofPW env.find? a with
  | none => rfl
  | some pw => simp only [pwIsPropFO_eq]

theorem isProofIdx_eq (hag : EnvAgree final limit env) (a : Expr md) :
    isProofIdx final limit a = isProofFast env.find? a := by
  unfold isProofIdx isProofFast
  rw [proofPWIdx_eq hag]
  cases proofPW env.find? a with
  | none => rfl
  | some pw => simp only [pwIsPropFO_eq]

theorem proofFastPairIdx_yes (hag : EnvAgree final limit env) {a b : Expr md}
    (h : proofFastPairIdx final limit a b = .yes) :
    isProofFast env.find? a = true ∧ isProofFast env.find? b = true := by
  unfold proofFastPairIdx at h
  rw [proofPWIdx_eq hag a, proofPWIdx_eq hag b] at h
  cases ha : proofPW env.find? a with
  | none =>
    rw [ha] at h
    cases hb : proofPW env.find? b with
    | none => rw [hb] at h; exact nomatch h
    | some pwb => rw [hb] at h; dsimp only at h; split at h <;> exact nomatch h
  | some pwa =>
    rw [ha] at h; dsimp only at h
    by_cases hpa : pwIsPropFO pwa = true
    · rw [if_pos hpa] at h
      cases hb : proofPW env.find? b with
      | none => rw [hb] at h; exact nomatch h
      | some pwb =>
        rw [hb] at h; dsimp only at h
        by_cases hpb : pwIsPropFO pwb = true
        · unfold isProofFast
          rw [ha, hb]
          dsimp only
          rw [← pwIsPropFO_eq, ← pwIsPropFO_eq]
          exact ⟨hpa, hpb⟩
        · rw [if_neg hpb] at h; exact nomatch h
    · rw [if_neg hpa] at h; exact nomatch h

theorem indFormerNamesFO_eq : ∀ block : List (ConstantInfo md),
    indFormerNamesFO block = indFormerNames block
  | [] => rfl
  | ci :: rest => by cases ci <;> simp [indFormerNamesFO, indFormerNames, indFormerNamesFO_eq rest]

theorem indCtorNamesFO_eq : ∀ block : List (ConstantInfo md),
    indCtorNamesFO block = indCtorNames block
  | [] => rfl
  | ci :: rest => by cases ci <;> simp [indCtorNamesFO, indCtorNames, indCtorNamesFO_eq rest]

theorem keysNodupFO_eq (ks : List (Key md)) :
    keysNodupFO ks = decide ks.Nodup := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  induction ks with
  | nil => simp [keysNodupFO]
  | cons k rest ih =>
    simp only [keysNodupFO, keyListContainsFO_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.nodup_cons, ih]

private theorem constsResolveShapeIdx_eq (hag : EnvAgree final limit env)
    (block : List (ConstantInfo md)) :
    ∀ e : Expr md,
      constsResolveShapeIdx final limit (indFormerNames block) e =
        e.constsResolveBy (indShapeHas env.find? block)
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy, indShapeHasIdx, indShapeHas,
      keyListContainsFO_eq, hag]
  | .lit (.strVal _) => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy, indShapeHasIdx, indShapeHas,
      keyListContainsFO_eq, hag]
  | .const n _ => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy, indShapeHasIdx, indShapeHas,
      keyListContainsFO_eq, hag]
  | .fvar _ ty => constsResolveShapeIdx_eq hag block ty
  | .app f a => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy,
      constsResolveShapeIdx_eq hag block f, constsResolveShapeIdx_eq hag block a]
  | .lam ty b _ => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy,
      constsResolveShapeIdx_eq hag block ty, constsResolveShapeIdx_eq hag block b]
  | .forallE ty b _ => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy,
      constsResolveShapeIdx_eq hag block ty, constsResolveShapeIdx_eq hag block b]
  | .letE ty v b _ => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy,
      constsResolveShapeIdx_eq hag block ty, constsResolveShapeIdx_eq hag block v,
      constsResolveShapeIdx_eq hag block b]
  | .proj s _ e => by
    simp only [constsResolveShapeIdx, Expr.constsResolveBy, indShapeHasIdx, indShapeHas,
      keyListContainsFO_eq, hag, constsResolveShapeIdx_eq hag block e]

private theorem indShapeBlockResolveIdx_eq (hag : EnvAgree final limit env)
    (block : List (ConstantInfo md)) :
    ∀ bs : List (ConstantInfo md),
      indShapeBlockResolveIdx final limit (indFormerNames block) bs =
        bs.all (fun ci => match ci with
          | .indInfo cv _ | .ctorInfo cv _ _ =>
            cv.type.constsResolveBy (indShapeHas env.find? block)
          | _ => true)
  | [] => rfl
  | ci :: rest => by
    cases ci with
    | indInfo cv _ | ctorInfo cv _ _ =>
      simp only [indShapeBlockResolveIdx, List.all_cons,
        constsResolveShapeIdx_eq hag block cv.type,
        indShapeBlockResolveIdx_eq hag block rest]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [indShapeBlockResolveIdx, List.all_cons, Bool.true_and,
        indShapeBlockResolveIdx_eq hag block rest]

private theorem indShapeCtorsFreshIdx_eq (hag : EnvAgree final limit env)
    (formers : List (Key md)) :
    ∀ cs : List (Key md),
      indShapeCtorsFreshIdx final limit formers cs =
        cs.all (fun c => (env.find? c).isNone && !formers.contains c)
  | [] => rfl
  | c :: rest => by
    simp only [indShapeCtorsFreshIdx, List.all_cons, keyListContainsFO_eq, hag c,
      indShapeCtorsFreshIdx_eq hag formers rest]

theorem indShapeOkIdx_eq (hag : EnvAgree final limit env) (block : List (ConstantInfo md)) :
    indShapeOkIdx final limit block = indShapeOk env.find? block := by
  unfold indShapeOkIdx indShapeOk
  dsimp only
  rw [indFormerNamesFO_eq, indCtorNamesFO_eq, indShapeBlockResolveIdx_eq hag,
    indShapeCtorsFreshIdx_eq hag, keysNodupFO_eq]
  rfl

theorem indShapeOk_idx_eq (hag : EnvAgree final limit env) (block : List (ConstantInfo md)) :
    indShapeOk (indexedFind? final limit) block = indShapeOk env.find? block := by
  have hf : indexedFind? final limit = env.find? := funext hag
  rw [hf]

theorem allExprsResolveIdx_eq (hag : EnvAgree final limit env) :
    ∀ es : List (Expr md),
      allExprsResolveIdx final limit es = es.all (·.constsResolve env)
  | [] => rfl
  | e :: rest => by
    simp only [allExprsResolveIdx, constsResolveIdx_eq hag, allExprsResolveIdx_eq hag rest,
      List.all_cons]

theorem natAddTyOkIdx_eq (hag : EnvAgree final limit env) :
    natAddTyOkIdx final limit = natAddTyOkFO (env.find? natAddName) := by
  unfold natAddTyOkIdx
  rw [hag natAddName]

end Helpers

theorem envAgree_empty : EnvAgree (KeyTrie.empty : FinalTrie md) 0 Env.empty := by
  intro k
  unfold indexedFind? Env.find? Env.empty
  rw [KeyTrie.find?_empty]
  rfl

/-- `mkTrieOfEnv env₀` is well-formed unconditionally. -/
theorem mkTrieOfEnv_wf (env₀ : Env md) : (mkTrieOfEnv env₀).WF :=
  FinalTrie.WF_overlayList KeyTrie.WF_empty env₀.consts

/-- `mkTrieOfEnv env₀` agrees with `env₀` at `limit = 0` unconditionally. -/
theorem mkTrieOfEnv_agree (env₀ : Env md) : EnvAgree (mkTrieOfEnv env₀) 0 env₀ := by
  unfold mkTrieOfEnv
  have h := EnvAgree.overlayList (final := KeyTrie.empty) (limit := 0)
    (env := Env.empty) KeyTrie.WF_empty env₀.consts envAgree_empty
  have heq : (⟨env₀.consts ++ Env.empty.consts⟩ : Env md) = env₀ := by
    cases env₀; simp [Env.empty]
  rwa [heq] at h

end Ix.Kernel

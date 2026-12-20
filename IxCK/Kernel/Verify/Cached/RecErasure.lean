module

public import IxCK.Kernel.Semantics.Inductives.LeanRecEqSound
public import IxCK.Kernel.Verify.Cached.StreamConsts

public section

/-!
# The stored side of recursor comparison

The wrapper walk can consume layers of a generated domain. On the stored
side it keeps the level spellings, keys and binder contracts and copies only
the generated binders' prop-ness data. Stored lets are compared by their
capture-avoiding ζ-reducts.
-/

namespace Ix.Kernel.Semantics

variable {md : Mode} {find? : Key md → Option (ConstantInfo md)}
  {lps : List LevelParam} {z : Bool}

private theorem zetaLets_eq_zeta (d : Expr md) : zetaLets d = d.zeta := by
  induction d <;> simp_all only [zetaLets, Expr.zeta]

private theorem leanPlain_reset {g d x : Expr md} (h : leanPlain lps g d = .ok x) :
    x.resetMeta = d.resetMeta := by
  induction d generalizing g x with
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    cases g <;> simp only [leanPlain] at h <;> try contradiction
    all_goals
      obtain ⟨_, _, hf, ha, rfl⟩ := leanBoth_map_ok h
      simp only [Expr.resetMeta, ihf hf, iha ha]
  | proj _ _ _ ih =>
    cases g <;> simp only [leanPlain] at h <;> try contradiction
    split at h
    · obtain ⟨_, he, rfl⟩ := except_map_ok h
      simp only [Expr.resetMeta, ih he]
    · contradiction
  | sort _ =>
    cases g <;> simp only [leanPlain] at h <;> try contradiction
    obtain ⟨_, hw, rfl⟩ := except_map_ok h
    rw [(leanLevel_ok hw).1]
  | const _ _ =>
    cases g <;> simp only [leanPlain] at h <;> try contradiction
    split at h
    · obtain ⟨_, hw, rfl⟩ := except_map_ok h
      rw [(leanLevels_ok hw).1]
    · contradiction
  | bvar _ | lit _ =>
    cases g <;> simp only [leanPlain] at h <;> try contradiction
    all_goals split at h <;> cases h <;> rfl
  | _ => cases g <;> exact nomatch h

private theorem leanPlainZ_annotOf {g d x : Expr md} (h : leanPlainZ lps z g d = .ok x) :
    AnnotOf d x := by
  unfold AnnotOf
  induction d generalizing g x with
  | letE =>
    rw [leanPlainZ_letE_eq] at h
    split at h
    · rw [leanPlain_reset h, zetaLets_eq_zeta]
    · contradiction
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    cases g <;> simp only [leanPlainZ] at h <;> try contradiction
    all_goals
      obtain ⟨_, _, hf, ha, rfl⟩ := leanBoth_map_ok h
      simp only [Expr.zeta, Expr.resetMeta, ihf hf, iha ha]
  | proj _ _ _ ih =>
    cases g <;> simp only [leanPlainZ] at h <;> try contradiction
    split at h
    · obtain ⟨_, he, rfl⟩ := except_map_ok h
      simp only [Expr.zeta, Expr.resetMeta, ih he]
    · contradiction
  | sort _ =>
    cases g <;> simp only [leanPlainZ] at h <;> try contradiction
    obtain ⟨_, hw, rfl⟩ := except_map_ok h
    rw [(leanLevel_ok hw).1]
    rfl
  | const _ _ =>
    cases g <;> simp only [leanPlainZ] at h <;> try contradiction
    split at h
    · obtain ⟨_, hw, rfl⟩ := except_map_ok h
      rw [(leanLevels_ok hw).1]
      rfl
    · contradiction
  | bvar _ | lit _ =>
    cases g <;> simp only [leanPlainZ] at h <;> try contradiction
    all_goals split at h <;> cases h <;> rfl
  | fvar => cases g <;> exact nomatch h

private theorem leanDomAddr_annotOf {fuel k k' : Nat} {g d x : Expr md}
    (h : leanDomAddr find? lps z fuel k g d = .ok (x, k')) : AnnotOf d x := by
  induction fuel generalizing k g with
  | zero => exact nomatch h
  | succ fuel ih =>
    simp only [leanDomAddr] at h
    split at h
    · rename_i y hy
      cases h
      exact leanPlainZ_annotOf hy
    · split at h
      · split at h
        · exact ih h
        · contradiction
      · contradiction
    · contradiction

private theorem leanDom_annotOf {g d x : Expr md} {k : Nat}
    (h : leanDom find? lps z g d = .ok (x, k)) : AnnotOf d x := by
  unfold leanDom at h
  split at h
  · split at h
    · exact leanDomAddr_annotOf h
    · split at h
      · obtain ⟨_, hx, he⟩ := except_map_ok h
        cases he
        exact leanPlainZ_annotOf hx
      · contradiction
  · exact leanDomAddr_annotOf h

mutual

private theorem leanBinders_annotOf :
    ∀ {fuel : Nat} {ps : List LeanPos} {e : LeanEnd} {g d x : Expr md} {c : List (List Nat)},
      leanBinders find? lps z fuel ps e g d = .ok (x, c) → AnnotOf d x
  | 0, _, _, _, _, _, _, h => nomatch h
  | _ + 1, [], .plain, _, _, _, _, h => by
    simp only [leanBinders] at h
    obtain ⟨_, hx, he⟩ := except_map_ok h
    cases he
    exact leanPlainZ_annotOf hx
  | _ + 1, [], .spine _, _, _, _, _, h => by
    simp only [leanBinders] at h
    exact leanSpine_annotOf h
  | _ + 1, _ :: _, _, g, d, _, _, h => by
    cases g <;> cases d <;> simp only [leanBinders] at h <;> try contradiction
    all_goals
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, ht, hb, he⟩ := leanBoth_map_ok h
      cases he
      have t := leanAt_annotOf ht
      have b := leanBinders_annotOf hb
      unfold AnnotOf at t b ⊢
      simp only [Expr.zeta, Expr.resetMeta, t, b]

private theorem leanAt_annotOf :
    ∀ {fuel : Nat} {p : LeanPos} {g d x : Expr md} {c : List Nat},
      leanAt find? lps z fuel p g d = .ok (x, c) → AnnotOf d x
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, .plain, _, _, _, _, h => by
    simp only [leanAt] at h
    obtain ⟨_, hx, he⟩ := except_map_ok h
    cases he
    exact leanPlainZ_annotOf hx
  | _ + 1, .lean, _, _, _, _, h => by
    simp only [leanAt] at h
    obtain ⟨⟨_, _⟩, hx, he⟩ := except_map_ok h
    cases he
    exact leanDom_annotOf hx
  | _ + 1, .motive, _, _, _, _, h
  | _ + 1, .minor _, _, _, _, _, h
  | _ + 1, .ih, _, _, _, _, h => by
    simp only [leanAt] at h
    obtain ⟨⟨_, _⟩, hx, he⟩ := except_map_ok h
    cases he
    exact leanBinders_annotOf hx

private theorem leanSpine_annotOf :
    ∀ {fuel n : Nat} {g d x : Expr md} {c : List (List Nat)},
      leanSpine find? lps z fuel n g d = .ok (x, c) → AnnotOf d x
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, _, _, h => by
    simp only [leanSpine] at h
    obtain ⟨_, hx, he⟩ := except_map_ok h
    cases he
    exact leanPlainZ_annotOf hx
  | _ + 1, _ + 1, g, d, _, _, h => by
    cases g <;> cases d <;> simp only [leanSpine] at h <;> try contradiction
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, hf, ha, he⟩ := leanBoth_map_ok h
    cases he
    have f := leanSpine_annotOf hf
    have a := leanBinders_annotOf ha
    unfold AnnotOf at f a ⊢
    simp only [Expr.zeta, Expr.resetMeta, f, a]

end

private theorem leanRule_annotOf {shape : LeanRecShape} {ct : List (List Nat)} {r : Nat × Nat}
    {g d x : Expr md} (h : leanRule find? lps shape ct r g d = .ok x) : AnnotOf d x := by
  obtain ⟨s, nF⟩ := r
  unfold leanRule at h
  dsimp only at h
  split at h
  · split at h
    · rename_i y cr hb
      split at h
      · cases h
        exact leanBinders_annotOf hb
      · contradiction
    · contradiction
  · contradiction

private theorem leanRules_annotOf {shape : LeanRecShape} {ct : List (List Nat)} :
    ∀ {rs : List (Nat × Nat)} {gs ds xs : List (Expr md)},
      leanRules find? lps shape ct rs gs ds = .ok xs → Forall₂ AnnotOf ds xs
  | [], [], [], _, h => by
    simp only [leanRules] at h
    cases h
    exact .nil
  | _ :: _, _ :: _, _ :: _, _, h => by
    simp only [leanRules] at h
    obtain ⟨_, _, h₁, h₂, rfl⟩ := leanBoth_map_ok h
    exact .cons (leanRule_annotOf h₁) (leanRules_annotOf h₂)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => nomatch h

/-- On a successful comparison, erasing the output type and each rule RHS
gives the corresponding stored term with its lets inlined and binder data erased. -/
theorem leanRecEq_annotOf {shape : LeanRecShape} {gt dt it : Expr md} {gs ds xs : List (Expr md)}
    (h : leanRecEq find? lps shape gt gs dt ds = .ok (it, xs)) :
    AnnotOf dt it ∧ Forall₂ AnnotOf ds xs := by
  unfold leanRecEq at h
  split at h
  · rename_i ty ct hb
    obtain ⟨_, hr, he⟩ := except_map_ok h
    cases he
    exact ⟨leanBinders_annotOf hb, leanRules_annotOf hr⟩
  · contradiction

end Ix.Kernel.Semantics

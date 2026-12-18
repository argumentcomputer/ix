module

public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Semantics.Inductives.LeanRecEqSound
public import IxCK.Kernel.Verify.ExceptBind

public section

/-!
# The stored recursors' check, inverted

An accepted `checkStoredRecs` (`IxCK/Kernel/Inductives/BlockTail.lean`) at the executed monad
returns, position by position, an entry for each generated recursor
(`checkStoredRecs_inv`):

* with the generated recursor's name, level parameters and class major;
* at a member major, the generated `ConstantVal` with the type `leanRecEq` built from the
  stored type, and the right-hand sides it built from the stored ones (`LeanBuilt` of the
  generated terms, `leanRecEq_built`);
* at an outside major, the generated entry itself, after the stored recursor was found equal
  to it up to equivalent levels;
* in both cases `WrapRel`-related to the generated type and right-hand sides
  (`leanRecEq_sound`, or reflexivity).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics (WrapRel Forall₂ LeanBuilt LeanRecShape leanRecEq)

variable {md : Mode}

/-- **One stored recursor's check, as accepted**: the stored recursor `stored` and the
generated one `gen = (cvG, M, rhssG)` agree in name and level parameters, and the entry
returned is the generated one at an outside major (after `eqUpToLevels` accepted the stored
one), or, at a member major, the generated `ConstantVal` with the type and right-hand sides
`leanRecEq` built. -/
@[expose] def StoredRecAccepted (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (i : Nat) (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen x : ConstantVal md × TargetMajor md × List (Expr md)) : Prop :=
  stored.1.name = gen.1.name ∧ stored.1.levelParams = gen.1.levelParams ∧
  x.2.1 = gen.2.1 ∧
  ((gen.2.1.member = none ∧ x = gen ∧
      Inductives.Gate.optAnd (Inductives.Gate.eqUpToLevels stored.1.type gen.1.type)
        (Inductives.Gate.eqListUpToLevels (stored.2.2.2.map (·.rhs)) gen.2.2) = some true) ∨
    (∃ (j : Nat) (sh : LeanRecShape), gen.2.1.member = some j ∧
      storedRecShape p rd i gen.2.1 = some sh ∧
      x.1 = { gen.1 with type := x.1.type } ∧
      leanRecEq find? gen.1.levelParams sh gen.1.type gen.2.2 stored.1.type
        (stored.2.2.2.map (·.rhs)) = .ok (x.1.type, x.2.2)))

theorem checkStoredRec_inv {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {i : Nat} {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (h : checkStoredRec (m := CheckM md) find? p rd i stored gen = .ok x) :
    StoredRecAccepted find? p rd i stored gen x := by
  obtain ⟨cvS, mI, rP, rulesS⟩ := stored
  obtain ⟨cvG, M, rhssG⟩ := gen
  unfold checkStoredRec at h
  dsimp only at h
  by_cases hn : (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) = true
  case neg =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hn, ↓reduceIte] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at hn
  by_cases hc : (rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
      (rulesS.zip M.ctors).all (fun (r, c) => r.nfields == c.2)) = true
  case neg =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hc, ↓reduceIte] at h
  refine ⟨hn.1, hn.2, ?_⟩
  cases hM : M.member with
  | none =>
    simp only [hM] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨rfl, .inl ⟨rfl, rfl, heq⟩⟩
    all_goals (repeat' split at h) <;> exact nomatch h
  | some j =>
    simp only [hM] at h
    cases hsh : storedRecShape p rd i M with
    | none => simp only [hsh] at h; exact nomatch h
    | some sh =>
      simp only [hsh] at h
      split at h
      · rename_i ty rhss heq
        cases h
        exact ⟨rfl, .inr ⟨j, sh, rfl, rfl, rfl, heq⟩⟩
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h

/-- The entry an accepted check returns is `WrapRel`-related to the generated one, with the
generated name and level parameters. -/
theorem StoredRecAccepted.wrap {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {i : Nat} {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (h : StoredRecAccepted find? p rd i stored gen x) :
    x.1.name = gen.1.name ∧ x.1.levelParams = gen.1.levelParams ∧ x.2.1 = gen.2.1 ∧
      WrapRel find? gen.1.type x.1.type ∧ Forall₂ (WrapRel find?) gen.2.2 x.2.2 := by
  obtain ⟨-, -, hM, hcase⟩ := h
  rcases hcase with ⟨-, rfl, -⟩ | ⟨j, sh, -, -, hx, hl⟩
  · exact ⟨rfl, rfl, rfl, WrapRel.refl find? _, Forall₂.refl (WrapRel.refl find?) _⟩
  · obtain ⟨hty, hr⟩ := Ix.Kernel.Semantics.leanRecEq_sound hl
    refine ⟨?_, ?_, hM, hty, hr⟩
    · rw [hx]
    · rw [hx]

theorem checkStoredRecsFrom_inv {find? : Key md → Option (ConstantInfo md)}
    {p : BlockShape md} {rd : ClassRead md} :
    ∀ {i : Nat} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))},
      checkStoredRecsFrom (m := CheckM md) find? p rd i rs out = .ok out' →
      rs.length = out.length ∧ out'.length = out.length ∧
      ∀ (j : Nat) (s : ConstantVal md × Nat × Nat × List (RecRule md))
        (g x : ConstantVal md × TargetMajor md × List (Expr md)),
        rs[j]? = some s → out[j]? = some g → out'[j]? = some x →
          StoredRecAccepted find? p rd (i + j) s g x
  | _, [], [], out', h => by
    simp only [checkStoredRecsFrom, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun j s g x hs => by simp at hs⟩
  | i, s :: ss, g :: gs, out', h => by
    unfold checkStoredRecsFrom at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hl1, hl2, hall⟩ := checkStoredRecsFrom_inv hxs
    refine ⟨by simp [hl1], by simp [hl2], ?_⟩
    intro j s' g' x' hs hg hx'
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hg hx'
      subst hs; subst hg; subst hx'
      exact checkStoredRec_inv hx
    | succ j =>
      simp only [List.getElem?_cons_succ] at hs hg hx'
      have := hall j s' g' x' hs hg hx'
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => nomatch h

/-- **The stored recursors' check, inverted**: the block splits; one stored recursor, one
generated one and one returned entry per position, the entry accepted as `StoredRecAccepted`
states; the names, level parameters and class majors are the generated ones, and the returned
type and right-hand sides are `WrapRel`-related to the generated ones. -/
theorem checkStoredRecs_inv {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkStoredRecs (m := CheckM md) find? p rd block out = .ok out') :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
      blockSplit block = some (cvTs, cs, rs) ∧
      rs.length = out.length ∧ out'.length = out.length ∧
      out'.map (·.1.name) = out.map (·.1.name) ∧
      ∀ (i : Nat) (g : ConstantVal md × TargetMajor md × List (Expr md)), out[i]? = some g →
        ∃ s x, rs[i]? = some s ∧ out'[i]? = some x ∧ StoredRecAccepted find? p rd i s g x ∧
          x.1.name = g.1.name ∧ x.1.levelParams = g.1.levelParams ∧ x.2.1 = g.2.1 ∧
          WrapRel find? g.1.type x.1.type ∧ Forall₂ (WrapRel find?) g.2.2 x.2.2 := by
  unfold checkStoredRecs at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
  obtain ⟨cvTs, cs, rs⟩ := sp
  simp only [hsp] at h
  obtain ⟨hl1, hl2, hall⟩ := checkStoredRecsFrom_inv h
  have hpos : ∀ (i : Nat) (g : ConstantVal md × TargetMajor md × List (Expr md)),
      out[i]? = some g → ∃ s x, rs[i]? = some s ∧ out'[i]? = some x ∧
        StoredRecAccepted find? p rd i s g x := by
    intro i g hg
    have hi : i < out.length := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨s, hs⟩ : ∃ s, rs[i]? = some s :=
      ⟨rs[i]'(hl1 ▸ hi), List.getElem?_eq_getElem _⟩
    obtain ⟨x, hx⟩ : ∃ x, out'[i]? = some x :=
      ⟨out'[i]'(hl2 ▸ hi), List.getElem?_eq_getElem _⟩
    have := hall i s g x hs hg hx
    rw [Nat.zero_add] at this
    exact ⟨s, x, hs, hx, this⟩
  refine ⟨cvTs, cs, rs, rfl, hl1, hl2, ?_, ?_⟩
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases hg : out[i]? with
    | none =>
      have : out'[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hg ⊢; omega
      rw [this]
    | some g =>
      obtain ⟨s, x, -, hx, hacc⟩ := hpos i g hg
      rw [hx]
      simp only [Option.map_some, Option.some.injEq]
      exact hacc.wrap.1
  · intro i g hg
    obtain ⟨s, x, hs, hx, hacc⟩ := hpos i g hg
    exact ⟨s, x, hs, hx, hacc, hacc.wrap⟩

end Ix.Kernel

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
* at a member major and at an outside major alike, the generated `ConstantVal` with the type
  `leanRecEq` built from the stored type, and the right-hand sides it built from the stored ones
  (`LeanBuilt` of the generated terms, `leanRecEq_built`), at the walk's shape with the block's
  `let` flag;
* `WrapRel`-related to the generated type and right-hand sides (`leanRecEq_sound`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics (WrapRel Forall₂ LeanBuilt LeanRecShape leanRecEq)

variable {md : Mode}

/-- **One stored recursor's check, as accepted**: the stored recursor `stored` and the
generated one `gen = (cvG, M, rhssG)` agree in name and level parameters, and the entry
returned is the generated `ConstantVal` with the type and right-hand sides `leanRecEq` built,
at the recursor's shape (`storedRecShape`) with some `let` flag; at an outside major the built
type reads as the generated one at the major premise (`auxMajorRead`). -/
@[expose] def StoredRecAccepted (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (i : Nat) (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen x : ConstantVal md × TargetMajor md × List (Expr md)) : Prop :=
  stored.1.name = gen.1.name ∧ stored.1.levelParams = gen.1.levelParams ∧
  x.2.1 = gen.2.1 ∧
  ∃ (sh : LeanRecShape) (l : Bool), storedRecShape p rd i gen.2.1 = some sh ∧
    x.1 = { gen.1 with type := x.1.type } ∧
    leanRecEq find? gen.1.levelParams { sh with lets := l } gen.1.type gen.2.2 stored.1.type
      (stored.2.2.2.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
    (gen.2.1.member = none →
      auxMajorRead p i gen.2.1.nPc gen.1.levelParams x.1.type =
        auxMajorRead p i gen.2.1.nPc gen.1.levelParams gen.1.type)

theorem checkStoredRec_inv {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {lets : Bool} {i : Nat}
    {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (h : checkStoredRec (m := CheckM md) find? p rd lets i stored gen = .ok x) :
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
      (rulesS.zip M.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)) = true
  case neg =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hc, ↓reduceIte] at h
  by_cases hk : kShapeOk find? (p.rulePrefixAt i) M = true
  case neg =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hk, ↓reduceIte] at h
  refine ⟨hn.1, hn.2, ?_⟩
  cases hsh : storedRecShape p rd i M with
  | none => simp only [hsh] at h; exact nomatch h
  | some sh =>
    simp only [hsh] at h
    split at h
    · rename_i ty rhss heq
      have hx : x = ({ cvG with type := ty }, M, rhss) ∧ (M.member = none →
          auxMajorRead p i M.nPc cvG.levelParams ty =
            auxMajorRead p i M.nPc cvG.levelParams cvG.type) := by
        have hlet : ∀ {y : ConstantVal md × TargetMajor md × List (Expr md)},
            (if lets = true then
              if (M.member.isSome && checkStoredLets find? p rd M.ctors cvS.type
                  (rulesS.map (·.rhs))) = true then
                (pure ({ cvG with type := ty }, M, rhss) : CheckM md _)
              else do
                throw (CheckError.notImplemented
                  [MsgPart.text "recursor: a stored `let` is not shown to be the declared one"])
                pure ({ cvG with type := ty }, M, rhss)
            else pure ({ cvG with type := ty }, M, rhss)) = .ok y →
            y = ({ cvG with type := ty }, M, rhss) := by
          intro y h
          split at h
          · split at h
            · cases h; rfl
            · obtain ⟨_, h', -⟩ := exceptBind_ok h
              exact nomatch h'
          · cases h; rfl
        split at h
        · split at h
          · rename_i hc
            exact ⟨hlet h, fun _ => eq_of_beq hc⟩
          · obtain ⟨_, h', -⟩ := exceptBind_ok h
            exact nomatch h'
        · rename_i hn
          refine ⟨hlet h, fun hmn => ?_⟩
          simp only [hmn, Option.isNone_none, not_true_eq_false] at hn
      obtain ⟨rfl, haux⟩ := hx
      exact ⟨rfl, sh, lets, rfl, rfl, heq, haux⟩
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
  obtain ⟨-, -, hM, sh, l, -, hx, hl, -⟩ := h
  obtain ⟨hty, hr⟩ := Ix.Kernel.Semantics.leanRecEq_sound hl
  refine ⟨?_, ?_, hM, hty, hr⟩
  · rw [hx]
  · rw [hx]

/-- **An accepted stored recursor passes the K shape** at its major. -/
theorem checkStoredRec_kShape {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {lets : Bool} {i : Nat}
    {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (h : checkStoredRec (m := CheckM md) find? p rd lets i stored gen = .ok x) :
    kShapeOk find? (p.rulePrefixAt i) gen.2.1 = true := by
  obtain ⟨cvS, mI, rP, rulesS⟩ := stored
  obtain ⟨cvG, M, rhssG⟩ := gen
  unfold checkStoredRec at h
  dsimp only at h ⊢
  by_cases hn : (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) = true
  case neg =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hn, ↓reduceIte] at h
  by_cases hc : (rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
      (rulesS.zip M.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)) = true
  case neg =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hc, ↓reduceIte] at h
  by_cases hk : kShapeOk find? (p.rulePrefixAt i) M = true
  · exact hk
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h

theorem checkStoredRecsFrom_kShape {find? : Key md → Option (ConstantInfo md)}
    {p : BlockShape md} {rd : ClassRead md} {lets : Bool} :
    ∀ {i : Nat} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))},
      checkStoredRecsFrom (m := CheckM md) find? p rd lets i rs out = .ok out' →
      ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
        kShapeOk find? (p.rulePrefixAt (i + j)) t.2.1 = true
  | _, [], [], out', h => by
    simp only [checkStoredRecsFrom, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro j t ht
    simp at ht
  | i, s :: ss, g :: gs, out', h => by
    unfold checkStoredRecsFrom at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro j t ht
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      rw [Nat.add_zero, (checkStoredRec_inv hx).2.2.1]
      exact checkStoredRec_kShape hx
    | succ j =>
      simp only [List.getElem?_cons_succ] at ht
      have := checkStoredRecsFrom_kShape hxs j t ht
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => nomatch h

/-- **Every recursor the stored recursors' check returns passes the K shape** at its
position's rule prefix: a rule the install stores with K (at the lookup `find?`, member majors
only) sits under one motive and one minor premise after the parameters. -/
theorem checkStoredRecs_kShape {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkStoredRecs (m := CheckM md) find? p rd block out = .ok out') :
    ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
      kShapeOk find? (p.rulePrefixAt j) t.2.1 = true := by
  unfold checkStoredRecs at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
  obtain ⟨cvTs, cs, rs⟩ := sp
  simp only [hsp] at h
  intro j t ht
  have := checkStoredRecsFrom_kShape h j t ht
  rwa [Nat.zero_add] at this

theorem checkStoredRecsFrom_inv {find? : Key md → Option (ConstantInfo md)}
    {p : BlockShape md} {rd : ClassRead md} {lets : Bool} :
    ∀ {i : Nat} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))},
      checkStoredRecsFrom (m := CheckM md) find? p rd lets i rs out = .ok out' →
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

/-- **The stored recursors' check, as a relation**: the block splits; one stored recursor, one
generated one and one returned entry per position; every position satisfies `StoredRecAccepted`
and the K shape `kShapeOk`. -/
@[expose] def StoredRecsRun (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (block : List (ConstantInfo md))
    (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))) : Prop :=
  ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
    blockSplit block = some (cvTs, cs, rs) ∧
    rs.length = out.length ∧ out'.length = out.length ∧
    ∀ (i : Nat) (s : ConstantVal md × Nat × Nat × List (RecRule md))
      (g x : ConstantVal md × TargetMajor md × List (Expr md)),
      rs[i]? = some s → out[i]? = some g → out'[i]? = some x →
        StoredRecAccepted find? p rd i s g x ∧
        kShapeOk find? (p.rulePrefixAt i) g.2.1 = true

/-- An accepted run of `checkStoredRecs` satisfies `StoredRecsRun`. -/
theorem storedRecsRun_of_checkStoredRecs {find? : Key md → Option (ConstantInfo md)}
    {p : BlockShape md} {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkStoredRecs (m := CheckM md) find? p rd block out = .ok out') :
    StoredRecsRun find? p rd block out out' := by
  obtain ⟨cvTs, cs, rs, hsp, hl1, hl2, -, hpos⟩ := checkStoredRecs_inv h
  have hk := checkStoredRecs_kShape h
  refine ⟨cvTs, cs, rs, hsp, hl1, hl2, fun i s g x hs hg hx => ?_⟩
  obtain ⟨s', x', hs', hx', hacc, -, -, hM, -, -⟩ := hpos i g hg
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  exact ⟨hacc, by rw [← hM]; exact hk i x hx⟩

/-- **`StoredRecsRun`, inverted**: the same positional conclusions as `checkStoredRecs_inv`. -/
theorem StoredRecsRun.inv {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : StoredRecsRun find? p rd block out out') :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
      blockSplit block = some (cvTs, cs, rs) ∧
      rs.length = out.length ∧ out'.length = out.length ∧
      out'.map (·.1.name) = out.map (·.1.name) ∧
      ∀ (i : Nat) (g : ConstantVal md × TargetMajor md × List (Expr md)), out[i]? = some g →
        ∃ s x, rs[i]? = some s ∧ out'[i]? = some x ∧ StoredRecAccepted find? p rd i s g x ∧
          x.1.name = g.1.name ∧ x.1.levelParams = g.1.levelParams ∧ x.2.1 = g.2.1 ∧
          WrapRel find? g.1.type x.1.type ∧ Forall₂ (WrapRel find?) g.2.2 x.2.2 := by
  obtain ⟨cvTs, cs, rs, hsp, hl1, hl2, hall⟩ := h
  have hpos : ∀ (i : Nat) (g : ConstantVal md × TargetMajor md × List (Expr md)),
      out[i]? = some g → ∃ s x, rs[i]? = some s ∧ out'[i]? = some x ∧
        StoredRecAccepted find? p rd i s g x := by
    intro i g hg
    have hi : i < out.length := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨s, hs⟩ : ∃ s, rs[i]? = some s :=
      ⟨rs[i]'(hl1 ▸ hi), List.getElem?_eq_getElem _⟩
    obtain ⟨x, hx⟩ : ∃ x, out'[i]? = some x :=
      ⟨out'[i]'(hl2 ▸ hi), List.getElem?_eq_getElem _⟩
    exact ⟨s, x, hs, hx, (hall i s g x hs hg hx).1⟩
  refine ⟨cvTs, cs, rs, hsp, hl1, hl2, ?_, ?_⟩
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

/-- Every entry of a `StoredRecsRun` passes the K shape at its position's rule prefix. -/
theorem StoredRecsRun.kShape {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : StoredRecsRun find? p rd block out out') :
    ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
      kShapeOk find? (p.rulePrefixAt j) t.2.1 = true := by
  obtain ⟨cvTs, cs, rs, -, hl1, hl2, hall⟩ := h
  intro j t hj
  have hjl : j < out.length := by
    rw [← hl2]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨s, hs⟩ : ∃ s, rs[j]? = some s :=
    ⟨rs[j]'(hl1 ▸ hjl), List.getElem?_eq_getElem _⟩
  obtain ⟨g, hg⟩ : ∃ g, out[j]? = some g :=
    ⟨out[j], List.getElem?_eq_getElem hjl⟩
  obtain ⟨hacc, hk⟩ := hall j s g t hs hg hj
  rw [hacc.2.2.1]
  exact hk

end Ix.Kernel

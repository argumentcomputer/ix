module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplay
public import IxCK.Kernel.Verify.Inductives.BlockPartsInv
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv

@[expose] public section

/-!
# The uniform installer's names are the block's

Every constant the uniform installer conses is named by an entry of the block: the formers
and constructors by `blockParts?`'s reading, the recursors by the stored-recursor check, which
returns the stored names. So the block's freshness at another environment
(`IndBlockFresh`) covers every name the route installs. Also: the extension relations and
lookup simulations the replay needs at the pairs `added ++ env`, `added ++ X`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key ConstantVal ConstantInfo IndCaps EnvExt BlockShape BlockParts
  MemberShape TargetMajor RecRule ClassRead projTableName blockSplit blockSplitCtors
  blockSplitRecs)

variable {md : Mode}

/-! ## The split's entries are the block's -/

theorem blockSplitRecs_mem :
    ∀ {block : List (ConstantInfo md)} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplitRecs block = some rs →
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block
  | [], rs, h => by
    simp only [blockSplitRecs, Option.some.injEq] at h
    subst h; exact fun _ h => nomatch h
  | .recInfo cvR mI rP rules :: rest, rs, h => by
    simp only [blockSplitRecs] at h
    obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blockSplitRecs_mem hrs' r hr)
  | .axiomInfo _ :: _, _, h | .defnInfo _ _ _ :: _, _, h | .thmInfo _ _ :: _, _, h
  | .indInfo _ _ :: _, _, h | .ctorInfo _ _ _ :: _, _, h | .projInfo _ :: _, _, h => by
    simp [blockSplitRecs] at h

theorem blockSplitCtors_mem :
    ∀ {block : List (ConstantInfo md)} {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplitCtors block = some (cs, rs) →
      (∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ block) ∧
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block
  | .ctorInfo cvC nP nF :: rest, cs, rs, h => by
    simp only [blockSplitCtors] at h
    obtain ⟨⟨cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hc, hr⟩ := blockSplitCtors_mem hq
    refine ⟨fun c hcm => ?_, fun r hrm => List.mem_cons_of_mem _ (hr r hrm)⟩
    rcases List.mem_cons.mp hcm with rfl | hcm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hc c hcm)
  | [], cs, rs, h => by
    simp only [blockSplitCtors, blockSplitRecs, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
  | .recInfo cvR mI rP rules :: rest, cs, rs, h => by
    simp only [blockSplitCtors] at h
    obtain ⟨rs', hrs', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨fun _ h => (nomatch h), blockSplitRecs_mem hrs'⟩
  | .axiomInfo _ :: _, _, _, h | .defnInfo _ _ _ :: _, _, _, h | .thmInfo _ _ :: _, _, _, h
  | .indInfo _ _ :: _, _, _, h | .projInfo _ :: _, _, _, h => by
    simp [blockSplitCtors, blockSplitRecs] at h

theorem blockSplit_mem :
    ∀ {block : List (ConstantInfo md)} {cvTs : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplit block = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ caps, ConstantInfo.indInfo cv caps ∈ block) ∧
      (∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ block) ∧
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block
  | .indInfo cvT caps :: rest, cvTs, cs, rs, h => by
    simp only [blockSplit] at h
    obtain ⟨⟨cvTs', cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hT, hc, hr⟩ := blockSplit_mem hq
    refine ⟨fun cv hcv => ?_, fun c hcm => List.mem_cons_of_mem _ (hc c hcm),
      fun r hrm => List.mem_cons_of_mem _ (hr r hrm)⟩
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact ⟨caps, List.mem_cons_self⟩
    · obtain ⟨caps', h'⟩ := hT cv hcv
      exact ⟨caps', List.mem_cons_of_mem _ h'⟩
  | [], cvTs, cs, rs, h => by
    simp only [blockSplit] at h
    obtain ⟨⟨cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨fun _ h => (nomatch h), (blockSplitCtors_mem hq).1, (blockSplitCtors_mem hq).2⟩
  | .ctorInfo cvC nP nF :: rest, cvTs, cs, rs, h
  | .recInfo cvC nP nF rules :: rest, cvTs, cs, rs, h
  | .axiomInfo cvC :: rest, cvTs, cs, rs, h
  | .defnInfo cvC _ _ :: rest, cvTs, cs, rs, h
  | .thmInfo cvC _ :: rest, cvTs, cs, rs, h
  | .projInfo _ :: rest, cvTs, cs, rs, h => by
    simp only [blockSplit] at h
    obtain ⟨⟨cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨fun _ h => (nomatch h), (blockSplitCtors_mem hq).1, (blockSplitCtors_mem hq).2⟩

/-! ## The route's names -/

/-- Every member of the recognised record is a former of the block. -/
theorem blockParts?_member_mem {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀) :
    ∀ ms ∈ p₀.members, ∃ caps, ConstantInfo.indInfo ms.cvT caps ∈ block := by
  obtain ⟨-, -, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, hmem, -⟩ :=
    Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hp)
  intro ms hms
  have hms' : ms ∈ p₀.toBlockShape.members := hms
  rw [hmem] at hms'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms'
  exact (blockSplit_mem hsp).1 _ (List.of_mem_zip (List.of_mem_zip ha).1).1

/-- Every constructor of the recognised record is a constructor of the block. -/
theorem blockParts?_ctor_mem {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀) :
    ∀ ms ∈ p₀.members, ∀ c ∈ ms.ctors, ∃ ci ∈ block, ci.name = c.1.name := by
  obtain ⟨-, -, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, hmem, -⟩ :=
    Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hp)
  intro ms hms c hc
  have hms' : ms ∈ p₀.toBlockShape.members := hms
  rw [hmem] at hms'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms'
  have hc' := Ix.Kernel.mem_blockGroups (List.of_mem_zip ha).2 hc
  obtain ⟨c', hc'', rfl⟩ := List.mem_map.mp hc'
  exact ⟨_, (blockSplit_mem hsp).2.1 c' hc'', rfl⟩

/-- Every recursor a `StoredRecsRun` returns is named by a recursor of the block. -/
theorem storedRecsRun_name_mem {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.StoredRecsRun find? p rd block out out') :
    ∀ x ∈ out', ∃ ci ∈ block, ci.name = x.1.name := by
  obtain ⟨cvTs, cs, rs, hsp, hl1, hl2, -, hpos⟩ := h.inv
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < out.length := hl2 ▸ hi
  obtain ⟨s, x', hs, hx', hacc, hxn, -⟩ := hpos i out[i] (List.getElem?_eq_getElem hi')
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx'
  subst hx'
  refine ⟨_, (blockSplit_mem hsp).2.2 s (List.mem_of_getElem? hs), ?_⟩
  rw [hxn]
  exact hacc.1

/-- Every recursor the stored-recursor check returns is named by a recursor of the block. -/
theorem checkStoredRecs_name_mem {find? : Key md → Option (ConstantInfo md)} {p : BlockShape md}
    {rd : ClassRead md} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.checkStoredRecs (m := Ix.Kernel.CheckM md) find? p rd block out = .ok out') :
    ∀ x ∈ out', ∃ ci ∈ block, ci.name = x.1.name :=
  storedRecsRun_name_mem (Ix.Kernel.storedRecsRun_of_checkStoredRecs h)

/-! ## The pairs `added ++ env`, `added ++ X` -/

/-- Prepending the same entries keeps an extension, when none of them is named as a
projection table and every prepended former's table is absent from the extension. -/
theorem EnvExt.append_same_tables {env X : Env md} (hx : EnvExt env X) :
    ∀ (added : List (ConstantInfo md)), (∀ c ∈ added, ∀ T, c.name ≠ projTableName T) →
      (∀ cv caps, ConstantInfo.indInfo cv caps ∈ added → X.find? (projTableName cv.name) = none) →
      EnvExt ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩
  | [], _, _ => hx
  | c :: added, hnt, ht => by
    have ih := EnvExt.append_same_tables hx added
      (fun c' h => hnt c' (List.mem_cons_of_mem _ h))
      (fun cv caps h => ht cv caps (List.mem_cons_of_mem _ h))
    refine EnvExt.cons_same (env := ⟨added ++ env.consts⟩) (X := ⟨added ++ X.consts⟩) ih ?_
    intro cv caps hc
    subst hc
    rw [EnvExt.find?_append_of_fresh (fun c' hc' => hnt c' (List.mem_cons_of_mem _ hc') _)]
    exact ht cv caps List.mem_cons_self

end Ix.Kernel.Semantics

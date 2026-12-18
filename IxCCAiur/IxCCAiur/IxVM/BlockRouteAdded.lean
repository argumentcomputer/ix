import IxCK.Kernel.Semantics.Inductives.DeclBlockJWeaken

/-! # What a uniform inductive run adds

`declBlockRunJ_added` reads, off an accepted `DeclBlockRunJ`, the entries the uniform installer
prepends: the block's formers, constructors and recursors, each fresh at the base and of no
projection-function shape, and the projection tables of member formers.
`declBlockRunJ_block_fresh` adds that every entry of the block is fresh at the base, through
the recursor stage's constructor-grouping pin (`targetRecPins`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key ConstantVal ConstantInfo IndCaps EnvExt BlockShape BlockParts
  MemberShape TargetMajor RecRule ClassRead projTableName)

variable {md : Mode}

/-- The projection tables stage prepends one table per structure member, named by the member. -/
theorem checkBlockTables_added {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {Y Z : Env md},
      Ix.Kernel.checkBlockTables (m := Ix.Kernel.CheckM md) q l Y = .ok Z →
      ∃ added : List (ConstantInfo md), Z = ⟨added ++ Y.consts⟩ ∧
        ∀ c ∈ added, ∃ e ∈ l, (∃ tbl, c = .projInfo tbl) ∧ c.name = projTableName e.1.cvT.name
  | [], Y, Z, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], h ▸ rfl, fun _ h => nomatch h⟩
  | (ms, ctorsA, sortss, s) :: rest, Y, Z, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨Y', hY', h⟩ := exceptBind_ok h
    obtain ⟨added, rfl, hm⟩ := checkBlockTables_added h
    have hstep : ∃ a₀ : List (ConstantInfo md), Y' = ⟨a₀ ++ Y.consts⟩ ∧
        ∀ c ∈ a₀, (∃ tbl, c = .projInfo tbl) ∧ c.name = projTableName ms.cvT.name := by
      split at hY'
      · split at hY'
        · obtain ⟨tbl, -, htn, rfl⟩ := checkStructProjTable_shape hY'
          refine ⟨[.projInfo tbl], rfl, fun c hc => ?_⟩
          rw [List.mem_singleton] at hc
          subst hc
          refine ⟨⟨tbl, rfl⟩, ?_⟩
          show projTableName tbl.structName = _
          rw [htn]
        · obtain rfl := Except.ok.inj hY'
          exact ⟨[], rfl, fun _ h => nomatch h⟩
      · obtain rfl := Except.ok.inj hY'
        exact ⟨[], rfl, fun _ h => nomatch h⟩
    obtain ⟨a₀, rfl, hm₀⟩ := hstep
    refine ⟨added ++ a₀, by simp only [List.append_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, hk⟩ := hm c hc
      exact ⟨e, List.mem_cons_of_mem _ he, hk⟩
    · exact ⟨_, List.mem_cons_self, hm₀ c hc⟩

theorem consBlockInds_added_mem (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat), ∃ added : List (ConstantInfo md),
      (∀ E : Env md, Ix.Kernel.consBlockInds p₁ isRec cvTas i E = ⟨added ++ E.consts⟩) ∧
      (∀ c ∈ added, ∃ cv ∈ cvTas, ∃ caps, c = .indInfo cv caps) ∧
      ∀ cv ∈ cvTas, ∃ caps, ConstantInfo.indInfo cv caps ∈ added
  | [], _ => ⟨[], fun _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cv :: rest, i => by
    obtain ⟨added, h, hm, hc⟩ := consBlockInds_added_mem p₁ isRec rest (i + 1)
    refine ⟨added ++ [.indInfo cv (Ix.Kernel.blockCapsAt p₁ i isRec)], fun E => ?_, ?_, ?_⟩
    · simp only [Ix.Kernel.consBlockInds, h, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨cv', hcv', caps, rfl⟩ := hm c hc
        exact ⟨cv', List.mem_cons_of_mem _ hcv', caps, rfl⟩
      · rw [List.mem_singleton] at hc
        exact ⟨cv, List.mem_cons_self, _, hc⟩
    · intro cv' hcv'
      rcases List.mem_cons.mp hcv' with rfl | hcv'
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self⟩
      · obtain ⟨caps, hcaps⟩ := hc cv' hcv'
        exact ⟨caps, List.mem_append_left _ hcaps⟩

/-- **What a uniform run prepends.** Every entry is a former, constructor or recursor named by
an entry of the block, absent from the base and of no projection-function shape, or the
projection table of a member whose former is prepended too. -/
theorem declBlockRunJ_added {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀)
    (h : DeclBlockRunJ J env block p₀ env₂) :
    ∃ added : List (ConstantInfo md), env₂ = ⟨added ++ env.consts⟩ ∧
      ∀ c ∈ added,
        (∃ c₀ ∈ block, c.name = c₀.name ∧ env.find? c.name = none ∧
          c.name.isProjFnShape = false ∧
          ((∃ cv caps, c = .indInfo cv caps) ∨ (∃ cv a b, c = .ctorInfo cv a b) ∨
            (∃ cv mI rP rules, c = .recInfo cv mI rP rules))) ∨
        (∃ ms ∈ p₀.members, (∃ tbl, c = .projInfo tbl) ∧ c.name = projTableName ms.cvT.name ∧
          ∃ cT ∈ added, ∃ cv caps, cT = .indInfo cv caps ∧ cv.name = ms.cvT.name) := by
  obtain ⟨_, _, ops, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hpc, hCtors, _, _, _, _, _,
    _, hRec, hSt, _, hTbl, _⟩ := h
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := checkBlockInds_freshAt hInd
  subst hpc
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  obtain ⟨hnC, hfC⟩ := checkBlockCtors_freshAt hCtors
  have hfR := checkBlockRec_freshAt hRec
  have hnR := checkStoredRecs_name_mem hSt
  obtain ⟨_, _, _, _, _, _, hnR', _⟩ := Ix.Kernel.checkStoredRecs_inv hSt
  obtain ⟨AI, hAI, hAIm, hAIc⟩ := consBlockInds_added_mem p₁ isRec cvTas 0
  obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added (p₀.complete p₁).nP ctorsAs
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
    (Ix.Kernel.consBlockCtors (p₀.complete p₁).nP ctorsAs
      (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve
      (Ix.Kernel.consBlockCtors (p₀.complete p₁).nP ctorsAs
        (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))
    (p₀.complete p₁).toBlockShape 0 out'
  rw [hAR, hAC, hAI env] at hTbl
  obtain ⟨AT, rfl, hATm⟩ := checkBlockTables_added hTbl
  -- formers' names, as members of the block
  have hFormer : ∀ cv ∈ cvTas, ∃ c₀ ∈ block, cv.name = c₀.name := by
    intro cv hcv
    have hn : cv.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hnT]; exact List.mem_map_of_mem hcv
    obtain ⟨ms, hms, hmn⟩ := List.mem_map.mp hn
    obtain ⟨caps₀, hm₀⟩ := blockParts?_member_mem hp ms hms
    exact ⟨_, hm₀, hmn.symm⟩
  refine ⟨AT ++ (AR ++ (AC ++ AI)), by simp only [List.append_assoc], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hcT | hc
  · -- a table
    obtain ⟨e, he, htbl, hname⟩ := hATm c hcT
    have hms : e.1 ∈ p₀.members := by
      have := (List.of_mem_zip he).1; rwa [hmembers] at this
    refine Or.inr ⟨e.1, hms, htbl, hname, ?_⟩
    have hn : e.1.cvT.name ∈ cvTas.map (·.name) := by
      rw [hnT]; exact List.mem_map_of_mem hms
    obtain ⟨cv, hcv, hcvn⟩ := List.mem_map.mp hn
    obtain ⟨caps, hcaps⟩ := hAIc cv hcv
    exact ⟨.indInfo cv caps, List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hcaps)), cv, caps, rfl, hcvn⟩
  · refine Or.inl ?_
    rcases List.mem_append.mp hc with hcR | hc
    · obtain ⟨o, ho, mI, rP, rules, rfl⟩ := hARm c hcR
      obtain ⟨c₀, hc₀, hn₀⟩ := hnR o ho
      have hoo : o.1.name ∈ out.map (·.1.name) := by
        rw [← hnR']; exact List.mem_map_of_mem ho
      obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hoo
      obtain ⟨hfr, hps⟩ := hfR g hg
      rw [hgn] at hfr hps
      exact ⟨c₀, hc₀, hn₀.symm,
        find?_none_consBlockIndsAt (find?_none_consBlockCtorsAt hfr), hps,
        Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)⟩
    rcases List.mem_append.mp hc with hcC | hcI
    · obtain ⟨cs, hcs, x, hx, rfl⟩ := hACm c hcC
      obtain ⟨hfr, hps⟩ := hfC cs hcs x hx
      have hxn : (x.1.name, x.2) ∈ (cs.map (fun cA => (cA.1.name, cA.2))) :=
        List.mem_map_of_mem hx
      have hcsm : cs.map (fun cA => (cA.1.name, cA.2)) ∈
          ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2))) := List.mem_map_of_mem hcs
      rw [hnC] at hcsm
      obtain ⟨mc, hmc, hmce⟩ := List.mem_map.mp hcsm
      rw [← hmce] at hxn
      obtain ⟨c', hc', hc'e⟩ := List.mem_map.mp hxn
      have hms : mc.1 ∈ p₀.members := by
        have := (List.of_mem_zip hmc).1; rwa [hmembers] at this
      obtain ⟨ci, hci, hcin⟩ := blockParts?_ctor_mem hp mc.1 hms c' hc'
      have hname : x.1.name = c'.1.name := (congrArg Prod.fst hc'e).symm
      exact ⟨ci, hci, by show x.1.name = _; rw [hname, hcin],
        find?_none_consBlockIndsAt hfr, hps, Or.inr (Or.inl ⟨_, _, _, rfl⟩)⟩
    · obtain ⟨cv, hcv, caps, rfl⟩ := hAIm c hcI
      obtain ⟨c₀, hc₀, hn₀⟩ := hFormer cv hcv
      obtain ⟨hfr, hps⟩ := hfT cv hcv
      exact ⟨c₀, hc₀, hn₀, hfr, hps, Or.inl ⟨_, _, rfl⟩⟩

theorem blockSplitRecs_cover :
    ∀ {block : List (ConstantInfo md)} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      Ix.Kernel.blockSplitRecs block = some rs → ∀ ci ∈ block, ci.name ∈ rs.map (·.1.name)
  | [], _, _, _, h => nomatch h
  | .recInfo cvR mI rP rules :: rest, rs, h, ci, hci => by
    simp only [Ix.Kernel.blockSplitRecs] at h
    obtain ⟨rs', hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hci with rfl | hci
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blockSplitRecs_cover hq ci hci)
  | .ctorInfo .. :: _, _, h, _, _ | .indInfo .. :: _, _, h, _, _
  | .axiomInfo .. :: _, _, h, _, _ | .defnInfo .. :: _, _, h, _, _
  | .thmInfo .. :: _, _, h, _, _ | .projInfo .. :: _, _, h, _, _ => by
    simp only [Ix.Kernel.blockSplitRecs] at h; exact nomatch h

theorem blockSplitCtors_cover :
    ∀ {block : List (ConstantInfo md)} {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      Ix.Kernel.blockSplitCtors block = some (cs, rs) →
      ∀ ci ∈ block, ci.name ∈ cs.map (·.1.name) ∨ ci.name ∈ rs.map (·.1.name)
  | .ctorInfo cvC nP nF :: rest, cs, rs, h, ci, hci => by
    simp only [Ix.Kernel.blockSplitCtors] at h
    obtain ⟨⟨cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases List.mem_cons.mp hci with rfl | hci
    · exact Or.inl List.mem_cons_self
    · rcases blockSplitCtors_cover hq ci hci with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | [], cs, rs, h, ci, hci => nomatch hci
  | .recInfo .. :: rest, cs, rs, h, ci, hci | .indInfo .. :: rest, cs, rs, h, ci, hci
  | .axiomInfo .. :: rest, cs, rs, h, ci, hci | .defnInfo .. :: rest, cs, rs, h, ci, hci
  | .thmInfo .. :: rest, cs, rs, h, ci, hci | .projInfo .. :: rest, cs, rs, h, ci, hci => by
    simp only [Ix.Kernel.blockSplitCtors] at h
    obtain ⟨rs', hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (blockSplitRecs_cover hq ci hci)

/-- Every entry of a block that splits is a former, constructor or recursor of the split. -/
theorem blockSplit_cover :
    ∀ {block : List (ConstantInfo md)} {cvTs : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      Ix.Kernel.blockSplit block = some (cvTs, cs, rs) →
      ∀ ci ∈ block, ci.name ∈ cvTs.map (·.name) ∨ ci.name ∈ cs.map (·.1.name) ∨
        ci.name ∈ rs.map (·.1.name)
  | .indInfo cvT caps :: rest, cvTs, cs, rs, h, ci, hci => by
    simp only [Ix.Kernel.blockSplit] at h
    obtain ⟨⟨cvTs', cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases List.mem_cons.mp hci with rfl | hci
    · exact Or.inl List.mem_cons_self
    · rcases blockSplit_cover hq ci hci with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | [], _, _, _, _, ci, hci => nomatch hci
  | .ctorInfo .. :: rest, cvTs, cs, rs, h, ci, hci | .recInfo .. :: rest, cvTs, cs, rs, h, ci, hci
  | .axiomInfo .. :: rest, cvTs, cs, rs, h, ci, hci | .defnInfo .. :: rest, cvTs, cs, rs, h, ci, hci
  | .thmInfo .. :: rest, cvTs, cs, rs, h, ci, hci | .projInfo .. :: rest, cvTs, cs, rs, h, ci, hci => by
    simp only [Ix.Kernel.blockSplit] at h
    obtain ⟨⟨cs', rs'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact Or.inr (blockSplitCtors_cover hq ci hci)

theorem checkBlockRec_pins {ops : CheckerOps md (CheckM md)} {env : Env md} {p : BlockParts md}
    {nested : Bool} {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)}
    {cvTas : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out) :
    Ix.Kernel.targetRecPins (m := Ix.Kernel.CheckM md) p.toBlockShape block = .ok () := by
  unfold Ix.Kernel.checkBlockRec at h
  obtain ⟨out₀, hg, -⟩ := exceptBind_ok h
  unfold Ix.Kernel.genRecCheck at hg
  obtain ⟨⟨⟩, hpins, -⟩ := exceptBind_ok hg
  exact hpins

/-- **A uniform run installs every entry of its block fresh.** -/
theorem declBlockRunJ_block_fresh {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀)
    (h : DeclBlockRunJ J env block p₀ env₂) :
    ∀ ci ∈ block, env.find? ci.name = none := by
  obtain ⟨_, _, ops, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hpc, hCtors, _, _, _, _, _,
    _, hRec, hSt, _, _, _⟩ := h
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := checkBlockInds_freshAt hInd
  subst hpc
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  obtain ⟨hnC, hfC⟩ := checkBlockCtors_freshAt hCtors
  have hfR := checkBlockRec_freshAt hRec
  obtain ⟨cvTs, cs, rs, nIdxs, hsp, hkT, -, hkN, -, -, hm, -⟩ :=
    (Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hp)).2.2.2.2.2.2.2.2
  have hlenTas : cvTas.length = p₀.members.length := by
    simpa using congrArg List.length hnT
  intro ci hci
  rcases blockSplit_cover hsp ci hci with hT | hC | hR
  · have hg : (Ix.Kernel.blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k
        (cs.map fun c => (c.1, c.2.2))).length = cvTs.length := by
      rw [Ix.Kernel.blockGroups_length]; exact hkT.symm
    have e1 := (Ix.Kernel.blockMembers_proj (cvTs := cvTs) (hkN.trans hkT.symm) hg).1
    rw [← hm] at e1
    have hn : ci.name ∈ cvTas.map (·.name) := by
      rw [hnT]
      have : p₀.members.map (·.cvT.name) = (p₀.toBlockShape.members.map (·.cvT)).map (·.name) := by
        simp only [List.map_map]; rfl
      rw [this, e1]; exact hT
    obtain ⟨cv, hcv, hcvn⟩ := List.mem_map.mp hn
    rw [← hcvn]; exact (hfT cv hcv).1
  · obtain ⟨cvTs', cs', rs', hsp', -, -, hcn⟩ := Ix.Kernel.targetRecPins_split (checkBlockRec_pins hRec)
    rw [hsp] at hsp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
    obtain ⟨rfl, rfl, rfl⟩ := hsp'
    rw [← hcn] at hC
    obtain ⟨c, hc, hcn'⟩ := List.mem_map.mp hC
    have hc' : (c.1.name, c.2) ∈ ((p₀.complete p₁).members.map
        (fun m => m.ctors.map (fun c => (c.1.name, c.2)))).flatten := by
      have : c ∈ ((p₀.complete p₁).members.map (·.ctors)).flatten := hc
      obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp this
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hl
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hm', List.mem_map_of_mem hcl⟩
    have hzip : ((p₀.complete p₁).members.zip cvTas).map
          (fun mc => mc.1.ctors.map (fun c => (c.1.name, c.2))) =
        (p₀.complete p₁).members.map (fun m => m.ctors.map (fun c => (c.1.name, c.2))) := by
      have hf : (fun mc : MemberShape md × ConstantVal md =>
            mc.1.ctors.map (fun c => (c.1.name, c.2))) =
          (fun m : MemberShape md => m.ctors.map (fun c => (c.1.name, c.2))) ∘ Prod.fst := rfl
      rw [hf, ← List.map_map, List.map_fst_zip]
      rw [hmembers, hlenTas]; exact Nat.le_refl _
    rw [← hzip, ← hnC] at hc'
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hc'
    obtain ⟨cs₀, hcs₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hxl
    obtain ⟨hfr, -⟩ := hfC cs₀ hcs₀ x hx
    have hxn : x.1.name = ci.name := by rw [← hcn']; exact congrArg Prod.fst hxe
    rw [← hxn]; exact find?_none_consBlockIndsAt hfr
  · obtain ⟨cvTs', cs', rs', hsp', hl1, -, -, hpos⟩ := Ix.Kernel.checkStoredRecs_inv hSt
    rw [hsp] at hsp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
    obtain ⟨rfl, rfl, rfl⟩ := hsp'
    obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < out.length := hl1 ▸ hi
    obtain ⟨s, x, hs, -, hacc, -⟩ := hpos i out[i] (List.getElem?_eq_getElem hi')
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hs
    subst hs
    obtain ⟨hfr, -⟩ := hfR out[i] (List.getElem_mem hi')
    rw [← hrn, hacc.1]
    exact find?_none_consBlockIndsAt (find?_none_consBlockCtorsAt hfr)

/-- **Every entry of a block a uniform run accepts is unreserved.** -/
theorem declBlockRunJ_block_unreserved {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀)
    (h : DeclBlockRunJ J env block p₀ env₂) :
    ∀ ci ∈ block, Ix.Kernel.reservedBasisNames.contains ci.name = false := by
  obtain ⟨_, _, ops, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hpc, _, _, _, _, _, _,
    _, hRec, _, _, _, _⟩ := h
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, -, -⟩ := checkBlockInds_freshAt hInd
  subst hpc
  have hmembers : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  obtain ⟨-, -, -, hmemU, hrecU, hctorU, -, -, cvTs, cs, rs, nIdxs, hsp, hkT, -, hkN, -, -, hm,
    hrecs⟩ := Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hp)
  intro ci hci
  rcases blockSplit_cover hsp ci hci with hT | hC | hR
  · have hg : (Ix.Kernel.blockGroups p₀.memberNames p₀.lps p₀.nP p₀.k
        (cs.map fun c => (c.1, c.2.2))).length = cvTs.length := by
      rw [Ix.Kernel.blockGroups_length]; exact hkT.symm
    have e1 := (Ix.Kernel.blockMembers_proj (cvTs := cvTs) (hkN.trans hkT.symm) hg).1
    rw [← hm] at e1
    rw [← e1, List.map_map] at hT
    obtain ⟨ms, hms, hmsn⟩ := List.mem_map.mp hT
    rw [← hmsn]; exact (hmemU ms hms).2
  · obtain ⟨cvTs', cs', rs', hsp', -, -, hcn⟩ := Ix.Kernel.targetRecPins_split (checkBlockRec_pins hRec)
    rw [hsp] at hsp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
    obtain ⟨rfl, rfl, rfl⟩ := hsp'
    rw [← hcn] at hC
    obtain ⟨c, hc, hcn'⟩ := List.mem_map.mp hC
    have hc' : c ∈ ((p₀.complete p₁).members.map (·.ctors)).flatten := hc
    rw [hmembers] at hc'
    rw [← hcn']; exact (hctorU c hc').2
  · obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hR
    have hm' : (⟨r.1, r.2.2.1, r.2.1, Ix.Kernel.recTargetOf p₀.memberNames r.2.1 r.1.type,
        r.2.2.2.map Ix.Kernel.RecRule.rhs⟩ : Ix.Kernel.RecShape md) ∈ p₀.toBlockShape.recs := by
      rw [hrecs]; exact List.mem_map_of_mem hr
    rw [← hrn]; exact hrecU _ hm'

end Ix.Kernel.Semantics



import IxVM_A_Refinement.Assembly.NativeAtFacts
import IxVM_A_Refinement.Decl.NativeCtorRun
import IxCK.Kernel.Model.Inductives.NativeCover

/-! # Alias installation from checked stages and actual zero-ness evidence

The former is stored under its checked declared type. Constructor stages use its parameter
binders, while the explicit checked telescope supplies the index sorts. Literal resolution
uses fresh literal-function keys, whose full-table typing producer is NativeAliasKeys.
-/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement.Core
open Ix.Kernel (ConstantInfo ConstantVal Expr Level LevelParam Env NativeParts)
open Ix.Kernel.Rules (Red DefEq Infer)
open Ix.Kernel.Semantics (ConstantValCheckJ SumIndRunJ SumCtorsRunJ SumCtorRunJ FieldSortsJ
  FormerReadJ nativePartsNoRec?)
open Ix.Kernel.Model (rulesJ)
open IxVM.Refinement.Typing (NativeAtFacts AliasTele)

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- Checked alias and constructor stages construct the native install at its given index count. -/
theorem nativeAtFacts_of_alias_stage {env : Env .anon} {blk : List KConstantInfo} {nP nIdx : Nat}
    {p₀ : NativeParts .anon}
    (hp₀ : Ix.Kernel.Model.nativePartsAt? nP nIdx blk = some p₀) (hnd : (p₀.ctors.map (·.1.name)).Nodup)
    (hstore : Ix.Kernel.Open.StoreInv env)
    {cvS cvTa : KConstantVal} {s : KLevel}
    (hcheckT : ConstantValCheckJ rulesJ env p₀.cvT cvS)
    (htele : AliasTele env p₀.cvT cvS cvTa (p₀.nP + p₀.nIdx) s)
    (hindexed : p₀.nIdx ≠ 0)
    (hparam : p₀.ctors ≠ [] → ∀ tfvs residual,
      Ix.Kernel.openPisAtFvars p₀.nP cvS.type 0 = some (tfvs, residual) →
      ∃ residual', Ix.Kernel.openPisAtFvars p₀.nP cvTa.type 0 = some (tfvs, residual'))
    (hliterals : cvS.name ≠ Ix.Kernel.stringOfListName ∧
      cvS.name ≠ Ix.Kernel.listNilName ∧ cvS.name ≠ Ix.Kernel.listConsName ∧
      cvS.name ≠ Ix.Kernel.charOfNatName)
    (hnameS : cvS.name = p₀.cvT.name)
    (hfreshT : env.find? cvS.name = none)
    (hshapeT : cvS.name.isProjFnShape = false)
    {ctorsA : List (KConstantVal × Nat)} {rawTypes : List KExpr}
    (hlenA : ctorsA.length = p₀.ctors.length)
    (hformerRead : cvTa = cvS ∨ ∀ ctor ∈ ctorsA,
      Ix.Kernel.Semantics.ctorZeroOk p₀.cvT.name s.zeronessOf ctor.1.type = true)
    (hout : ∀ isRec : Bool, ∃ sortss : List (List KLevel), sortss.length = p₀.ctors.length ∧
      ∀ j < p₀.ctors.length, ∃ c cA sorts, p₀.ctors[j]? = some c ∧ ctorsA[j]? = some cA ∧
        sortss[j]? = some sorts ∧
        NativeCtorOut ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt
            (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx s cvS.type
          (rawTypes.getD j default) c cA sorts)
    (hfv_ctors : ∀ c ∈ p₀.ctors, c.1.type.hasFvar = false)
    (hfresh_ctors : ∀ c ∈ p₀.ctors, env.find? c.1.name = none)
    (hshape_ctors : ∀ c ∈ p₀.ctors, c.1.name.isProjFnShape = false)
    (hT_ctors : ∀ c ∈ p₀.ctors, c.1.name ≠ p₀.cvT.name)
    (hfn : ∀ j, env.find? (Ix.Kernel.projFnName p₀.cvT.name j) = none)
    (htbl : env.find? (Ix.Kernel.projTableName p₀.cvT.name) = none)
    (hunused : ∀ cA ∈ ctorsA, ∀ cbs body,
      cA.1.type.stripPis (p₀.nP + cA.2) = some (cbs, body) →
      ∀ i < cA.2,
        (Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
           (cbs.getD (p₀.nP + i) default).1 = .recursive ∨
         Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
           (cbs.getD (p₀.nP + i) default).1 = .reflexive) →
        Ix.Kernel.structUsedLater cA.1.type p₀.nP i = false) :
    ∃ env₂ p, NativeAtFacts env env₂ blk nP nIdx p₀ ⟨p, cvS, cvTa, ctorsA⟩ := by
  obtain ⟨caps₀, hblk, hnP_eq, hlarge, hbasis_T, hctor_basis, -⟩ :=
    Typing.nativePartsAt?_inv hp₀
  obtain ⟨⟨teleType, teleCheck⟩, ⟨bsT, hstT⟩, teleEq⟩ := htele
  let p₁ : Ix.Kernel.InductiveShape .anon := p₀.toInductiveShape.withSort s
  have hbasis_S : Ix.Kernel.reservedBasisNames.contains cvS.name = false := by
    rw [hnameS]
    exact hbasis_T
  -- each constructor at the stage of any recursion flag
  have hctor_stage : ∀ (isRec : Bool) (j : Nat) (c cA : KConstantVal × Nat)
      (sorts : List KLevel),
      p₀.ctors[j]? = some c → ctorsA[j]? = some cA →
      NativeCtorOut ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx s cvS.type
          (rawTypes.getD j default) c cA sorts →
      cA.2 = c.2 ∧
      SumCtorRunJ rulesJ ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec) :: env.consts⟩
          ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
          s (Level.isEquiv s .zero == some true) false c.1 c.2 cvS cA.1 sorts ∧
      ∃ ks, Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx cA = some ks ∧
        ks.length = cA.2 ∧
        (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
        Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
          cA.1.type cA.2 ks = true := by
    intro isRec j c cA sorts hc hcA hout_j
    have hcA_mem : cA ∈ ctorsA := List.mem_of_getElem? hcA
    obtain ⟨_, _, cbs, es, _, _, hstrip_c, hcbs_len, hes_len, hes_noT, hpos_c, _⟩ :=
      hout_j.residual
    have hfv_c : cA.1.type.hasFvar = false :=
      annotates_hasFvar_false hout_j.stored.2.2 (hfv_ctors c (List.mem_of_getElem? hc))
    have hsum_c := hout_j.toSumCtorRunJ (former := cvS) (LvEq.refl s) (hfv_ctors c (List.mem_of_getElem? hc))
    obtain ⟨sty_c, _, hinf_c, _⟩ := hout_j.inferSort
    have hres_c : cA.1.type.constsResolve
        ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec) :: env.consts⟩ = true := by
      obtain ⟨ty', ⟨_, _, _, _, _, _, _, _, hcr, _⟩, hcv⟩ := hout_j.cvCheck
      have hty_eq : cA.1.type = ty' := by rw [hcv]
      rwa [hty_eq]
    have hlit_c : litResolve env cA.1.type = true :=
      litResolve_of_infer_cons_distinct (ci := .indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec))
        hstore rfl hbasis_S hliterals.1 hliterals.2.1 hliterals.2.2.1 hliterals.2.2.2 hinf_c hfv_c
    have hstrip_c' :
        cA.1.type.stripPis (p₀.nP + cA.2) =
          some (cbs, Expr.mkAppN (.const p₀.cvT.name (p₀.cvT.levelParams.map .param))
            (Ix.Kernel.structPsAt cA.2 p₀.nP ++ es)) := by
      rwa [hout_j.nF_eq]
    have hpos_c' : ∀ i < cA.2,
        Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
          (cbs.getD (p₀.nP + i) default).1 ≠ .negative ∧
        Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
          (cbs.getD (p₀.nP + i) default).1 ≠ .unsupported := by
      rw [hout_j.nF_eq]
      exact hpos_c
    have hunused_c := hunused cA hcA_mem cbs _ hstrip_c'
    obtain ⟨ks, hrck, hks_len, hks_ok, hopen_ok⟩ :=
      recCtorKinds_and_nativeOpenedOk (ci := .indInfo cvS (Ix.Kernel.nativeCapsAt p₁ isRec))
        rfl hnameS hstrip_c' hes_len hes_noT hfv_c hres_c hlit_c hpos_c' hunused_c
    exact ⟨hout_j.nF_eq, hsum_c, ks, hrck, hks_len, hks_ok, hopen_ok⟩
  -- the kinds of the fields, read at the stage of either flag
  obtain ⟨sortss₀, -, hout₀⟩ := hout false
  have hk_ex : ∀ idx : Fin ctorsA.length, ∃ ks,
      Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx ctorsA[idx.1] =
        some ks ∧
      ks.length = ctorsA[idx.1].2 ∧
      (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
      Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
        ctorsA[idx.1].1.type ctorsA[idx.1].2 ks = true := by
    intro ⟨j, hjA⟩
    have hj : j < p₀.ctors.length := by rwa [← hlenA]
    obtain ⟨c, cA, sorts, hc, hcA, -, hout_j⟩ := hout₀ j hj
    rw [List.getElem?_eq_getElem hjA] at hcA
    injection hcA with hcA_eq
    cases hcA_eq
    obtain ⟨-, -, ks, hrck, hkl, hkok, hopok⟩ :=
      hctor_stage false j c ctorsA[j] sorts hc (List.getElem?_eq_getElem hjA) hout_j
    exact ⟨ks, hrck, hkl, hkok, hopok⟩
  let kinds : List (List Ix.Kernel.RecFieldKind) :=
    (List.finRange ctorsA.length).map fun i => Classical.choose (hk_ex i)
  have hall_kinds :
      List.Forall₂
        (fun cA ks =>
          Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx cA = some ks ∧
          ks.length = cA.2 ∧
          (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
          Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
            cA.1.type cA.2 ks = true)
        ctorsA kinds := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [kinds], fun j hj₁ hj₂ => ?_⟩
    have hspec := Classical.choose_spec (hk_ex ⟨j, hj₁⟩)
    have hget : kinds[j] = Classical.choose (hk_ex ⟨j, hj₁⟩) := by
      simp [kinds]
    simpa [hget] using hspec
  obtain ⟨hclassify, hfields_ok⟩ := classifyFixKinds_and_nativeFieldsOk hall_kinds
  -- the recursion flag, the parts, the capability record
  let isRec : Bool := Ix.Kernel.nativeIsRec kinds
  let p : NativeParts .anon := (p₀.complete p₁).withKinds kinds
  let caps : Ix.Kernel.IndCaps .anon := Ix.Kernel.nativeCapsAt p₁ isRec
  let env₁ : Env .anon := ⟨.indInfo cvS caps :: env.consts⟩
  obtain ⟨sortss, hslen, hout₁⟩ := hout isRec
  have hsum_ctors₀ :
      SumCtorsRunJ rulesJ env₁ env₁ p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
        s (Level.isEquiv s .zero == some true) false cvS p₀.ctors ctorsA sortss := by
    refine ⟨hlenA, hslen, fun j c cA hc hcA => ?_⟩
    have hj : j < p₀.ctors.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hc
      exact nomatch hc
    obtain ⟨c', cA', sorts, hc', hcA', hs, hout_j⟩ := hout₁ j hj
    rw [hc] at hc'
    injection hc' with hc_eq
    cases hc_eq
    rw [hcA] at hcA'
    injection hcA' with hcA_eq
    cases hcA_eq
    obtain ⟨hnF, hsc, -⟩ := hctor_stage isRec j c cA sorts hc hcA hout_j
    exact ⟨hnF, sorts, hs, hsc⟩
  have hsum_ctors₁ :
      SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx
        p.resSort p.isProp p.large cvS p.ctors ctorsA sortss := by
    simpa [p, p₁, hlarge] using hsum_ctors₀
  have hsum_ctors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx
      p.resSort p.isProp p.large cvTa p.ctors ctorsA sortss := by
    by_cases empty : p₀.ctors = []
    · refine ⟨hsum_ctors₁.1, hsum_ctors₁.2.1, ?_⟩
      intro j c cA hc _
      simp [p, p₁, empty] at hc
    · exact Typing.sumCtorsRunJ_retele (hparam empty) hsum_ctors₁
  -- the index sorts, from the former's check
  have hext_env₁ : Ix.Kernel.EnvExt env env₁ :=
    envExt_cons_nonProj hfreshT (ne_projTableName_of_isProjFnShape_false hshapeT)
  obtain ⟨tfvs_all, isorts, hop_all, hisorts⟩ :=
    index_fieldSortsJ_of_former teleCheck hstT hext_env₁
  -- the projection table
  let env_base := Ix.Kernel.consSumCtors p.nP ctorsA env₁
  have hctorsA_names : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < p₀.ctors.length
    · obtain ⟨c, cA, sorts, hc, hcA, -, hout_j⟩ := hout₁ j hj
      simp [hc, hcA, hout_j.stored.1]
    · have hjA : ¬ j < ctorsA.length := by rw [hlenA]; exact hj
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hjA)]
  have hname_mem : ∀ cA ∈ ctorsA, ∃ c ∈ p₀.ctors, c.1.name = cA.1.name := by
    intro cA hcA
    have hm : cA.1.name ∈ p₀.ctors.map (·.1.name) := by
      rw [← hctorsA_names]
      exact List.mem_map.mpr ⟨cA, hcA, rfl⟩
    exact List.mem_map.mp hm
  have hnd_ctorsA : (ctorsA.map (·.1.name)).Nodup := by
    rw [hctorsA_names]
    exact hnd
  have hshape_ctorsA : ∀ cA ∈ ctorsA, cA.1.name.isProjFnShape = false := by
    intro cA hcA
    obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    rw [← hname_eq]
    exact hshape_ctors c hc_mem
  have hfresh_ctorsA_env₁ : ∀ cA ∈ ctorsA, env₁.find? cA.1.name = none := by
    intro cA hcA
    obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    have hne : cvS.name ≠ cA.1.name := by
      rw [hnameS, ← hname_eq]
      exact fun heq => hT_ctors c hc_mem heq.symm
    show (Env.mk (.indInfo cvS caps :: env.consts)).find? cA.1.name = none
    rw [find?_cons_indInfo_ne _ _ _ hne, ← hname_eq]
    exact hfresh_ctors c hc_mem
  have hext_ctors : Ix.Kernel.EnvExt env₁ env_base :=
    envExt_consSumCtors p.nP ctorsA hnd_ctorsA hfresh_ctorsA_env₁ hshape_ctorsA
  have hT_ne_ctorsA : ∀ cA ∈ ctorsA, cA.1.name ≠ p.cvT.name := by
    intro cA hcA heq
    obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    exact hT_ctors c hc_mem (hname_eq.trans heq)
  have hself : env₁.find? cvS.name = some (.indInfo cvS caps) :=
    Ix.Kernel.Env.find?_cons_self (ConstantInfo.indInfo cvS caps) env
  have hT_in_base : (env_base.find? p.cvT.name).isSome = true := by
    rw [find?_consSumCtors_ne p.nP ctorsA env₁ hT_ne_ctorsA]
    have hpT : p.cvT.name = cvS.name := hnameS.symm
    rw [hpT, hself]
    rfl
  have hc_wf_base : ∀ cA ∈ ctorsA,
      (cA.1.type.stripPis (p.nP + cA.2)).isSome = true ∧
      cA.1.type.hasFvar = false ∧
      cA.1.type.allLevelParamsDefined p.cvT.levelParams = true ∧
      cA.1.type.constsResolve env_base = true ∧
      cA.1.type.looseBVarsBounded 0 = true := by
    intro cA hcA
    obtain ⟨j, hjA, rfl⟩ := List.getElem_of_mem hcA
    have hj : j < p₀.ctors.length := by rwa [← hlenA]
    obtain ⟨c, cA', _, hc, hcA', _, hout_j⟩ := hout₁ j hj
    rw [List.getElem?_eq_getElem hjA] at hcA'
    injection hcA' with hcA_eq
    cases hcA_eq
    obtain ⟨_, _, cbs, es, _, _, hstrip_c, _⟩ := hout_j.residual
    have hst_some : (ctorsA[j].1.type.stripPis (p.nP + ctorsA[j].2)).isSome = true := by
      have hpN : p.nP = p₀.nP := rfl
      rw [hpN, hout_j.nF_eq, hstrip_c]
      rfl
    obtain ⟨ty', ⟨_, _, _, _, hlbd₀, hfv₀, _, hlpd', hcr₀, _⟩, hcv⟩ := hout_j.cvCheck
    have hty_eq : ctorsA[j].1.type = ty' := by rw [hcv]
    have hfv' : ctorsA[j].1.type.hasFvar = false :=
      annotates_hasFvar_false hout_j.stored.2.2 hfv₀
    have hlbd' : ctorsA[j].1.type.looseBVarsBounded 0 = true :=
      annotates_looseBVarsBounded hout_j.stored.2.2 0 hlbd₀
    have hlpd'' : ctorsA[j].1.type.allLevelParamsDefined p.cvT.levelParams = true := by
      have hpL : p.cvT.levelParams = c.1.levelParams :=
        ((hctor_basis c (List.mem_of_getElem? hc)).1).symm
      rwa [hpL, hty_eq]
    have hcr₁ : ctorsA[j].1.type.constsResolve env₁ = true := by
      rw [hty_eq]
      exact hcr₀
    have hcr_base : ctorsA[j].1.type.constsResolve env_base = true :=
      Ix.Kernel.Expr.constsResolve_le
        (fun k hk => by
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
          rw [hext_ctors.find hci]
          rfl)
        hcr₁
    exact ⟨hst_some, hfv', hlpd'', hcr_base, hlbd'⟩
  have hfn_fresh_base : ∀ j, env_base.find? (Ix.Kernel.projFnName p.cvT.name j) = none := by
    intro j
    rw [find?_consSumCtors_ne p.nP ctorsA env₁
      (fun cA hcA => ne_projFnName_of_isProjFnShape_false (hshape_ctorsA cA hcA) _ _)]
    show (Env.mk (.indInfo cvS caps :: env.consts)).find?
      (Ix.Kernel.projFnName p₀.cvT.name j) = none
    rw [find?_cons_indInfo_ne _ _ _ (ne_projFnName_of_isProjFnShape_false hshapeT _ _)]
    exact hfn j
  have htbl_fresh_base : env_base.find? (Ix.Kernel.projTableName p.cvT.name) = none := by
    rw [find?_consSumCtors_ne p.nP ctorsA env₁
      (fun cA hcA => ne_projTableName_of_isProjFnShape_false (hshape_ctorsA cA hcA) _)]
    show (Env.mk (.indInfo cvS caps :: env.consts)).find?
      (Ix.Kernel.projTableName p₀.cvT.name) = none
    rw [find?_cons_indInfo_ne _ _ _ (ne_projTableName_of_isProjFnShape_false hshapeT _)]
    exact htbl
  obtain ⟨env₂, htable_ok, -⟩ :=
    checkNativeTable_ok (sortss := sortss) hT_in_base hc_wf_base hfn_fresh_base htbl_fresh_base
  refine ⟨env₂, p, hp₀, hnd, isRec, cvS, cvTa, caps, p₁, p, ctorsA, sortss,
    kinds, tfvs_all, .sort s, isorts, rfl, ?_, rfl, hsum_ctors, ?_, rfl, ?_, ?_, ?_,
    ?_, htable_ok⟩
  · exact Typing.sumIndRunJ_of_alias hcheckT ⟨⟨teleType, teleCheck⟩, ⟨bsT, hstT⟩, teleEq⟩ hindexed
  · simpa [p, p₁] using hclassify
  · simpa [p, p₁] using hop_all
  · simpa [p, p₁] using hisorts
  · simpa [p, p₁] using hfields_ok
  · rcases hformerRead with same | zero
    · subst cvTa
      refine Or.inl ⟨caps, ?_⟩
      have hpT : p.cvT.name = cvS.name := hnameS.symm
      rw [hpT]
      exact hself
    · exact Or.inr (List.all_eq_true.mpr zero)

/-- When an indexed block's checked former `cvS` is syntactically a telescope into `.sort s`
(e.g., after zeta-reduction of a `letE` former), checked stages at `nativeBlockCapsAt` construct
a Route 1 `DeclNativeBlockNoRecRunJ` installation directly. -/
theorem nativeBlockNoRec_of_alias_tele_stage {env : Env .anon} {blk : List KConstantInfo}
    {nP nIdx : Nat} {p₀ : NativeParts .anon}
    (hp₀ : Ix.Kernel.Model.nativePartsAt? nP nIdx blk = some p₀)
    (hnd : (p₀.ctors.map (·.1.name)).Nodup)
    (hstore : Ix.Kernel.Open.StoreInv env)
    {cvS : KConstantVal} {s : KLevel} {bsT : List (KExpr × Ix.Kernel.BinderMeta)}
    (hcheckT : ConstantValCheckJ rulesJ env p₀.cvT cvS)
    (hstS : cvS.type.stripPis (p₀.nP + p₀.nIdx) = some (bsT, .sort s))
    (hindexed : p₀.nIdx ≠ 0)
    (hliterals : cvS.name ≠ Ix.Kernel.stringOfListName ∧
      cvS.name ≠ Ix.Kernel.listNilName ∧ cvS.name ≠ Ix.Kernel.listConsName ∧
      cvS.name ≠ Ix.Kernel.charOfNatName)
    (hnameS : cvS.name = p₀.cvT.name)
    (hfreshT : env.find? cvS.name = none)
    (hshapeT : cvS.name.isProjFnShape = false)
    {ctorsA : List (KConstantVal × Nat)} {rawTypes : List KExpr}
    (hlenA : ctorsA.length = p₀.ctors.length)
    (hout : ∀ isRec : Bool, ∃ sortss : List (List KLevel), sortss.length = p₀.ctors.length ∧
      ∀ j < p₀.ctors.length, ∃ c cA sorts, p₀.ctors[j]? = some c ∧ ctorsA[j]? = some cA ∧
        sortss[j]? = some sorts ∧
        NativeCtorOut ⟨.indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt
            (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx s cvS.type
          (rawTypes.getD j default) c cA sorts)
    (hfv_ctors : ∀ c ∈ p₀.ctors, c.1.type.hasFvar = false)
    (hfresh_ctors : ∀ c ∈ p₀.ctors, env.find? c.1.name = none)
    (hshape_ctors : ∀ c ∈ p₀.ctors, c.1.name.isProjFnShape = false)
    (hT_ctors : ∀ c ∈ p₀.ctors, c.1.name ≠ p₀.cvT.name)
    (hfn : ∀ j, env.find? (Ix.Kernel.projFnName p₀.cvT.name j) = none)
    (htbl : env.find? (Ix.Kernel.projTableName p₀.cvT.name) = none)
    (hunused : ∀ cA ∈ ctorsA, ∀ cbs body,
      cA.1.type.stripPis (p₀.nP + cA.2) = some (cbs, body) →
      ∀ i < cA.2,
        (Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
           (cbs.getD (p₀.nP + i) default).1 = .recursive ∨
         Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
           (cbs.getD (p₀.nP + i) default).1 = .reflexive) →
        Ix.Kernel.structUsedLater cA.1.type p₀.nP i = false) :
    ∃ (p : NativeParts .anon) (env₂ : Env .anon),
      p.nP = p₀.nP ∧
      env₂ = ⟨((ctorsA.map (fun c => ConstantInfo.ctorInfo c.1 p.nP c.2)).reverse ++
        [.indInfo cvS (Ix.Kernel.Model.nativeBlockCaps p)]) ++ env.consts⟩ ∧
      Ix.Kernel.Model.DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂ := by
  obtain ⟨caps₀, hblk, hnP_eq, hlarge, hbasis_T, hctor_basis, -⟩ :=
    Typing.nativePartsAt?_inv hp₀
  let p₁ : Ix.Kernel.InductiveShape .anon := p₀.toInductiveShape.withSort s
  have hbasis_S : Ix.Kernel.reservedBasisNames.contains cvS.name = false := by
    rw [hnameS]; exact hbasis_T
  have hctor_stage : ∀ (isRec : Bool) (j : Nat) (c cA : KConstantVal × Nat)
      (sorts : List KLevel),
      p₀.ctors[j]? = some c → ctorsA[j]? = some cA →
      NativeCtorOut ⟨.indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx s cvS.type
          (rawTypes.getD j default) c cA sorts →
      cA.2 = c.2 ∧
      SumCtorRunJ rulesJ ⟨.indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec) :: env.consts⟩
          ⟨.indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec) :: env.consts⟩
          p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
          s (Level.isEquiv s .zero == some true) false c.1 c.2 cvS cA.1 sorts ∧
      ∃ ks, Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx cA = some ks ∧
        ks.length = cA.2 ∧
        (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
        Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
          cA.1.type cA.2 ks = true := by
    intro isRec j c cA sorts hc hcA hout_j
    have hcA_mem : cA ∈ ctorsA := List.mem_of_getElem? hcA
    obtain ⟨_, _, cbs, es, _, _, hstrip_c, hcbs_len, hes_len, hes_noT, hpos_c, _⟩ :=
      hout_j.residual
    have hfv_c : cA.1.type.hasFvar = false :=
      annotates_hasFvar_false hout_j.stored.2.2 (hfv_ctors c (List.mem_of_getElem? hc))
    have hsum_c := hout_j.toSumCtorRunJ (former := cvS) (LvEq.refl s) (hfv_ctors c (List.mem_of_getElem? hc))
    obtain ⟨sty_c, _, hinf_c, _⟩ := hout_j.inferSort
    have hres_c : cA.1.type.constsResolve
        ⟨.indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec) :: env.consts⟩ = true := by
      obtain ⟨ty', ⟨_, _, _, _, _, _, _, _, hcr, _⟩, hcv⟩ := hout_j.cvCheck
      have hty_eq : cA.1.type = ty' := by rw [hcv]
      rwa [hty_eq]
    have hlit_c : litResolve env cA.1.type = true :=
      litResolve_of_infer_cons_distinct (ci := .indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec))
        hstore rfl hbasis_S hliterals.1 hliterals.2.1 hliterals.2.2.1 hliterals.2.2.2 hinf_c hfv_c
    have hstrip_c' :
        cA.1.type.stripPis (p₀.nP + cA.2) =
          some (cbs, Expr.mkAppN (.const p₀.cvT.name (p₀.cvT.levelParams.map .param))
            (Ix.Kernel.structPsAt cA.2 p₀.nP ++ es)) := by
      rwa [hout_j.nF_eq]
    have hpos_c' : ∀ i < cA.2,
        Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
          (cbs.getD (p₀.nP + i) default).1 ≠ .negative ∧
        Ix.Kernel.recFieldKind p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx i
          (cbs.getD (p₀.nP + i) default).1 ≠ .unsupported := by
      rw [hout_j.nF_eq]; exact hpos_c
    have hunused_c := hunused cA hcA_mem cbs _ hstrip_c'
    obtain ⟨ks, hrck, hks_len, hks_ok, hopen_ok⟩ :=
      recCtorKinds_and_nativeOpenedOk (ci := .indInfo cvS (Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec))
        rfl hnameS hstrip_c' hes_len hes_noT hfv_c hres_c hlit_c hpos_c' hunused_c
    exact ⟨hout_j.nF_eq, hsum_c, ks, hrck, hks_len, hks_ok, hopen_ok⟩
  obtain ⟨sortss₀, -, hout₀⟩ := hout false
  have hk_ex : ∀ idx : Fin ctorsA.length, ∃ ks,
      Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx ctorsA[idx.1] =
        some ks ∧
      ks.length = ctorsA[idx.1].2 ∧
      (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
      Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
        ctorsA[idx.1].1.type ctorsA[idx.1].2 ks = true := by
    intro ⟨j, hjA⟩
    have hj : j < p₀.ctors.length := by rwa [← hlenA]
    obtain ⟨c, cA, sorts, hc, hcA, -, hout_j⟩ := hout₀ j hj
    rw [List.getElem?_eq_getElem hjA] at hcA
    injection hcA with hcA_eq; cases hcA_eq
    obtain ⟨-, -, ks, hrck, hkl, hkok, hopok⟩ :=
      hctor_stage false j c ctorsA[j] sorts hc (List.getElem?_eq_getElem hjA) hout_j
    exact ⟨ks, hrck, hkl, hkok, hopok⟩
  let kinds : List (List Ix.Kernel.RecFieldKind) :=
    (List.finRange ctorsA.length).map fun i => Classical.choose (hk_ex i)
  have hall_kinds :
      List.Forall₂
        (fun cA ks =>
          Ix.Kernel.recCtorKinds p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx cA = some ks ∧
          ks.length = cA.2 ∧
          (∀ k ∈ ks, k ≠ .negative ∧ k ≠ .unsupported) ∧
          Ix.Kernel.nativeOpenedOk env p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
            cA.1.type cA.2 ks = true)
        ctorsA kinds := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [kinds], fun j hj₁ hj₂ => ?_⟩
    have hspec := Classical.choose_spec (hk_ex ⟨j, hj₁⟩)
    have hget : kinds[j] = Classical.choose (hk_ex ⟨j, hj₁⟩) := by simp [kinds]
    simpa [hget] using hspec
  obtain ⟨hclassify, hfields_ok⟩ := classifyFixKinds_and_nativeFieldsOk hall_kinds
  let isRec : Bool := Ix.Kernel.nativeIsRec kinds
  let p : NativeParts .anon := (p₀.complete p₁).withKinds kinds
  let caps : Ix.Kernel.IndCaps .anon := Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec
  let env₁ : Env .anon := ⟨.indInfo cvS caps :: env.consts⟩
  obtain ⟨sortss, hslen, hout₁⟩ := hout isRec
  have hsum_ctors₀ :
      SumCtorsRunJ rulesJ env₁ env₁ p₀.cvT.name p₀.cvT.levelParams p₀.nP p₀.nIdx
        s (Level.isEquiv s .zero == some true) false cvS p₀.ctors ctorsA sortss := by
    refine ⟨hlenA, hslen, fun j c cA hc hcA => ?_⟩
    have hj : j < p₀.ctors.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hc; exact nomatch hc
    obtain ⟨c', cA', sorts, hc', hcA', hs, hout_j⟩ := hout₁ j hj
    rw [hc] at hc'; injection hc' with hc_eq; cases hc_eq
    rw [hcA] at hcA'; injection hcA' with hcA_eq; cases hcA_eq
    obtain ⟨hnF, hsc, -⟩ := hctor_stage isRec j c cA sorts hc hcA hout_j
    exact ⟨hnF, sorts, hs, hsc⟩
  have hsum_ctors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx
      p.resSort p.isProp p.large cvS p.ctors ctorsA sortss := by
    simpa [p, p₁, hlarge] using hsum_ctors₀
  have hext_env₁ : Ix.Kernel.EnvExt env env₁ :=
    envExt_cons_nonProj hfreshT (ne_projTableName_of_isProjFnShape_false hshapeT)
  obtain ⟨tfvs_all, isorts, hop_all, hisorts⟩ :=
    index_fieldSortsJ_of_former hcheckT hstS hext_env₁
  let env_base := Ix.Kernel.consSumCtors p.nP ctorsA env₁
  have hctorsA_names : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < p₀.ctors.length
    · obtain ⟨c, cA, sorts, hc, hcA, -, hout_j⟩ := hout₁ j hj
      simp [hc, hcA, hout_j.stored.1]
    · have hjA : ¬ j < ctorsA.length := by rw [hlenA]; exact hj
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hjA)]
  have hname_mem : ∀ cA ∈ ctorsA, ∃ c ∈ p₀.ctors, c.1.name = cA.1.name := by
    intro cA hcA
    have hm : cA.1.name ∈ p₀.ctors.map (·.1.name) := by
      rw [← hctorsA_names]; exact List.mem_map.mpr ⟨cA, hcA, rfl⟩
    exact List.mem_map.mp hm
  have hnd_ctorsA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsA_names]; exact hnd
  have hshape_ctorsA : ∀ cA ∈ ctorsA, cA.1.name.isProjFnShape = false := by
    intro cA hcA; obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    rw [← hname_eq]; exact hshape_ctors c hc_mem
  have hfresh_ctorsA_env₁ : ∀ cA ∈ ctorsA, env₁.find? cA.1.name = none := by
    intro cA hcA; obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    have hne : cvS.name ≠ cA.1.name := by
      rw [hnameS, ← hname_eq]; exact fun heq => hT_ctors c hc_mem heq.symm
    show (Env.mk (.indInfo cvS caps :: env.consts)).find? cA.1.name = none
    rw [find?_cons_indInfo_ne _ _ _ hne, ← hname_eq]; exact hfresh_ctors c hc_mem
  have hext_ctors : Ix.Kernel.EnvExt env₁ env_base :=
    envExt_consSumCtors p.nP ctorsA hnd_ctorsA hfresh_ctorsA_env₁ hshape_ctorsA
  have hT_ne_ctorsA : ∀ cA ∈ ctorsA, cA.1.name ≠ p.cvT.name := by
    intro cA hcA heq; obtain ⟨c, hc_mem, hname_eq⟩ := hname_mem cA hcA
    exact hT_ctors c hc_mem (hname_eq.trans heq)
  have hself : env₁.find? cvS.name = some (.indInfo cvS caps) :=
    Ix.Kernel.Env.find?_cons_self (ConstantInfo.indInfo cvS caps) env
  have hT_in_base : (env_base.find? p.cvT.name).isSome = true := by
    rw [find?_consSumCtors_ne p.nP ctorsA env₁ hT_ne_ctorsA]
    have hpT : p.cvT.name = cvS.name := hnameS.symm
    rw [hpT, hself]; rfl
  have hc_wf_base : ∀ cA ∈ ctorsA,
      (cA.1.type.stripPis (p.nP + cA.2)).isSome = true ∧
      cA.1.type.hasFvar = false ∧
      cA.1.type.allLevelParamsDefined p.cvT.levelParams = true ∧
      cA.1.type.constsResolve env_base = true ∧
      cA.1.type.looseBVarsBounded 0 = true := by
    intro cA hcA
    obtain ⟨j, hjA, rfl⟩ := List.getElem_of_mem hcA
    have hj : j < p₀.ctors.length := by rwa [← hlenA]
    obtain ⟨c, cA', _, hc, hcA', _, hout_j⟩ := hout₁ j hj
    rw [List.getElem?_eq_getElem hjA] at hcA'; injection hcA' with hcA_eq; cases hcA_eq
    obtain ⟨_, _, cbs, es, _, _, hstrip_c, _⟩ := hout_j.residual
    have hst_some : (ctorsA[j].1.type.stripPis (p.nP + ctorsA[j].2)).isSome = true := by
      have hpN : p.nP = p₀.nP := rfl
      rw [hpN, hout_j.nF_eq, hstrip_c]; rfl
    obtain ⟨ty', ⟨_, _, _, _, hlbd₀, hfv₀, _, hlpd', hcr₀, _⟩, hcv⟩ := hout_j.cvCheck
    have hty_eq : ctorsA[j].1.type = ty' := by rw [hcv]
    have hfv' : ctorsA[j].1.type.hasFvar = false :=
      annotates_hasFvar_false hout_j.stored.2.2 hfv₀
    have hlbd' : ctorsA[j].1.type.looseBVarsBounded 0 = true :=
      annotates_looseBVarsBounded hout_j.stored.2.2 0 hlbd₀
    have hlpd'' : ctorsA[j].1.type.allLevelParamsDefined p.cvT.levelParams = true := by
      have hpL : p.cvT.levelParams = c.1.levelParams :=
        ((hctor_basis c (List.mem_of_getElem? hc)).1).symm
      rwa [hpL, hty_eq]
    have hcr₁ : ctorsA[j].1.type.constsResolve env₁ = true := by rw [hty_eq]; exact hcr₀
    have hcr_base : ctorsA[j].1.type.constsResolve env_base = true :=
      Ix.Kernel.Expr.constsResolve_le
        (fun k hk => by
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
          rw [hext_ctors.find hci]; rfl) hcr₁
    exact ⟨hst_some, hfv', hlpd'', hcr_base, hlbd'⟩
  have hfn_fresh_base : ∀ j, env_base.find? (Ix.Kernel.projFnName p.cvT.name j) = none := by
    intro j
    rw [find?_consSumCtors_ne p.nP ctorsA env₁
      (fun cA hcA => ne_projFnName_of_isProjFnShape_false (hshape_ctorsA cA hcA) _ _)]
    show (Env.mk (.indInfo cvS caps :: env.consts)).find? (Ix.Kernel.projFnName p₀.cvT.name j) = none
    rw [find?_cons_indInfo_ne _ _ _ (ne_projFnName_of_isProjFnShape_false hshapeT _ _)]
    exact hfn j
  have htbl_fresh_base : env_base.find? (Ix.Kernel.projTableName p.cvT.name) = none := by
    rw [find?_consSumCtors_ne p.nP ctorsA env₁
      (fun cA hcA => ne_projTableName_of_isProjFnShape_false (hshape_ctorsA cA hcA) _)]
    show (Env.mk (.indInfo cvS caps :: env.consts)).find? (Ix.Kernel.projTableName p₀.cvT.name) = none
    rw [find?_cons_indInfo_ne _ _ _ (ne_projTableName_of_isProjFnShape_false hshapeT _)]
    exact htbl
  obtain ⟨env₂, htable_ok, -⟩ :=
    checkNativeTable_ok (sortss := sortss) hT_in_base hc_wf_base hfn_fresh_base htbl_fresh_base
  have henv₂_eq : env₂ = env_base := by
    unfold Ix.Kernel.checkNativeTable at htable_ok
    have hpidx : p.nIdx ≠ 0 := hindexed
    cases ctorsA with
    | nil => simp at htable_ok; exact htable_ok.symm
    | cons cA cs =>
      cases cs with
      | cons _ _ => simp at htable_ok; exact htable_ok.symm
      | nil =>
        cases sortss with
        | nil => simp at htable_ok; exact htable_ok.symm
        | cons ss srest =>
          cases srest with
          | cons _ _ => simp at htable_ok; exact htable_ok.symm
          | nil =>
            simp only [pure, Except.pure, beq_iff_eq, hpidx, false_and, ↓reduceIte,
              Except.ok.injEq] at htable_ok
            exact htable_ok.symm
  have hsumInd : SumIndRunJ rulesJ env p₀.toInductiveShape
      (fun p₁ => Ix.Kernel.Model.nativeBlockCapsAt p₁ isRec) env₁ cvS p₁ :=
    ⟨cvS, s, bsT, cvS, hcheckT, Or.inl rfl, hstS, Or.inl rfl, rfl, rfl⟩
  have hcaps_eq : Ix.Kernel.Model.nativeBlockCaps p = caps := rfl
  refine ⟨p, env₂, rfl, ?_, hnd, isRec, env₁, cvS, p₁, p, ctorsA, sortss, kinds,
    tfvs_all, .sort s, isorts, hsumInd, rfl, rfl, hsum_ctors, ?_, hcaps_eq, ?_, ?_, ?_, htable_ok⟩
  · rw [henv₂_eq]
    apply congrArg Ix.Kernel.Env.mk
    rw [Decl.consts_consSumCtors_eq, hcaps_eq]
    simp [env₁]
  · simpa [p, p₁] using hclassify
  · simpa [p, p₁] using hop_all
  · simpa [p, p₁] using hisorts
  · simpa [p, p₁] using hfields_ok

end IxVM.Refinement.Decl

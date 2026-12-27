module

public import IxCK.Kernel.Verify.Cached.NativeABIRefCore
public import IxCK.Kernel.Verify.Cached.NativeRef
public import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Model.Capstone

public section

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-- Main forward replay over any `PhaseATrace`: given Phase-B acceptance of every
task `i < gFinal.tasks.size`, yields certified `envCtx envMod : Env .anon` with
`EnvThmSub envCtx envMod` and `EnvModelT V .verified envMod`. -/
theorem phaseATrace_replay_envModelT {V : Type w} [SetTheory V]
    {g₀ gFinal : PhaseAGhost} {ds : List (Declaration .anon)} {fuel : Nat}
    (htr : PhaseATrace g₀ ds gFinal)
    (hinv₀ : FinalHEnvInv g₀.ctx)
    (hbd₀ : ∀ k p, g₀.ctx.findSlot? k = some p → p.1.toNat ≤ g₀.limit)
    (hlen₀ : g₀.ctx.table.len.toNat ≤ g₀.limit)
    (hlim₀ : g₀.limit = 0)
    (hnone₀ : ∀ k, g₀.ctx.findSlot? k = none)
    (htrie₀ : g₀.indTrie = KeyTrie.empty)
    (hcaps₀ : g₀.ctx.hasNat = false ∧ g₀.ctx.hasStr = false ∧ g₀.ctx.hasPUnit = false)
    (htasks₀ : g₀.tasks = #[])
    (hc₀ : g₀.cache.Ok Env.empty)
    (hlc₀ : g₀.lc.Sound) (huc₀ : g₀.uc.Sound)
    (htasks_acc : ∀ i, i < gFinal.tasks.size →
      TaskAccepted gFinal.ctx gFinal.natOpCount gFinal.tasks fuel i) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree gFinal.ctx gFinal.limit envCtx ∧
      FinalHCapsMatch gFinal.ctx envCtx ∧
      gFinal.indTrie = mkTrieOfEnv envCtx ∧
      EnvThmSub envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have hgo : ∀ {g : PhaseAGhost} {ds' : List (Declaration .anon)},
      PhaseATrace g₀ ds' g →
      FinalHEnvPrefix g.ctx g.limit gFinal.ctx →
      g.tasks.size ≤ gFinal.tasks.size →
      (∀ i, i < g.tasks.size → gFinal.tasks.getD i default = g.tasks.getD i default) →
      (∀ i, g.tasks.size ≤ i → i < gFinal.tasks.size → g.limit ≤ (gFinal.tasks.getD i default).limit) →
      ∃ envCtx envMod : Env .anon,
        FinalHEnvInv g.ctx ∧
        (∀ k p, g.ctx.findSlot? k = some p → p.1.toNat ≤ g.limit) ∧
        g.ctx.table.len.toNat ≤ g.limit ∧
        HEnvAgree g.ctx g.limit envCtx ∧
        g.indTrie = mkTrieOfEnv envCtx ∧
        FinalHCapsMatch g.ctx envCtx ∧
        RecCtorsResolved envCtx ∧
        EnvThmSub envCtx envMod ∧
        EnvModelTU V .verified envMod ∧
        g.cache.Ok envCtx ∧ g.lc.Sound ∧ g.uc.Sound ∧
        (∀ i, i < g.tasks.size → (g.tasks.getD i default).limit < g.limit) ∧
        (∀ b c, b < g.limit →
          CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx) := by
    intro g ds' htr'
    induction htr' with
    | nil =>
      intro _ _ _ _
      have hag₀ : HEnvAgree g₀.ctx g₀.limit Env.empty :=
        ⟨fun k => by unfold FinalHEnv.indexedFind?; rw [hnone₀ k]; rfl,
         fun k _ hf => by rw [FinalHEnv.find?_eq, hnone₀ k] at hf; exact nomatch hf⟩
      refine ⟨Env.empty, Env.empty, hinv₀, hbd₀, hlen₀, hag₀, htrie₀,
        ⟨hcaps₀.1, hcaps₀.2.1, hcaps₀.2.2⟩, RecCtorsResolved.empty,
        EnvThmSub.refl _, EnvModelTU.empty, hc₀, hlc₀, huc₀,
        (by intro i hi; rw [htasks₀] at hi; exact nomatch hi),
        (by intro b c hb _; omega)⟩
    | @refresh g1 ds1 htr1 ih =>
      intro hpref htle hteq htge
      dsimp only at hpref htle hteq htge
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx := by
        refine ⟨fun k p hp => hpref.findSlot_eq k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hp),
          fun k p hn hp => hpref.findSlot_new_gt k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hn) hp,
          by rw [hpref.natOps_eq, FinalHEnv.refreshCaps_natOps],
          fun T hT => hpref.noLateAux T hT⟩
      obtain ⟨envCtx, envMod, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1⟩ := ih hpref1 htle hteq htge
      have hag1' : HEnvAgree (g1.ctx.refreshCaps g1.limit) g1.limit envCtx := hag1.refreshCaps g1.limit
      have hcaps1' : FinalHCapsMatch (g1.ctx.refreshCaps g1.limit) envCtx := by
        refine ⟨?_, ?_, ?_⟩
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.1
          · split
            · exact hcaps1.1
            · rw [hcaps1.1, natLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.1
          · split
            · exact hcaps1.2.1
            · rw [hcaps1.2.1, strLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.2
          · split
            · exact hcaps1.2.2
            · rw [hcaps1.2.2, punitReadyAt_eq hag1]; simp
      exact ⟨envCtx, envMod, FinalHEnv.refreshCaps_inv hinv1 _,
        fun k p hp => hbd1 k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
        by rw [FinalHEnv.refreshCaps_table]; exact hlen1,
        hag1', htrie1, hcaps1', hrc1, hsub1, hm1, hc1, hlc1, huc1, htlim1, hcp1⟩
    | @snoc g1 g2 ds1 d htr1 hs ih =>
      intro hpref2 htle2 hteq2 htge2
      have hpr1 := phaseATrace_prefix_props htr1 hinv₀.toShape hbd₀ hlen₀
      obtain ⟨hinv2p, hle12, _, hbd2p, hlen2p, hp12, hts12, hget12, hlim12⟩ :=
        phaseAStep_prefix_props hs hpr1.1 hpr1.2.2.2.1 hpr1.2.2.2.2.1
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx :=
        FinalHEnvPrefix.trans hpr1.2.2.2.1 hle12 hp12 hpref2
      have htle1 : g1.tasks.size ≤ gFinal.tasks.size := Nat.le_trans hts12 htle2
      have hteq1 : ∀ i, i < g1.tasks.size → gFinal.tasks.getD i default = g1.tasks.getD i default :=
        fun i hi => (hteq2 i (Nat.lt_of_lt_of_le hi hts12)).trans (hget12 i hi)
      have htge1 : ∀ i, g1.tasks.size ≤ i → i < gFinal.tasks.size →
          g1.limit ≤ (gFinal.tasks.getD i default).limit := by
        intro i h1 h2
        by_cases hlt : i < g2.tasks.size
        · rw [hteq2 i hlt, hlim12 i h1 hlt]; exact Nat.le_refl _
        · exact Nat.le_trans hle12 (htge2 i (by omega) h2)
      obtain ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1⟩ := ih hpref1 htle1 hteq1 htge1
      obtain ⟨⟨u1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF u1.mp.base2.wf
      have hnop1 : NatOpGuardInv envCtx1 := hsub1.natOpGuardInv u1.mp.toEnvFacts.nat_op_guard
      have hnoLate1 : HNoLateAux g1.ctx g1.limit := HNoLateAux.of_bound hbd1
      have hfa1 : FinalHEnvAgree envCtx1 g1.ctx := FinalHEnvAgree.of_caps hag1 hnoLate1 hcaps1
      cases hs with
      | sync ev d _ st' hrun =>
        dsimp only at *
        obtain ⟨added, _, hrunCtx⟩ := checkDeclNativeSeq_env_irrel cfPhaseAFuel false ev
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.cache g1.lc g1.uc (DualArena.ofEmpty 128) d st' hrun
        obtain ⟨hinv', _, hle', hbd', hlen', hag', htrie', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
          checkDeclNativeSeq_step rulesPack_rulesJ hinv1 hbd1 hlen1 hag1 htrie1 hcaps1
            hwf1 hrc1 (fun _ => hnop1) hc1 hlc1 huc1 hrunCtx
        have hcp_sync : ∀ b c, b < st'.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              cases Classical.em (j < g1.tasks.size) with
              | inl h => exact h
              | inr hge =>
                have hge' : g1.tasks.size ≤ j := Nat.le_of_not_lt hge
                have := htge2 j hge' hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change st'.limit ≤ tLim at this
                omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt
              rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ _ hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              cases Classical.em (j < g1.tasks.size) with
              | inl h => exact h
              | inr hge =>
                have hge' : g1.tasks.size ≤ j := Nat.le_of_not_lt hge
                have := htge2 j hge' hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change st'.limit ≤ tLim at this
                omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt
              rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ _ hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
        have htlim_sync : ∀ i, i < g1.tasks.size → (g1.tasks.getD i default).limit < st'.limit :=
          fun i hi => Nat.lt_of_lt_of_le (htlim1 i hi) hle'
        rcases hstep with heq | hrunJ
        · rw [heq] at hag' htrie' hcaps' hrc' hc'
          exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
            hrc', hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
        · have hU_nd : ∀ {block nP}, d = .indDecl block nP → basisPinHit block = none →
              ∃ added', ({ consts := added ++ envCtx1.consts } : Env .anon) = ⟨added' ++ envCtx1.consts⟩ ∧
                DeclUniformRunJ Semantics.rulesJND Rules.RedND envCtx1 block nP ⟨added' ++ envCtx1.consts⟩ := by
            intro block nP hd hpin
            subst hd
            have hseq' := checkDeclNativeSeq_indDecl_rulesJND htrie1
              (StoreClosed.of_envWF hwf1) hpin hrunCtx
            dsimp only at hseq'
            exact hseq'
          rcases declRunJ_rulesJ_of_thmSub hsub1 hrunJ hU_nd with ⟨heq0, _⟩ | ⟨added', haddEq, hrunMod⟩
          · rw [heq0] at hag' htrie' hcaps' hrc' hc'
            exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
              hrc', hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
          · have hsub2 : EnvThmSub ⟨added' ++ envCtx1.consts⟩ ⟨added' ++ envMod1.consts⟩ :=
              hsub1.append_same added'
            have hm2 : EnvModelTU V .verified ⟨added' ++ envMod1.consts⟩ :=
              declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
                (axiomBits_rulesJ envMod1) hE1
                (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
                hrunMod
            have hext : EnvExt envCtx1 ⟨added' ++ envCtx1.consts⟩ :=
              declRunJ_envExt (fun hb => basisRun_envExt hb)
                (fun hI => DeclUniformRunJ.envExt hI)
                (haddEq ▸ hrunJ)
            rw [haddEq] at hag' htrie' hcaps' hrc' hc'
            exact ⟨⟨added' ++ envCtx1.consts⟩, ⟨added' ++ envMod1.consts⟩,
              hinv', hbd', hlen', hag', htrie', hcaps', hrc', hsub2, hm2, hc', hlc', huc',
              htlim_sync, fun b c hb hcp => (hcp_sync b c hb hcp).weaken hext⟩
      | mode1 _ isDefn isThm cv val hint tyH valH pTyH pValH hlim hnotBoth hanc hct hnat
          hfresh hres hproj hnd htyW hvalW hpTyW hpValW htyE hvalE hpTyB hpTyF hpValB hpValF =>
        dsimp only at *
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm isDefn false false false false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyH valH pTyH (if isDefn then pValH else valH)
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hexpVW : (if isDefn then pValH else valH).Wf := by cases isDefn <;> assumption
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA, stype, u, htyAW, _, htyPre, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
            (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
        obtain ⟨_, hlbT, hfvT, _, _, hlpTA, hAnnT, htyEq⟩ := htyPre rfl
        obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, hvalEq⟩ := hvalPre rfl
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ hlbT, htyE ▸ hfvT, htyE ▸ hAnnT, hlpTA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        have htyEqE : pTyH.toExpr = tyA.toExpr := by rw [← htyEq]
        let hci : HConstInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH⟩ pValH hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH⟩
        let ciCtx : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ pValH.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by
          cases isDefn <;> cases isThm
          · exact hpTyW
          · exact ⟨hpTyW, .bvar 0⟩
          · exact ⟨hpTyW, hpValW⟩
          · exact ⟨hpTyW, hpValW⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isDefn <;> cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isDefn <;> cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            have hve := hvalEq rfl
            simp only [↓reduceIte] at hve
            simp only [ciCtx, ciMod, ↓reduceIte, htyEqE, hve]
            exact hsub1.cons_same _
          | false =>
            cases isThm with
            | true =>
              simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]
              exact hsub1.cons_thm_bvar _ _
            | false =>
              simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]
              exact hsub1.cons_same _
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1
            (if isDefn then .defnDecl cv val hint else if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            obtain ⟨hnoF, hdmF⟩ := hnat rfl
            simp only [ciMod, ↓reduceIte]
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
              (fun hc0 => by rw [keyListContainsFO_eq] at hnoF; rw [hnoF] at hc0; exact nomatch hc0),
              (fun hc0 => by rw [keyListContainsFO_eq] at hdmF; rw [hdmF] at hc0; exact nomatch hc0)⟩
          | false =>
            cases isThm with
            | true =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
                ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
                hvfJ, by simp [rulesJ_thmValue]⟩
            | false =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isDefn <;> cases isThm <;> simp [ciCtx])
        exact ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', by rw [htrie1]; rfl, hcaps', hrc', hsub', hm',
          hc1.weaken hextCtx, hlc1, huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
      | mode2Defn _ cv val hint tyH valH tyA valA tyRawA valRawA chkTyRes chkValRes
          c1' c2 uc1 uc2 hlim hanc hct hnat hfresh hres hproj hnd htyW hvalW htyE hvalE
          htyB htyF htyL hvalB hvalF hvalL hTyStep hValStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        obtain ⟨hvalAW, hvalRawE, hAnnV, hvalAL, hvalResPre, hc2_ok, huc2_ok⟩ :=
          hValStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) hvalW hvalE hvalB hvalF hvalL hc1_ok huc1_ok
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask false false true true chkTyRes chkValRes g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valA tyA valA
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, _,
          valA', vtype, _, hvalEq, _, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcIn_ok hrunT
        have htyA'eq : tyA' = tyA := htyEq rfl
        have hvalA'eq : valA' = valA := hvalEq rfl
        subst tyA' valA'
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hvalB, hvalE ▸ hvalF, hvalE ▸ hAnnV, hvalAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        let ci : ConstantInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
        let hci : HConstInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint
        have hextCtx : EnvExt envCtx1 ⟨ci :: envCtx1.consts⟩ :=
          EnvExt.cons (Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (ci := ci) (hci := hci) hnoneE ⟨htyAW, hvalAW⟩ rfl hcaps1
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1 (.defnDecl cv val hint) ⟨ci :: envMod1.consts⟩ :=
          ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
           (fun hc0 => by have h1 := hnat.1; rw [keyListContainsFO_eq] at h1; rw [h1] at hc0; exact nomatch hc0),
           (fun hc0 => by have h2 := hnat.2; rw [keyListContainsFO_eq] at h2; rw [h2] at hc0; exact nomatch hc0)⟩
        have hm' : EnvModelTU V .verified ⟨ci :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ci :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by simp [ci])
        refine ⟨⟨ci :: envCtx1.consts⟩, ⟨ci :: envMod1.consts⟩,
          hinv', hbd', (Nat.le_trans hlen' (Nat.succ_le_succ hlen1)), hag', ?_, hcaps', hrc', hsub1.cons_same ci, hm',
          hc2_ok.weaken hextCtx, hlc1, huc2_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
        rw [htrie1]
        change (mkTrieOfEnv envCtx1).overlay (.defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint) =
          mkTrieOfEnv ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint :: envCtx1.consts⟩
        rw [← htyRawE, ← hvalRawE]; rfl
      | mode2NonDefn _ isThm cv val tyH valH tyA tyRawA chkTyRes c1' uc1
          hlim hanc hct hfresh hres hproj hnd htyW hvalW htyE hvalE htyB htyF htyL hTyStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm false true false chkTyRes false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valH tyA valH
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
            (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
        have htyA'eq : tyA' = tyA := htyEq rfl
        subst tyA'
        obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, _⟩ := hvalPre rfl
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        let hci : HConstInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
        let ciCtx : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by
          cases isThm
          · exact htyAW
          · exact ⟨htyAW, .bvar 0⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true => exact hsub1.cons_thm_bvar _ _
          | false => exact hsub1.cons_same _
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1
            (if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true =>
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
              ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
              hvfJ, by simp [ciMod, rulesJ_thmValue]⟩
          | false => exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isThm <;> simp [ciCtx])
        refine ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', ?_, hcaps', hrc', hsub', hm',
          hc1_ok.weaken hextCtx, hlc1, huc1_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
        rw [htrie1]
        cases isThm <;> simp only [ciCtx, ↓reduceIte, Bool.false_eq_true] <;> rw [← htyRawE] <;> rfl
      | indPar _ block nP plannedAdded ctx' limit' env' indTrie' lc'
          hlim hanc hpin hpOk hparts hne hnb hseq hrcOk =>
        dsimp only at *
        have hlimGt : g1.limit < limit' := by
          have hleLen := seqInstallList_limit_eq hseq
          have hpos : 0 < plannedAdded.reverse.length := by
            cases plannedAdded with
            | nil => exact nomatch hne
            | cons _ _ => simp
          omega
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tInd : HDeclTask .anon :=
          .indTask g1.limit g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            nP g1.indTrie block plannedAdded
        have hteq_t : gFinal.tasks.getD tidx default = tInd := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tInd rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tInd).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change limit' ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tInd).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change limit' ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        have hU_nd : DeclUniformRunJ Semantics.rulesJND Rules.RedND envCtx1 block nP
            ⟨plannedAdded ++ envCtx1.consts⟩ :=
          (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcIn_ok hrunT).2
        obtain ⟨added', hrevE, hseqCtx⟩ := seqInstallList_env_irrel plannedAdded.reverse
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.lc ctx' limit' env' indTrie' lc' hseq
        obtain ⟨hinv', _, _, hbd', hlen', hag', htr', hcaps', hlc', hrev, hkeepV, _⟩ :=
          seqInstallList_spec hinv1 hbd1 hlen1 hag1 htrie1 hcaps1 hlc1 hseqCtx
        have hconstEq : ({ consts := added' ++ envCtx1.consts } : Env .anon).consts =
            plannedAdded ++ envCtx1.consts := by
          rw [hrev, List.reverse_reverse]
        have henvEq : ({ consts := added' ++ envCtx1.consts } : Env .anon) =
            ⟨plannedAdded ++ envCtx1.consts⟩ := by
          simpa using congrArg Env.mk hconstEq
        rw [henvEq] at hag' htr' hcaps' hkeepV
        have hkeep : ∀ k, (envCtx1.find? k).isSome = true →
            (({ consts := plannedAdded ++ envCtx1.consts } : Env .anon).find? k).isSome = true := by
          intro k hk
          cases hf : envCtx1.find? k with
          | none => rw [hf] at hk; exact nomatch hk
          | some ci => rw [hkeepV hf]; rfl
        have hrc' : RecCtorsResolved ⟨plannedAdded ++ envCtx1.consts⟩ :=
          RecCtorsResolved.of_hAdded hag' hrc1 rfl hkeep hrcOk
        have hU_mod : DeclUniformRunJ rulesJ Rules.Red envMod1 block nP
            ⟨plannedAdded ++ envMod1.consts⟩ :=
          declUniformRunJ_rulesJND_of_thmEquiv hsub1.equiv hU_nd
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1 (.indDecl block nP) ⟨plannedAdded ++ envMod1.consts⟩ := by
          simp only [DeclRunJ]
          rw [basisPinHitFO_eq] at hpin
          rw [Option.isNone_iff_eq_none.mp hpin]
          exact hU_mod
        have hm' : EnvModelTU V .verified ⟨plannedAdded ++ envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hextCtx : EnvExt envCtx1 ⟨plannedAdded ++ envCtx1.consts⟩ :=
          DeclUniformRunJ.envExt hU_nd
        have hcp_lt : ∀ b c, b < limit' →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev _ _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              cases Classical.em (j ≤ tidx) with
              | inl h => exact h
              | inr hgt =>
                have hge : (g1.tasks.push tInd).size ≤ j := by
                  rw [Array.size_push]; simp only [tidx] at hgt; omega
                have := htge2 j hge hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change limit' ≤ tLim at this
                omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
            exact hcp_le g1.limit c (Nat.le_refl _) (.stepVal hj ht htLimLe hprev hrunJ)
          | @stepInd _ j cPrev _ tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              cases Classical.em (j ≤ tidx) with
              | inl h => exact h
              | inr hgt =>
                have hge : (g1.tasks.push tInd).size ≤ j := by
                  rw [Array.size_push]; simp only [tidx] at hgt; omega
                have := htge2 j hge hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change limit' ≤ tLim at this
                omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht; exact Nat.le_refl _
            exact hcp_le g1.limit c (Nat.le_refl _) (.stepInd hj ht htLimLe hprev hrunJ)
        exact ⟨⟨plannedAdded ++ envCtx1.consts⟩, ⟨plannedAdded ++ envMod1.consts⟩,
          hinv', hbd', hlen', hag', htr', hcaps', hrc', hsub1.append_same plannedAdded, hm',
          hc1.weaken hextCtx, hlc', huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) hlimGt
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact hlimGt,
          fun b c hb hcp => (hcp_lt b c hb hcp).weaken hextCtx⟩
  obtain ⟨envCtx, envMod, _, hbd, _, hag, htrie, hcaps, _, hsub, hm, _, _, _, _, _⟩ :=
    hgo htr (FinalHEnvPrefix.refl (phaseATrace_prefix_props htr hinv₀.toShape hbd₀ hlen₀).2.2.2.1)
      (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => by omega)
  have hfind_eq : ∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k := by
    intro k
    rw [FinalHEnv.find?_eq, ← hag.1 k]
    unfold FinalHEnv.indexedFind?
    cases hs : gFinal.ctx.findSlot? k with
    | none => rfl
    | some p =>
      dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le (hbd k p hs))]
      rfl
  exact ⟨envCtx, envMod, hfind_eq, hag, hcaps, htrie, hsub, hm.toT⟩

/-! ## Section 8: Headline end-to-end `StrongModel` & consistency theorems for `NativeABI` -/

/-- Fold a list of `(words, byteLen)` `CFK1` chunks through `nativeEnvAddBatch`
starting from `env`. -/
def nativeLoadChunks (env : PhaseAEnv) : List (Array UInt32 × Nat) → PhaseAEnv
  | [] => env
  | (ws, len) :: rest => nativeLoadChunks (nativeEnvAddBatch env ws len) rest

theorem nativeLoadChunks_trace :
    ∀ (chunks : List (Array UInt32 × Nat)) (env env' : PhaseAEnv),
      nativeLoadChunks env chunks = env' →
      env'.failed = false →
      env.failed = false ∧
      ∃ ds : List (Declaration .anon),
        PhaseATrace (PhaseAGhost.ofEnv env) ds (PhaseAGhost.ofEnv env')
  | [], env, env', h, hok => by subst h; exact ⟨hok, [], .nil _⟩
  | (ws, len) :: rest, env, env', h, hok => by
    unfold nativeLoadChunks at h
    have h1ok : (nativeEnvAddBatch env ws len).failed = false :=
      (nativeLoadChunks_trace rest _ env' h hok).1
    obtain ⟨h0ok, ds1, _, htr1⟩ := nativeEnvAddBatch_trace rfl h1ok
    obtain ⟨_, ds2, htr2⟩ := nativeLoadChunks_trace rest _ env' h hok
    exact ⟨h0ok, ds1 ++ ds2, htr1.trans htr2⟩

private theorem find?_same_cv_of_thmEquiv {md : Mode} {envCtx envMod : Env md}
    (heq : EnvThmEquiv envCtx envMod) {k : Key md} {c : ConstantInfo md}
    (hf : envCtx.find? k = some c) :
    ∃ c', envMod.find? k = some c' ∧ c'.toConstantVal = c.toConstantVal := by
  have he := heq k
  rw [hf] at he
  cases h2 : envMod.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' : c.eraseThmVal = c'.eraseThmVal := Option.some.inj he
    refine ⟨c', rfl, ?_⟩
    cases c <;> cases c' <;>
      simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]

/-- **End-to-end `EnvModelT` for any `CFK1` chunk load whose tasks are all accepted.**
Links `env.ctx` directly to the modeled `envCtx`/`envMod` via `find?`, `HEnvAgree`,
`FinalHCapsMatch`, and `EnvThmEquiv`, allowing multi-worker slice covers (via
`nativeCheckBatchCached_sound`) to connect directly. -/
theorem nativeABI_of_tasksAccepted (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hacc : ∀ i, i < env.tasks.size →
      TaskAccepted env.ctx env.natOpCount env.tasks fuel i) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨_, ds, htr⟩ := nativeLoadChunks_trace chunks _ env hload hf
  obtain ⟨m, hpow, _, hm⟩ := nextPow2Loop_le_31 (target := capHint * 2 + 16) (by omega)
  obtain ⟨hinv₀, hlen₀, hnone₀⟩ := FinalHEnv.empty_inv (md := .anon) hpow hm true
  obtain ⟨envCtx, envMod, hfind_eq, hag, hcaps, _, hsub, hmod⟩ :=
    phaseATrace_replay_envModelT (V := V) htr hinv₀
      (fun k p hp => nomatch (hnone₀ k ▸ hp))
      (Nat.le_of_eq hlen₀) rfl hnone₀ rfl ⟨rfl, rfl, rfl⟩ rfl
      (by unfold nativeEnvEmpty; dsimp only; split <;> exact CheckCache.Ok.empty _)
      (LiftCache.empty_sound _) (UnliftCache.empty_sound _)
      hacc
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, hsub.equiv, hmod⟩

/-- **End-to-end `EnvModelT` for `NativeABI` (Root 3 `nativeCheckBatch`).**
Covers `mode = 0`, `mode = 1`, and `mode = 2` for any list of `CFK1` chunks. -/
theorem nativeABI_envModelT (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨hf, hacc⟩ := nativeCheckBatch_sound (Nat.zero_le _) (Nat.le_refl _)
    (by rw [Nat.sub_zero]; exact hchk) (by rw [Nat.sub_zero]; exact hpass)
  exact nativeABI_of_tasksAccepted V hcap hload hf (fun i hi => hacc i (Nat.zero_le _) hi)

/-- **End-to-end consistency (`False`) for `NativeABI` (Root 3 `nativeCheckBatch`).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `False`. -/
theorem nativeABI_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABI_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_False mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end consistency (`Empty`) for `NativeABI` (Root 3 `nativeCheckBatch`).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `Empty`. -/
theorem nativeABI_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABI_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_Empty mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end `EnvModelT` for persistent-cache `NativeABI` (Root 6 `nativeCheckBatchCached`).** -/
theorem nativeABICached_envModelT (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨hf, _, hacc⟩ := nativeCheckBatchCached_sound
    (nativeWorkerCacheEmpty_prov env.ctx env.natOpCount env.tasks fuel small)
    (Nat.zero_le _) (Nat.le_refl _) (by rw [Nat.sub_zero]; exact hchk) (by rw [Nat.sub_zero]; exact hpass)
  exact nativeABI_of_tasksAccepted V hcap hload hf (fun i hi => hacc i (Nat.zero_le _) hi)

/-- **End-to-end consistency (`False`) for persistent-cache `NativeABI` (Root 6).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `False`. -/
theorem nativeABICached_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABICached_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_False mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end consistency (`Empty`) for persistent-cache `NativeABI` (Root 6).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `Empty`. -/
theorem nativeABICached_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABICached_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_Empty mp c' (find?_mem hc') (by rw [hcv]; exact hty)

end Ix.Kernel

import IxCCGrounding.Ground
import IxCCGrounding.Root
import IxCCGrounding.Direct.Sites
import IxCCGrounding.CaseBlind
import IxCCGrounding.Adapt678
import IxCCGrounding.CaseLevels
import IxCCGrounding.RootInst
import IxCCGrounding.Graded
import IxCCGrounding.GradedHead
import IxCCGrounding.SelRetype
import IxCCGrounding.WordRoot
import IxCCGrounding.PcRoot
import IxCCGrounding.LimbWord
import IxCCGrounding.PcProp
import IxCCGrounding.StrLit
import IxCCGrounding.BigNatBridge
import IxCCGrounding.BigNatRoot
import IxCCGrounding.ArrayTheoremFree
import IxCCGrounding.Guess
import IxCCGrounding.ArrayLt
import IxCCGrounding.EmptyRec
import IxCCGrounding.NoTrap
import IxCCGrounding.StrictRuns
import IxCCGrounding.NoTrapL

/-! # The grounding library's axiom fence: every theorem presented as proved uses at most
the three standard axioms. Building the library checks it (`#guard_msgs`). -/

/-! ## W-c: recursors with parameters (`RecLevels`, `RecOrdFacts`, `RecOrdinary`, `Check`) -/

/-- info: 'IxCC.Grounding.recLevelAgree_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recLevelAgree_of_mem

/-- info: 'IxCC.Grounding.levelsAt_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.levelsAt_of_check

/-- info: 'IxCC.Grounding.instUniformRec_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.instUniformRec_of_check

/-- info: 'IxCC.Grounding.recClassB_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_ordinary

/-- info: 'IxCC.Grounding.lamPw_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamPw_of_check

/-- info: 'IxCC.Grounding.recOrdRules_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recOrdRules_of_check

/-- info: 'IxCC.Grounding.idUnivs_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.idUnivs_eval

/-- info: 'IxCC.Grounding.selfCalls_mentions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selfCalls_mentions

/-- info: 'IxCC.Grounding.selfCalls_evalConsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selfCalls_evalConsts

/-- info: 'IxCC.Grounding.recBodiesSelf_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recBodiesSelf_of_check

/-- info: 'IxCC.Grounding.spineOk_lamTeleG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineOk_lamTeleG

/-- info: 'IxCC.Grounding.paramsBlindIotaG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.paramsBlindIotaG

/-- info: 'IxCC.Grounding.ctorFields_canonP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctorFields_canonP

/-- info: 'IxCC.Grounding.fire_ordinaryK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_ordinaryK

/-- info: 'IxCC.Grounding.recShapeOrdinary_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recShapeOrdinary_of

/-- info: 'IxCC.Grounding.eq_of_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eq_of_inhabited

/-- info: 'IxCC.Grounding.eqn_tele' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqn_tele

/-- info: 'IxCC.Grounding.eqn_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqn_den

/-- info: 'IxCC.Grounding.okClosed_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.okClosed_of_check

/-- info: 'IxCC.Grounding.termCorr_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.termCorr_of_check

/-- info: 'IxCC.Grounding.eqnShape_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqnShape_body

/-- info: 'IxCC.Grounding.groundFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFacts_of_check

/-- info: 'IxCC.Grounding.runs_of_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_corr

/-- info: 'IxCC.Grounding.runs_of_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sites

/-- info: 'IxCC.Grounding.fundHyps_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHyps_of

/-- info: 'IxCC.Grounding.allP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP

/-- info: 'IxCC.Grounding.fundamental_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundamental_const

/-- info: 'IxCC.Grounding.fundamental_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundamental_term

/-- info: 'IxCC.Grounding.allP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP_of_check

/-- info: 'IxCC.Grounding.const_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.const_of_check

/-- info: 'IxCC.Grounding.apply_clo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.apply_clo

/-- info: 'IxCC.Grounding.apply_pap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.apply_pap

/-- info: 'IxCC.Grounding.last_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.last_regime

/-- info: 'IxCC.Grounding.proj_con' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.proj_con

/-- info: 'IxCC.Grounding.prim_fire_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.prim_fire_nat

/-- info: 'IxCC.Grounding.lit_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lit_den

/-- info: 'IxCC.Grounding.lit_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lit_mem

/-- info: 'IxCC.Grounding.litSet_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.litSet_indep

/-- info: 'IxCC.Grounding.natFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natFacts

/-- info: 'IxCC.Grounding.lvAt_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lvAt_inst

/-- info: 'IxCC.Grounding.relEnv_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_get

/-- info: 'IxCC.Grounding.den_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_agree

/-- info: 'IxCC.Grounding.den_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_lift

/-- info: 'IxCC.Grounding.den_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst

/-- info: 'IxCC.Grounding.fits_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_inst

/-- info: 'IxCC.Grounding.inst_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.inst_self

/-- info: 'IxCC.Grounding.holds_substPW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.holds_substPW

/-- info: 'IxCC.Grounding.lamTele_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamTele_app

/-- info: 'IxCC.Grounding.lamTele_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamTele_mem

/-- info: 'IxCC.Grounding.fits_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_transport

/-- info: 'IxCC.Grounding.appChain_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.appChain_of_fits

/-- info: 'IxCC.Grounding.fieldDom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fieldDom_iff

/-- info: 'IxCC.Grounding.wrapper_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wrapper_corr

/-- info: 'IxCC.Grounding.wrapper_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wrapper_mem

/-- info: 'IxCC.Grounding.caseIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseIota

/-- info: 'IxCC.Grounding.caseFires_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_shape

/-- info: 'IxCC.Grounding.caseStored_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseStored_of_check

/-- info: 'IxCC.Grounding.caseProg_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseProg_of_check

/-- info: 'IxCC.Grounding.caseFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFacts_of_check

/-- info: 'IxCC.Grounding.caseFires_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_check

/-- info: 'IxCC.Grounding.rootFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootFacts_of_check

/-- info: 'IxCC.Grounding.foArgs_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.foArgs_of_check

/-- info: 'IxCC.Grounding.resultTag_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.resultTag_of_check

/-- info: 'IxCC.Grounding.boolListed_of_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.boolListed_of_check

/-- info: 'IxCC.Grounding.allP_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP_of_facts

/-- info: 'IxCC.Grounding.rootSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound

/-- info: 'IxCC.Grounding.fibRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fibRoot

/-- info: 'IxCC.Grounding.decideRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.decideRoot

/-- info: 'IxCC.Grounding.neverProp_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.neverProp_of_check

/-- info: 'IxCC.Grounding.eval_ne_zero_of_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_ne_zero_of_never

/-- info: 'IxCC.Grounding.projSort_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projSort_of

/-- info: 'IxCC.Grounding.holds_of_pwAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.holds_of_pwAt

/-- info: 'IxCC.Grounding.profAt_of_lvAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.profAt_of_lvAt

/-- info: 'IxCC.Grounding.maxPlusLe_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.maxPlusLe_sound

/-- info: 'IxCC.Grounding.lvlEq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lvlEq_sound

/-- info: 'IxCC.Grounding.litEqE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.litEqE_sound

/-- info: 'IxCC.Grounding.eqUpTo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqUpTo_sound

/-- info: 'IxCC.Grounding.den_inst1Lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst1Lift

/-- info: 'IxCC.Grounding.fits_inst1Lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_inst1Lift

/-- info: 'IxCC.Grounding.fits_uninst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_uninst

/-- info: 'IxCC.Grounding.piR_mem_univ'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.piR_mem_univ'

/-- info: 'IxCC.Grounding.hasTy_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.hasTy_app

/-- info: 'IxCC.Grounding.hasTy_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.hasTy_lam

/-- info: 'IxCC.Grounding.hasTy_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.hasTy_pi

/-- info: 'IxCC.Grounding.reduces_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.reduces_beta

/-- info: 'IxCC.Grounding.reduces_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.reduces_delta

/-- info: 'IxCC.Grounding.reduces_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.reduces_proj

/-- info: 'IxCC.Grounding.checks_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.checks_lam

/-- info: 'IxCC.Grounding.direct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.direct_sound

/-! G2b: the level comparison's `imax a a` collapse, ι and the `Nat` primitives in the conversion, a
string literal by its constructor form, the step at its own fuel, the renaming-tolerant `case`
recursor clause and its implication from the landed one. -/

/-- info: 'IxCC.Grounding.eval_imaxCollapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_imaxCollapse

/-- info: 'IxCC.Grounding.eval_lvlNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_lvlNorm

/-- info: 'IxCC.Grounding.den_inst_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst_exact

/-- info: 'IxCC.Grounding.reduces_strLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.reduces_strLit

/-- info: 'IxCC.Grounding.fits_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_rest

/-- info: 'IxCC.Grounding.den_majorForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_majorForm

/-- info: 'IxCC.Grounding.primStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.primStep_sound

/-- info: 'IxCC.Grounding.iotaStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.iotaStep_sound

/-- info: 'IxCC.Grounding.step_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.step_of

/-- info: 'IxCC.Grounding.caseRec_of_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseRec_of_named

/-- info: 'IxCC.Grounding.caseStored_of_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseStored_of_named

/-- info: 'IxCC.Grounding.KTab.get?_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.KTab.get?_empty

/-- info: 'IxCC.Grounding.KTab.get?_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.KTab.get?_insert

/-- info: 'IxCC.Grounding.KTab.get_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.KTab.get_of

/-- info: 'IxCC.Grounding.DCtx.findProj?_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.DCtx.findProj?_eq

/-- info: 'IxCC.Grounding.DCtx.neverProp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.DCtx.neverProp_sound

/-- info: 'IxCC.Grounding.betaStar_reduces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.betaStar_reduces

/-- info: 'IxCC.Grounding.fitsWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fitsWith_sound

/-- info: 'IxCC.Grounding.spine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spine_sound

/-- info: 'IxCC.Grounding.termRefused_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.termRefused_sound

/-- info: 'IxCC.Grounding.runPair_mem_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runPair_mem_of_check

/-- info: 'IxCC.Grounding.sitesOkRes_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sitesOkRes_of_sitesOk

/-- info: 'IxCC.Grounding.sitesOk_of_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sitesOk_of_res

/-- info: 'IxCC.Grounding.directFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.directFacts_of_check

/-- info: 'IxCC.Grounding.sitesOkRes_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sitesOkRes_of_direct

/-- info: 'IxCC.Grounding.allP_of_check_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP_of_check_of_sitesOk

/-- info: 'IxCC.Grounding.const_of_check_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.const_of_check_of_sitesOk

/-- info: 'IxCC.Grounding.rootSound_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_of_sitesOk

/-- info: 'IxCC.Grounding.fibRoot_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fibRoot_of_sitesOk

/-- info: 'IxCC.Grounding.decideRoot_of_sitesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.decideRoot_of_sitesOk

/-! G3 parts A and B: recursor classes, the checked recursor shape, a recursor head. -/

/-- info: 'IxCC.Grounding.recClassB_recr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_recr

/-- info: 'IxCC.Grounding.recFacts_of_noRecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recFacts_of_noRecr

/-- info: 'IxCC.Grounding.groundFacts_of_noRecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFacts_of_noRecr

/-- info: 'IxCC.Grounding.groundCheckWith_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundCheckWith_mono

/-- info: 'IxCC.Grounding.recClass_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClass_of

/-- info: 'IxCC.Grounding.recStored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recStored_of_check

/-- info: 'IxCC.Grounding.eqReflBasis_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqReflBasis_of_check

/-- info: 'IxCC.Grounding.eqReflBasisB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqReflBasisB_of

/-- info: 'IxCC.Grounding.recShape_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recShape_of

/-- info: 'IxCC.Grounding.head_tele' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.head_tele

/-- info: 'IxCC.Grounding.fire_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_step

/-- info: 'IxCC.Grounding.rootSound_noRecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_noRecr

/-- info: 'IxCC.Grounding.fibRoot_noRecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fibRoot_noRecr

/-- info: 'IxCC.Grounding.decideRoot_noRecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.decideRoot_noRecr

/-! G3 part C: `Eq.rec` admitted (F3). -/

/-- info: 'IxCC.Grounding.eq_of_inhabited_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eq_of_inhabited_pt

/-- info: 'IxCC.Grounding.recClassB_eqRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_eqRec

/-- info: 'IxCC.Grounding.recFacts_of_emptyOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recFacts_of_emptyOnly

/-- info: 'IxCC.Grounding.eqRecBasis_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqRecBasis_of_check

/-- info: 'IxCC.Grounding.eqRecBasisB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqRecBasisB_of

/-- info: 'IxCC.Grounding.peelLams_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.peelLams_corr

/-- info: 'IxCC.Grounding.peelLams_eqRecRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.peelLams_eqRecRhs

/-- info: 'IxCC.Grounding.eqRefl_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqRefl_pt

/-- info: 'IxCC.Grounding.eqRec_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eqRec_iota

/-- info: 'IxCC.Grounding.recClassB_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_flat

/-- info: 'IxCC.Grounding.recFacts_of_eqRecOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recFacts_of_eqRecOnly

/-- info: 'IxCC.Grounding.lamSplit_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.lamSplit_spec

/-- info: 'IxCC.Grounding.piSplit_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.piSplit_length

/-- info: 'IxCC.Grounding.recTele_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recTele_of_check

/-- info: 'IxCC.Grounding.recProg_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recProg_of_check

/-- info: 'IxCC.Grounding.recCtorsRaw_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recCtorsRaw_of_check

/-- info: 'IxCC.Grounding.getAppArgs_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.getAppArgs_inst

/-- info: 'IxCC.Grounding.lamTele_app_doms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamTele_app_doms

/-- info: 'IxCC.Grounding.flatIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.flatIota

/-- info: 'IxCC.Grounding.ctorImage_noLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctorImage_noLevels

/-- info: 'IxCC.Grounding.ctorImage_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctorImage_canon

/-- info: 'IxCC.Grounding.relSlots_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relSlots_reverse

/-- info: 'IxCC.Grounding.flatIota_noLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.flatIota_noLevels

/-! ## The fragment's clause for fixed-width words (stage W1): no `word` entry in `Sl` -/

/-- info: 'IxCC.Grounding.noWord_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.noWord_of

/-! ## G3, part E: recursors without parameters whose rule bodies run (`noParams`) -/

/-- info: 'IxCC.Grounding.recClassB_noParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_noParams

/-- info: 'IxCC.Grounding.recFacts_of_flatOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recFacts_of_flatOnly

/-- info: 'IxCC.Grounding.recFields_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recFields_of_check

/-- info: 'IxCC.Grounding.recBodies_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recBodies_of_check

/-- info: 'IxCC.Grounding.recSites_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recSites_of_check

/-- info: 'IxCC.Grounding.recShapeNoParams_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recShapeNoParams_of

/-- info: 'IxCC.Grounding.holds_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.holds_below

/-- info: 'IxCC.Grounding.evalSites_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.evalSites_congr

/-- info: 'IxCC.Grounding.evalConsts_mentions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.evalConsts_mentions

/-- info: 'IxCC.Grounding.evalConsts_peel' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.evalConsts_peel

/-- info: 'IxCC.Grounding.lamTele_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamTele_inj

/-- info: 'IxCC.Grounding.piBody_piTele' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.piBody_piTele

/-- info: 'IxCC.Grounding.piBody_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.piBody_inst

/-- info: 'IxCC.Grounding.ruleSites_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ruleSites_ok

/-- info: 'IxCC.Grounding.runs_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_peel

/-- info: 'IxCC.Grounding.relEnv_pushAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_pushAll

/-- info: 'IxCC.Grounding.ctxSat_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctxSat_of_fits

/-- info: 'IxCC.Grounding.noParamsIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noParamsIota

/-- info: 'IxCC.Grounding.ctorFields_noLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctorFields_noLevels

/-- info: 'IxCC.Grounding.ctorFields_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctorFields_canon

/-- info: 'IxCC.Grounding.fire_noParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_noParams

/-! GR12: ι directly from `Ix.Kernel.IotaLaw`; the `case` lemma without canonicity. -/

/-- info: 'IxCC.Grounding.caseRulesBlind_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseRulesBlind_of_check

/-- info: 'IxCC.Grounding.den_inst_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst_cv

/-- info: 'IxCC.Grounding.den_inst_exact_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst_exact_cv

/-- info: 'IxCC.Grounding.fits_inst_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_inst_cv

/-- info: 'IxCC.Grounding.den_uninst_exact_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_uninst_exact_cv

/-- info: 'IxCC.Grounding.evalEqList_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.evalEqList_length

/-- info: 'IxCC.Grounding.den_inst_evalEqList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_inst_evalEqList

/-- info: 'IxCC.Grounding.fits_inst_evalEqList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_inst_evalEqList

/-- info: 'IxCC.Grounding.litSet_indep_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.litSet_indep_cv

/-- info: 'IxCC.Grounding.relV_lit_eq_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_lit_eq_cv

/-- info: 'IxCC.Grounding.lamR_dom_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamR_dom_of_mem

/-- info: 'IxCC.Grounding.spineOk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineOk_append

/-- info: 'IxCC.Grounding.fits_of_spineOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_of_spineOk

/-- info: 'IxCC.Grounding.fields_fit_of_spineOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fields_fit_of_spineOk

/-- info: 'IxCC.Grounding.caseIotaG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseIotaG

/-- info: 'IxCC.Grounding.caseFires_of_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_blind

/-! GR12: the canonicity-free family (`LawsNoCanon`, `NoCanon`), and the laws other than canonicity (`LawsCore`). -/

/-- info: 'IxCC.Grounding.lawsCore_of_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lawsCore_of_laws

/-- info: 'IxCC.Grounding.LawsNoCanon.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.LawsNoCanon.core

/-- info: 'IxCC.Grounding.recNoLevels_ctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recNoLevels_ctor

/-- info: 'IxCC.Grounding.noCanon_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noCanon_of_check

/-- info: 'IxCC.Grounding.caseBlind_of_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseBlind_of_noCanon

/-- info: 'IxCC.Grounding.caseFires_of_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_noCanon

/-- info: 'IxCC.Grounding.fundHyps_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHyps_of_core

/-- info: 'IxCC.Grounding.fundHyps_of_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHyps_of_noCanon

/-- info: 'IxCC.Grounding.allP_of_check_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP_of_check_noCanon

/-- info: 'IxCC.Grounding.const_of_check_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.const_of_check_noCanon

/-- info: 'IxCC.Grounding.rootSound_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_core

/-- info: 'IxCC.Grounding.rootSound_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_noCanon

/-- info: 'IxCC.Grounding.fibRoot_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fibRoot_noCanon

/-- info: 'IxCC.Grounding.decideRoot_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.decideRoot_noCanon

/-! Adapters from `Ix.Kernel.Model`'s fields to the canonicity-free laws (`Adapt678`). -/

/-- info: 'IxCC.Grounding.litDefs_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.litDefs_of_check

/-- info: 'IxCC.Grounding.finalSort_of_stripPis' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.finalSort_of_stripPis

/-- info: 'IxCC.Grounding.projCtor_of_projLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projCtor_of_projLaw

/-- info: 'IxCC.Grounding.eval2_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_div

/-- info: 'IxCC.Grounding.eval2_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_mod

/-- info: 'IxCC.Grounding.eval2_shiftLeft' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_shiftLeft

/-- info: 'IxCC.Grounding.eval2_shiftRight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_shiftRight

/-- info: 'IxCC.Grounding.eval2_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_beq

/-- info: 'IxCC.Grounding.eval2_ble' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_ble

/-- info: 'IxCC.Grounding.natAccel_of_litOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natAccel_of_litOps

/-- info: 'IxCC.Grounding.lawsNoCanon_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lawsNoCanon_of_model

/-- info: 'IxCC.Grounding.allP_of_check_678' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allP_of_check_678

/-- info: 'IxCC.Grounding.const_of_check_678' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.const_of_check_678

/-- info: 'IxCC.Grounding.rootSound_678' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678

/-- info: 'IxCC.Grounding.fibRoot_678' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fibRoot_678

/-- info: 'IxCC.Grounding.decideRoot_678' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.decideRoot_678

/-! **The canonicity-free root theorems conclude exactly what the landed ones do**: each `example`
states the landed theorem's hypotheses with `LawsNoCanon` for `Laws` and the `NoCanon` fact (or its
checker) added, and its conclusion copied word for word from the landed theorem, and is proved by
the new theorem. -/

section NoCanonConclusions

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example (hL : LawsNoCanon M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonB p env κ Sl = true)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl)) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (Ok p ann) k :=
  allP_of_check_noCanon hL hchk hnc hT

example (hL : LawsNoCanon M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonB p env κ Sl = true)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {ls : Levels} {c : CId} {v : Value} {φ : LevelParam → Nat}
    (hrun : IxCC.Src.evalConst p k ls c = .ok v) (hc : c ∈ Sl) (hOk : Ok p ann c ls)
    (hlv : LvAt φ (lpsOf c) ls) :
    RelV M p κ lpsOf (· ∈ Sl) (Ok p ann) v (M.cval (κ c) φ) :=
  const_of_check_noCanon hL hchk hnc hT hrun hc hOk hlv

example (hL : LawsNoCanon M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId} {args : List FoTy} {res : FoTy}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl))
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_noCanon hL hG hC hNC hR hT hA hrun hrb hRT hO φ ρ X hX

example (hL : LawsNoCanon M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl))
    (hR : RootFacts p env κ ann (· ∈ Sl) root [.nat] .nat)
    (hD : DirectFacts p env κ lpsOf ann (· ∈ Sl))
    {k n : Nat} {v : Value} {w : Nat} (hrun : IxCC.Src.run p k root [.lit n] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some (.nat w)) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    (X : V) (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (litE n)) X) :
    Denotes M.cval env φ ρ (litE w) X :=
  fibRoot_noCanon hL hG hC hNC hR hD hrun hrb φ ρ X hX

example (hL : LawsNoCanon M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root boolD : CId}
    (hb : p.known.bool = some boolD) (hBL : BoolListed p boolD)
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl))
    (hR : RootFacts p env κ ann (· ∈ Sl) root [] (.enum boolD))
    (hD : DirectFacts p env κ lpsOf ann (· ∈ Sl))
    (hRT : ResultTag p env κ (· ∈ Sl) (.enum boolD) (.ctor 1 []))
    {k : Nat} {v : Value} (hrun : IxCC.Src.run p k root [] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some (.ctor 1 [])) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) (X : V) (hX : Denotes M.cval env φ ρ (.const (κ root) []) X) :
    Denotes M.cval env φ ρ (.const boolTrueName []) X :=
  decideRoot_noCanon hL hb hBL hG hC hNC hR hD hRT hrun hrb φ ρ X hX

end NoCanonConclusions

/-! **The root theorems directly over `Ix.Kernel.Model` conclude exactly what the landed ones do**:
each `example` quantifies over `{M : Model V env}` directly (no copied law structure) with the
decided premise `LitDefs` (or its checker) added, and its conclusion copied word for word from the
landed theorem. -/

section Conclusions678

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonB p env κ Sl = true)
    (hld : litDefsB env = true)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl)) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (Ok p ann) k :=
  allP_of_check_678 hchk hnc hld hT

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonB p env κ Sl = true)
    (hld : litDefsB env = true)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {ls : Levels} {c : CId} {v : Value} {φ : LevelParam → Nat}
    (hrun : IxCC.Src.evalConst p k ls c = .ok v) (hc : c ∈ Sl) (hOk : Ok p ann c ls)
    (hlv : LvAt φ (lpsOf c) ls) :
    RelV M p κ lpsOf (· ∈ Sl) (Ok p ann) v (M.cval (κ c) φ) :=
  const_of_check_678 hchk hnc hld hT hrun hc hOk hlv

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId} {args : List FoTy} {res : FoTy}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678 hG hC hNC hLD hR hT hA hrun hrb hRT hO φ ρ X hX

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hR : RootFacts p env κ ann (· ∈ Sl) root [.nat] .nat)
    (hD : DirectFacts p env κ lpsOf ann (· ∈ Sl))
    {k n : Nat} {v : Value} {w : Nat} (hrun : IxCC.Src.run p k root [.lit n] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some (.nat w)) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    (X : V) (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (litE n)) X) :
    Denotes M.cval env φ ρ (litE w) X :=
  fibRoot_678 hG hC hNC hLD hR hD hrun hrb φ ρ X hX

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root boolD : CId}
    (hb : p.known.bool = some boolD) (hBL : BoolListed p boolD)
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFacts p env κ (· ∈ Sl))
    (hNC : NoCanon p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hR : RootFacts p env κ ann (· ∈ Sl) root [] (.enum boolD))
    (hD : DirectFacts p env κ lpsOf ann (· ∈ Sl))
    (hRT : ResultTag p env κ (· ∈ Sl) (.enum boolD) (.ctor 1 []))
    {k : Nat} {v : Value} (hrun : IxCC.Src.run p k root [] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some (.ctor 1 [])) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) (X : V) (hX : Denotes M.cval env φ ρ (.const (κ root) []) X) :
    Denotes M.cval env φ ρ (.const boolTrueName []) X :=
  decideRoot_678 hb hBL hG hC hNC hLD hR hD hRT hrun hrb φ ρ X hX

end Conclusions678

/-! **Step A: `case` entries over level-polymorphic families under a verified instance set**
(`IxCCGrounding.CaseLevels`, `IxCCGrounding.RootInst`). -/

/-- info: 'IxCC.Grounding.substFn_of_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.substFn_of_agree

/-- info: 'IxCC.Grounding.majorAt_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.majorAt_of_agree

/-- info: 'IxCC.Grounding.majorAt_of_evalEqList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.majorAt_of_evalEqList

/-- info: 'IxCC.Grounding.caseFires_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_agree

/-- info: 'IxCC.Grounding.posIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.posIn_spec

/-- info: 'IxCC.Grounding.eval_φAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_φAt

/-- info: 'IxCC.Grounding.instFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.instFacts_of_check

/-- info: 'IxCC.Grounding.caseLevelAgree_of_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseLevelAgree_of_inst

/-- info: 'IxCC.Grounding.CaseFactsRead.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.CaseFactsRead.facts

/-- info: 'IxCC.Grounding.caseFactsRead_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFactsRead_of_check

/-- info: 'IxCC.Grounding.noCanonA_of_noCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noCanonA_of_noCanon

/-- info: 'IxCC.Grounding.noCanonA_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noCanonA_of_check

/-- info: 'IxCC.Grounding.caseFires_of_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_inst

/-- info: 'IxCC.Grounding.runs_of_sitesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sitesIn

/-- info: 'IxCC.Grounding.fundHyps_of_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHyps_of_inst

/-- info: 'IxCC.Grounding.rootSound_678A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678A

/-- info: 'IxCC.Grounding.rootSound_678A_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678A_of_check

/-! **`rootSound_678A` concludes exactly what `rootSound_678` does**: the `example` states
`rootSound_678`'s hypotheses with `CaseFactsRead` for `CaseFacts`, `NoCanonA` for `NoCanon` and the
instance premises added, and `rootSound_678`'s conclusion copied word for word; the second, the
Boolean form, with `noCanonAB` for `noCanonB` and `instCheckB` added. -/

section ConclusionsA

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId} {args : List FoTy} {res : FoTy}
    {Inst : List (CId × Levels)}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFactsRead p env κ (· ∈ Sl))
    (hNC : NoCanonA p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hI : InstClosed p Inst) (hU : InstUniform p env κ lpsOf Inst) (hroot : (root, []) ∈ Inst)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678A hG hC hNC hLD hI hU hroot hR hT hA hrun hrb hRT hO φ ρ X hX

example {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId} {args : List FoTy} {res : FoTy}
    {Inst : List (CId × Levels)}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true) (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    (hT : SitesOkRes M p κ lpsOf ann (· ∈ Sl))
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678A_of_check hchk hnc hld hinst hR hT hA hrun hrb hRT hO φ ρ X hX

end ConclusionsA

/-! **Typing at refused sites from #678's `graded` field** (`IxCCGrounding.Graded`). -/

/-- info: 'IxCC.Grounding.piBody_of_nthMeta' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.piBody_of_nthMeta

/-- info: 'IxCC.Grounding.piBody_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.piBody_succ

/-- info: 'IxCC.Grounding.headRegimeAt_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeAt_of_check

/-- info: 'IxCC.Grounding.headRegimeRes_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeRes_of_check

/-- info: 'IxCC.Grounding.graded_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.graded_sites

/-- info: 'IxCC.Grounding.graded_lam_of_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.graded_lam_of_pi

/-- info: 'IxCC.Grounding.runPair_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runPair_graded

/-- info: 'IxCC.Grounding.exists_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.exists_snoc

/-- info: 'IxCC.Grounding.spine_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spine_mem

/-- info: 'IxCC.Grounding.head_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.head_pos

/-- info: 'IxCC.Grounding.sitesOkRes_of_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sitesOkRes_of_graded

/-- info: 'IxCC.Grounding.rootSound_678G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678G

/-- info: 'IxCC.Grounding.rootSound_678G_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678G_of_check

/-! **`rootSound_678G` concludes exactly what `rootSound_678A` does, with no typing hypothesis**: the
`example`s state `rootSound_678A`'s hypotheses (and its Boolean form's) with `SitesOkRes` replaced by
`GradedLaw` and `HeadRegimeRes` (`headRegimeResB`), the conclusion copied word for word. -/

section ConclusionsG

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFactsRead p env κ (· ∈ Sl))
    (hNC : NoCanonA p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hI : InstClosed p Inst) (hU : InstUniform p env κ lpsOf Inst) (hroot : (root, []) ∈ Inst)
    (hH : HeadRegimeRes p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678G hG hC hNC hLD hI hU hroot hH hR hA hrun hrb hRT hO φ ρ X hX

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true) (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeResB p env κ lpsOf ann Sl = true)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678G_of_check hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

end ConclusionsG

/-! ## Step C: a `let` in a run term (the correspondence through a substitution, `Runs` with `σ`,
the environment relation under it, the walks' `let` cases) -/

/-- info: 'IxCC.Grounding.idσ_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Grounding.idσ_zero

/-- info: 'IxCC.Grounding.liftσ_idσ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.liftσ_idσ

/-- info: 'IxCC.Grounding.idσ_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.idσ_get

/-- info: 'IxCC.Grounding.subAt0_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.subAt0_of_check

/-- info: 'IxCC.Grounding.termCorrS_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.termCorrS_of_check

/-- info: 'IxCC.Grounding.corrSB_idσ_of_termCorrB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.corrSB_idσ_of_termCorrB

/-- info: 'IxCC.Grounding.corrSB_of_termCorrB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.corrSB_of_termCorrB

/-- info: 'IxCC.Grounding.termCorrS_of_termCorr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.termCorrS_of_termCorr

/-- info: 'IxCC.Grounding.denotesIn_of_subAt0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesIn_of_subAt0

/-- info: 'IxCC.Grounding.skipEnv_push_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.skipEnv_push_one

/-- info: 'IxCC.Grounding.relEnv_liftAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_liftAll

/-- info: 'IxCC.Grounding.relEnv_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_lift

/-- info: 'IxCC.Grounding.mentions_let_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.mentions_let_val

/-- info: 'IxCC.Grounding.mentions_let_body' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.mentions_let_body

/-- info: 'IxCC.Grounding.relEnv_pushAll_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_pushAll_gen

/-- info: 'IxCC.Grounding.evalSites_mem_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.evalSites_mem_P

/-- info: 'IxCC.Grounding.gradedBy_of_subAt0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_of_subAt0

/-! **Every run-term site typed from `graded`: the head's type read through δ and β** (`IxCCGrounding.GradedHead`, step 1b). -/

/-- info: 'IxCC.Grounding.holds_pwChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.holds_pwChain

/-- info: 'IxCC.Grounding.tyRead_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tyRead_of_check

/-- info: 'IxCC.Grounding.spineRead_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineRead_of_check

/-- info: 'IxCC.Grounding.SpineRead.head_getApp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.SpineRead.head_getApp

/-- info: 'IxCC.Grounding.tyRead_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tyRead_prefix

/-- info: 'IxCC.Grounding.spineRead_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineRead_prefix

/-- info: 'IxCC.Grounding.mem_evalSitesPs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mem_evalSitesPs

/-- info: 'IxCC.Grounding.mem_filter_irr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mem_filter_irr

/-- info: 'IxCC.Grounding.profileOf_mem_okProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.profileOf_mem_okProfiles

/-- info: 'IxCC.Grounding.headRegime_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegime_of_check

/-- info: 'IxCC.Grounding.mem_spineHere' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.mem_spineHere

/-- info: 'IxCC.Grounding.spinesPs_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spinesPs_tail

/-- info: 'IxCC.Grounding.spinesPs_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spinesPs_cover

/-- info: 'IxCC.Grounding.take_dropLast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.take_dropLast

/-- info: 'IxCC.Grounding.headRegimeS_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeS_of_check

/-- info: 'IxCC.Grounding.gradedBy_mkAppN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_mkAppN

/-- info: 'IxCC.Grounding.spineMem_of_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineMem_of_graded

/-- info: 'IxCC.Grounding.beta_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.beta_peel

/-- info: 'IxCC.Grounding.gradedBy_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_lift

/-- info: 'IxCC.Grounding.gradedBy_lift1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_lift1

/-- info: 'IxCC.Grounding.denotesList_lift1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesList_lift1

/-- info: 'IxCC.Grounding.tyRead_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tyRead_pos

/-! **The η-short step** (`TyRead.deltaShort`, GR21): a definition with no level parameter whose
value has fewer λs than its arguments, its λs consumed and its body applied to the arguments left
(`tyRead_of_check`, `tyRead_prefix` and `tyRead_pos` above gain its case; their sets unchanged). -/

/-- info: 'IxCC.Grounding.mkAppN_append_list' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Grounding.mkAppN_append_list

/-- info: 'IxCC.Grounding.substFn_nil_params' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.substFn_nil_params

/-- info: 'IxCC.Grounding.lamPeel_lamPeelMax' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.lamPeel_lamPeelMax

/-- info: 'IxCC.Grounding.lamPeelMax_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lamPeelMax_lt

/-- info: 'IxCC.Grounding.skipEnv_pushAll_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.skipEnv_pushAll_block

/-- info: 'IxCC.Grounding.denotesList_liftBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesList_liftBlock

/-- info: 'IxCC.Grounding.spineMem_append_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineMem_append_left

/-- info: 'IxCC.Grounding.gradedBy_mkAppN_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_mkAppN_swap

/-- info: 'IxCC.Grounding.gradedCtx_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedCtx_get

/-- info: 'IxCC.Grounding.graded_sites_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.graded_sites_ctx

/-- info: 'IxCC.Grounding.spineRead_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineRead_pos

/-- info: 'IxCC.Grounding.head_posG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.head_posG

/-- info: 'IxCC.Grounding.sitesOk_of_headRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sitesOk_of_headRegime

/-- info: 'IxCC.Grounding.rootSound_678AS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AS

/-- info: 'IxCC.Grounding.rootSound_678AG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AG

/-- info: 'IxCC.Grounding.rootSound_678AG_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AG_of_check

/-! **`rootSound_678AG` concludes exactly what `rootSound_678A` does, with no typing hypothesis and
no direct route at run-term sites**: the `example`s state `rootSound_678A`'s hypotheses (and its
Boolean form's) with `SitesOkRes` replaced by `GradedLaw` and `HeadRegime` (`headRegimeSB`, the
per-spine decision), the conclusion copied word for word. -/

section ConclusionsAG

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hG : GroundFacts p env κ lpsOf ann (· ∈ Sl)) (hC : CaseFactsRead p env κ (· ∈ Sl))
    (hNC : NoCanonA p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hI : InstClosed p Inst) (hU : InstUniform p env κ lpsOf Inst) (hroot : (root, []) ∈ Inst)
    (hH : HeadRegime p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AG hG hC hNC hLD hI hU hroot hH hR hA hrun hrb hRT hO φ ρ X hX

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheck p env κ lpsOf ann Sl = true) (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true) (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AG_of_check hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

end ConclusionsAG

/-! **`autoParam`/`optParam` binders in an `eqn` function's type: the check on the retyped reading** (`IxCCGrounding.SelRetype`, step Ap). -/

/-- info: 'IxCC.Grounding.selDom_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selDom_of_check

/-- info: 'IxCC.Grounding.selTele_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selTele_of_check

/-- info: 'IxCC.Grounding.selIdx_peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selIdx_peel

/-- info: 'IxCC.Grounding.selDom_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selDom_den

/-- info: 'IxCC.Grounding.selTele_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selTele_den

/-- info: 'IxCC.Grounding.selRetypeL_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selRetypeL_map

/-- info: 'IxCC.Grounding.selRetype_selEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selRetype_selEnv

/-- info: 'IxCC.Grounding.SelRetype1.name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.SelRetype1.name

/-- info: 'IxCC.Grounding.SelRetype1.levelParams' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.SelRetype1.levelParams

/-- info: 'IxCC.Grounding.SelRetype1.eq_of_not_defn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.SelRetype1.eq_of_not_defn

/-- info: 'IxCC.Grounding.find?_retype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.find?_retype

/-- info: 'IxCC.Grounding.find?_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.find?_back

/-- info: 'IxCC.Grounding.find?_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.find?_fwd

/-- info: 'IxCC.Grounding.find?_nondefn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.find?_nondefn

/-- info: 'IxCC.Grounding.findProj?_selRetype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.findProj?_selRetype

/-- info: 'IxCC.Grounding.mem_retype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mem_retype

/-- info: 'IxCC.Grounding.denotes_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotes_transfer

/-- info: 'IxCC.Grounding.denotes_selRetype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotes_selRetype

/-- info: 'IxCC.Grounding.denotes_selRetype'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotes_selRetype'

/-- info: 'IxCC.Grounding.fits_selRetype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_selRetype

/-- info: 'IxCC.Grounding.denotesList_selRetype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesList_selRetype

/-- info: 'IxCC.Grounding.model_selRetype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.model_selRetype

/-- info: 'IxCC.Grounding.rootSound_678AGp_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGp_of_check

/-- info: 'IxCC.Grounding.selEnv_unrepaired_refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selEnv_unrepaired_refuted

/-- info: 'IxCC.Grounding.selEnv_repaired_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.selEnv_repaired_ok

/-! **`rootSound_678AGp_of_check` concludes for the reading what `rootSound_678A` does**: every
check on `selEnv`, directly over `Ix.Kernel.Model`, the conclusion copied word for word. -/

section ConclusionsAGp

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheck p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AGp_of_check hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

end ConclusionsAGp

/-! ## Step C's closure-capture shape (`cloShapeB`, `cloSite?`; `TermCorrS.letClo`, `Runs.letClo`,
`RelV.clo`'s environment related at the members of the λ's domain, the walks' closure branch: the
landed theorems that changed keep the sets above) -/

/-- info: 'IxCC.Grounding.cloShapeB_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.cloShapeB_lam

/-- info: 'IxCC.Grounding.cloSite?_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.cloSite?_spec

/-! ## The witness shape (the minor-premise shape of a deep `let`: `UnderLams`, `lamPath`,
`witSite?`, `witDoms`, the conjunct `letWit`; `TermCorrS.letWit`, `Runs.letWit`, the walks' witness
branch: the landed theorems that changed keep the sets above) -/

/-- info: 'IxCC.Grounding.underLams_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.underLams_of_check

/-- info: 'IxCC.Grounding.witSite?_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.witSite?_spec

/-- info: 'IxCC.Grounding.witness_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.witness_of_check

/-- info: 'IxCC.Grounding.witDoms_of_termCorr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.witDoms_of_termCorr

/-- info: 'IxCC.Grounding.denotesIn_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesIn_under

/-- info: 'IxCC.Grounding.ctxExt_of_wits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ctxExt_of_wits

/-- info: 'IxCC.Grounding.relEnv_liftN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relEnv_liftN

/-- info: 'IxCC.Grounding.gradedBy_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_under

/-- info: 'IxCC.Grounding.gradedCtx_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedCtx_under

/-! ## The word case (step W): the model fact `wordAccel_of_eqns`, the canonical tower `tower_canon`,
F6w's meaning `wordFires_of_facts`, the word check `wordB` (`wordFacts_of_check`), the word family's
root theorem `rootSound_678AGpW_of_check`, and the word-generic and `CheckSans` versions beside the
landed statements (which keep their text and the sets above) -/

/-- info: 'IxCC.Grounding.den_le_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_le_const

/-- info: 'IxCC.Grounding.natLe_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natLe_pt

/-- info: 'IxCC.Grounding.natLe_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natLe_mem

/-- info: 'IxCC.Grounding.pt_mem_natLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pt_mem_natLe

/-- info: 'IxCC.Grounding.spineMem_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spineMem_cons

/-- info: 'IxCC.Grounding.fits_of_spineMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_of_spineMem

/-- info: 'IxCC.Grounding.shiftRight_eval2' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.shiftRight_eval2

/-- info: 'IxCC.Grounding.eval2_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval2_arith

/-- info: 'IxCC.Grounding.arity_arith' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.arity_arith

/-- info: 'IxCC.Grounding.form_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.form_den

/-- info: 'IxCC.Grounding.spec_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec_val

/-- info: 'IxCC.Grounding.spec_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec_ok

/-- info: 'IxCC.Grounding.BridgeStored.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.BridgeStored.den

/-- info: 'IxCC.Grounding.den_modK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.den_modK

/-- info: 'IxCC.Grounding.ofNat_tow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ofNat_tow

/-- info: 'IxCC.Grounding.towV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.towV_eq

/-- info: 'IxCC.Grounding.gradedBy_forallE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_forallE

/-- info: 'IxCC.Grounding.gradedBy_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.gradedBy_app

/-- info: 'IxCC.Grounding.never_regime' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.never_regime

/-- info: 'IxCC.Grounding.fits_of_graded_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_of_graded_head

/-- info: 'IxCC.Grounding.tow_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tow_fits

/-- info: 'IxCC.Grounding.cval0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.cval0_eq

/-- info: 'IxCC.Grounding.fits_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fits_move

/-- info: 'IxCC.Grounding.field_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.field_mem

/-- info: 'IxCC.Grounding.arg_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arg_nat

/-- info: 'IxCC.Grounding.ltProp_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.ltProp_pt

/-- info: 'IxCC.Grounding.fin_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fin_level

/-- info: 'IxCC.Grounding.tower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tower_eq

/-- info: 'IxCC.Grounding.asWord?_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.asWord?_some

/-- info: 'IxCC.Grounding.tower_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tower_canon

/-- info: 'IxCC.Grounding.relV_mkWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_mkWord

/-- info: 'IxCC.Grounding.eval_word_width' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_word_width

/-- info: 'IxCC.Grounding.eval_nat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_nat

/-- info: 'IxCC.Grounding.eval_unary' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_unary

/-- info: 'IxCC.Grounding.arity_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.arity_cases

/-- info: 'IxCC.Grounding.KeyStored.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.KeyStored.den

/-- info: 'IxCC.Grounding.thm_inst1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.thm_inst1

/-- info: 'IxCC.Grounding.thm_inst2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.thm_inst2

/-- info: 'IxCC.Grounding.wordAccel_of_eqns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordAccel_of_eqns

/-- info: 'IxCC.Grounding.wordValue_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordValue_ok

/-- info: 'IxCC.Grounding.wordFires_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordFires_of_facts

/-- info: 'IxCC.Grounding.keyStored_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.keyStored_of

/-- info: 'IxCC.Grounding.natLe_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natLe_of

/-- info: 'IxCC.Grounding.bridge_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bridge_of

/-- info: 'IxCC.Grounding.fam_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fam_of

/-- info: 'IxCC.Grounding.projEntry_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projEntry_of

/-- info: 'IxCC.Grounding.closedTy_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.closedTy_of

/-- info: 'IxCC.Grounding.lt4_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.lt4_of

/-- info: 'IxCC.Grounding.tower_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.tower_of

/-- info: 'IxCC.Grounding.towPins_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.towPins_of

/-- info: 'IxCC.Grounding.towIn_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.towIn_of

/-- info: 'IxCC.Grounding.width_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.width_of

/-- info: 'IxCC.Grounding.head_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.head_of

/-- info: 'IxCC.Grounding.stmt_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.stmt_of

/-- info: 'IxCC.Grounding.widthTable_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.widthTable_lookup

/-- info: 'IxCC.Grounding.wordFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordFacts_of_check

/-- info: 'IxCC.Grounding.sans_of_checkW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sans_of_checkW

/-- info: 'IxCC.Grounding.word_of_checkW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.word_of_checkW

/-- info: 'IxCC.Grounding.groundFactsW_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsW_of_check

/-- info: 'IxCC.Grounding.rootSound_678ASW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678ASW

/-- info: 'IxCC.Grounding.rootSound_678AGW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGW

/-- info: 'IxCC.Grounding.rootSound_678AGW_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGW_of_check

/-- info: 'IxCC.Grounding.rootSound_678AGpW_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpW_of_check

/-- info: 'IxCC.Grounding.FaithWith.monoW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.FaithWith.monoW

/-- info: 'IxCC.Grounding.GroundFactsWith.monoW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.GroundFactsWith.monoW

/-- info: 'IxCC.Grounding.wordFires_of_noWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordFires_of_noWord

/-- info: 'IxCC.Grounding.fundHyps_of_instW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHyps_of_instW

/-- info: 'IxCC.Grounding.runs_of_sitesInW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sitesInW

/-- info: 'IxCC.Grounding.caseFires_of_agreeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_agreeW

/-- info: 'IxCC.Grounding.caseFires_of_instW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_instW

/-- info: 'IxCC.Grounding.enum_argW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.enum_argW

/-- info: 'IxCC.Grounding.rootSound_coreW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_coreW

/-- info: 'IxCC.Grounding.groundFactsW_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsW_of_sans

/-- info: 'IxCC.Grounding.sans_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sans_of_check

/-- info: 'IxCC.Grounding.caseFactsRead_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFactsRead_of_sans

/-- info: 'IxCC.Grounding.runPair_mem_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runPair_mem_of_sans

/-- info: 'IxCC.Grounding.headRegimeS_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeS_of_sans

/-! **`rootSound_678AGpW_of_check` has `rootSound_678AGp_of_check`'s statement with `groundCheckW`
for `groundCheck`**: the same laws, the same other hypotheses, the conclusion word for word. -/

section ConclusionsAGpW

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckW p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AGpW_of_check hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

/-- The word family's check gives every conjunct of the check but `noWord` (`sans_of_checkW`): the
conjuncts the landed families read, read unchanged. -/
example {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} (h : groundCheckW p env κ lpsOf ann Sl = true) :
    CheckSans p env κ lpsOf ann Sl :=
  sans_of_checkW h

end ConclusionsAGpW

/-! ## Step Pc: `PUnit.casesOn` at its ordinary instances. The generic versions beside the landed
statements (the sort clause, the `case` kinds and the fundamental lemma's per-instance kind as
parameters; the landed statements keep their text and the sets above), the Pc family's check
`groundCheckWP`, the instance condition `pcInstB`, and the root theorem
`rootSound_678AGpWP_of_check` -/

/-- info: 'IxCC.Grounding.caseWFWith_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseWFWith_of_check

/-- info: 'IxCC.Grounding.caseStoredWith_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseStoredWith_of_check

/-- info: 'IxCC.Grounding.sansK_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sansK_of_sans

/-- info: 'IxCC.Grounding.caseRecK_of_sans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseRecK_of_sans

/-- info: 'IxCC.Grounding.groundFactsWK_of_sansK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsWK_of_sansK

/-- info: 'IxCC.Grounding.runPair_mem_of_sansK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runPair_mem_of_sansK

/-- info: 'IxCC.Grounding.headRegimeS_of_sansK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeS_of_sansK

/-- info: 'IxCC.Grounding.FundHyps.toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.FundHyps.toK

/-- info: 'IxCC.Grounding.head_teleK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.head_teleK

/-- info: 'IxCC.Grounding.fire_noParamsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_noParamsK

/-- info: 'IxCC.Grounding.fire_stepK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_stepK

/-- info: 'IxCC.Grounding.apply_stepK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.apply_stepK

/-- info: 'IxCC.Grounding.evalConst_stepK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.evalConst_stepK

/-- info: 'IxCC.Grounding.eval_stepK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_stepK

/-- info: 'IxCC.Grounding.allPK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK

/-- info: 'IxCC.Grounding.fundamental_constK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundamental_constK

/-- info: 'IxCC.Grounding.fundamental_termK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundamental_termK

/-- info: 'IxCC.Grounding.caseIotaGWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseIotaGWith

/-- info: 'IxCC.Grounding.caseFires_of_agreeWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_agreeWK

/-- info: 'IxCC.Grounding.runs_of_sitesInWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sitesInWK

/-- info: 'IxCC.Grounding.enum_argWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.enum_argWK

/-- info: 'IxCC.Grounding.rootSound_coreWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_coreWK

/-- info: 'IxCC.Grounding.FaithWithK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.FaithWithK.mono

/-- info: 'IxCC.Grounding.FaithWithK.monoW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.FaithWithK.monoW

/-- info: 'IxCC.Grounding.FaithWithK.monoK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.FaithWithK.monoK

/-- info: 'IxCC.Grounding.CaseStoredWith.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.CaseStoredWith.mono

/-- info: 'IxCC.Grounding.mem_checkPartsWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mem_checkPartsWP

/-- info: 'IxCC.Grounding.sansK_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sansK_of_checkWP

/-- info: 'IxCC.Grounding.word_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.word_of_checkWP

/-- info: 'IxCC.Grounding.caseRecP_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseRecP_of_checkWP

/-- info: 'IxCC.Grounding.caseShapeP_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseShapeP_of_checkWP

/-- info: 'IxCC.Grounding.srcs_nil_of_punit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.srcs_nil_of_punit

/-- info: 'IxCC.Grounding.caseRecK_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseRecK_of_checkWP

/-- info: 'IxCC.Grounding.caseFactsReadP_of_checkWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFactsReadP_of_checkWP

/-- info: 'IxCC.Grounding.groundFactsWP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsWP_of_check

/-- info: 'IxCC.Grounding.pcInst_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pcInst_of_check

/-- info: 'IxCC.Grounding.caseFires_of_instWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseFires_of_instWP

/-- info: 'IxCC.Grounding.fundHypsK_of_instWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHypsK_of_instWP

/-- info: 'IxCC.Grounding.rootSound_678ASWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678ASWP

/-- info: 'IxCC.Grounding.rootSound_678AGWP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGWP

/-- info: 'IxCC.Grounding.rootSound_678AGWP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGWP_of_check

/-- info: 'IxCC.Grounding.rootSound_678AGpWP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpWP_of_check

/-! **`rootSound_678AGpWP_of_check` has `rootSound_678AGpW_of_check`'s statement with `groundCheckWP`
for `groundCheckW` and one more hypothesis, `pcInstB p Inst = true`**: the same laws, the same other
hypotheses, the conclusion word for word. And the landed names read as the generic definitions at
the landed clauses. -/

section ConclusionsAGpWP

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hpc : pcInstB p Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AGpWP_of_check hchk hnc hld hinst hpc hhr hR hA hrun hrb hRT hO φ ρ X hX

/-- `CaseStored` and `CaseWF` are the generic structures at the sort clause `NeverProp`. -/
example {env : KEnv} {kc kr : KKey} {sh : CaseShape} :
    CaseStored env kc kr sh = CaseStoredWith (fun env D => NeverProp env D) env kc kr sh := rfl

example {env : KEnv} {sh : CaseShape} :
    CaseWF env sh = CaseWFWith (fun env D => NeverProp env D) env sh := rfl

/-- `FaithWith` and `GroundFactsWith` are the generic structures at the kinds `ordinary` or
`empty`. -/
example {R W : Prop} {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} :
    FaithWith R W p env κ lpsOf S = FaithWithK R W
      (fun r => p.table.recKindOf r = some .ordinary ∨ p.table.recKindOf r = some .empty)
      p env κ lpsOf S := rfl

example {R W : Prop} {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop} :
    GroundFactsWith R W p env κ lpsOf ann S = GroundFactsWithK R W
      (fun r => p.table.recKindOf r = some .ordinary ∨ p.table.recKindOf r = some .empty)
      p env κ lpsOf ann S := rfl

/-- `caseStoredB` is the generic decider at `neverPropB`. -/
example {env : KEnv} {kc kr : KKey} {sh : CaseShape} :
    caseStoredB env kc kr sh = caseStoredWithB (fun env D => neverPropB env D) env kc kr sh := rfl

/-- The Pc family's check gives every conjunct of the check but `noWord`, `caseRec` and
`caseShape` (`sansK_of_checkWP`): the conjuncts the landed families read, read unchanged. -/
example {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} (h : groundCheckWP p env κ lpsOf ann Sl = true) :
    CheckSansK p env κ lpsOf ann Sl :=
  sansK_of_checkWP h

end ConclusionsAGpWP

/-! ## Wave 3 Layer-3 Widening: Limb Word Ops, `Pc-Prop`, `Lit.str`, and `BigNat` / `ArraySpec` -/

/-! ### `WordAccel` limb-op widening & `CheckSansKS` factorization -/

/-- info: 'IxCC.Grounding.arity_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.arity_cases

/-- info: 'IxCC.Grounding.spec_arity' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec_arity

/-- info: 'IxCC.Grounding.sansKS_of_sansK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sansKS_of_sansK

/-- info: 'IxCC.Grounding.groundFactsWKS_of_sansKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsWKS_of_sansKS

/-- info: 'IxCC.Grounding.runPair_mem_of_sansKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runPair_mem_of_sansKS

/-- info: 'IxCC.Grounding.headRegimeS_of_sansKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.headRegimeS_of_sansKS

/-! ### `LimbWord`: `Ix.Kernel.Model` adequacy for all 5 `IxCC.BigNat.LimbOps` word equations -/

/-- info: 'IxCC.Grounding.bool_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bool_den

/-- info: 'IxCC.Grounding.boolLit_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolLit_den

/-- info: 'IxCC.Grounding.boolLit_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolLit_mem

/-- info: 'IxCC.Grounding.natCmp_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natCmp_accel

/-- info: 'IxCC.Grounding.natArith_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natArith_accel

/-- info: 'IxCC.Grounding.boolToNat_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolToNat_accel

/-- info: 'IxCC.Grounding.condNat_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.condNat_accel

/-- info: 'IxCC.Grounding.log2_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.log2_mem

/-- info: 'IxCC.Grounding.log2_accel_of_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.log2_accel_of_eqn

/-- info: 'IxCC.Grounding.clz64_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.clz64_accel

/-- info: 'IxCC.Grounding.clz64_accel_bignat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.clz64_accel_bignat

/-- info: 'IxCC.Grounding.mulWide64_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mulWide64_accel

/-- info: 'IxCC.Grounding.mulWide64_accel_bignat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mulWide64_accel_bignat

/-- info: 'IxCC.Grounding.divWide64_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.divWide64_accel

/-- info: 'IxCC.Grounding.divWide64_accel_bignat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.divWide64_accel_bignat

/-- info: 'IxCC.Grounding.addCarry64_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.addCarry64_accel

/-- info: 'IxCC.Grounding.addCarry64_accel_bignat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.addCarry64_accel_bignat

/-- info: 'IxCC.Grounding.subBorrow64_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.subBorrow64_accel

/-- info: 'IxCC.Grounding.subBorrow64_accel_bignat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.subBorrow64_accel_bignat

/-- info: 'IxCC.Grounding.proj_prod_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.proj_prod_fst

/-- info: 'IxCC.Grounding.proj_prod_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.proj_prod_snd

/-- info: 'IxCC.Grounding.boolBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolBasis_of_check

/-- info: 'IxCC.Grounding.boolToNat_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolToNat_of_check

/-- info: 'IxCC.Grounding.condNat_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.condNat_of_check

/-- info: 'IxCC.Grounding.log2Stored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.log2Stored_of_check

/-- info: 'IxCC.Grounding.prodBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.prodBasis_of_check

/-- info: 'IxCC.Grounding.limbStmt_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbStmt_of_check

/-! ### `PcProp`: `PUnit.casesOn` at `Prop` (`Step Pc-Prop`, discharging `pcInstB`) -/

/-- info: 'IxCC.Grounding.groundCheckWP_of_WPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundCheckWP_of_WPP

/-- info: 'IxCC.Grounding.punitSort_of_checkWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.punitSort_of_checkWPP

/-- info: 'IxCC.Grounding.punitPropFacts_of_checkWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.punitPropFacts_of_checkWPP

/-- info: 'IxCC.Grounding.pwNamed_holds_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.pwNamed_holds_zero

/-- info: 'IxCC.Grounding.major_dom_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.major_dom_with

/-- info: 'IxCC.Grounding.caseSubFires_of_punit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseSubFires_of_punit

/-- info: 'IxCC.Grounding.caseSubFires_of_instWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.caseSubFires_of_instWPP

/-- info: 'IxCC.Grounding.fundHypsK_of_instWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHypsK_of_instWPP

/-- info: 'IxCC.Grounding.rootSound_678ASWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678ASWPP

/-- info: 'IxCC.Grounding.rootSound_678AGWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGWPP

/-- info: 'IxCC.Grounding.rootSound_678AGWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGWPP_of_check

/-- info: 'IxCC.Grounding.rootSound_678AGpWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpWPP_of_check

/-! ### `StrLit`: `Lit.str` denotation, UTF-8 readback, and `FoTyStr` root soundness -/

/-- info: 'IxCC.Grounding.strBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strBasis_of_check

/-- info: 'IxCC.Grounding.strLitToConstructor_eq_strListE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strLitToConstructor_eq_strListE

/-- info: 'IxCC.Grounding.char_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.char_den

/-- info: 'IxCC.Grounding.strList_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strList_den

/-- info: 'IxCC.Grounding.str_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.str_den

/-- info: 'IxCC.Grounding.char_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.char_mem

/-- info: 'IxCC.Grounding.strList_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strList_mem

/-- info: 'IxCC.Grounding.str_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.str_mem

/-- info: 'IxCC.Grounding.strSet_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strSet_indep

/-- info: 'IxCC.Grounding.relV_str_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_str_eq

/-- info: 'IxCC.Grounding.relV_str_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_str_intro

/-- info: 'IxCC.Grounding.str_toUTF8_toList_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.str_toUTF8_toList_inj

/-- info: 'IxCC.Grounding.readback_str' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.readback_str

/-- info: 'IxCC.Grounding.termCorrS_of_corrStrSB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.termCorrS_of_corrStrSB

/-- info: 'IxCC.Grounding.sansKS_of_checkStrWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.sansKS_of_checkStrWPP

/-- info: 'IxCC.Grounding.punitPropFacts_of_checkStrWPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.punitPropFacts_of_checkStrWPP

/-- info: 'IxCC.Grounding.groundFactsStrWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.groundFactsStrWPP_of_check

/-- info: 'IxCC.Grounding.rootSound_str_coreWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_str_coreWK

/-- info: 'IxCC.Grounding.rootSound_678AGStrWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGStrWPP_of_check

/-- info: 'IxCC.Grounding.rootSound_678AGpStrWPP_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpStrWPP_of_check

/-! ### `BigNatBridge`: `ArraySpec` / `Array` η-extensionality, `litSet_inj`, and Layer-1 × Layer-3 `BigNat` adequacy -/

/-- info: 'IxCC.Grounding.falseBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.falseBasis_of_check

/-- info: 'IxCC.Grounding.boolTrueNeFalse_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolTrueNeFalse_of_check

/-- info: 'IxCC.Grounding.natBeqStored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natBeqStored_of_check

/-- info: 'IxCC.Grounding.bool_true_ne_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bool_true_ne_false

/-- info: 'IxCC.Grounding.boolSet_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.boolSet_inj

/-- info: 'IxCC.Grounding.litSet_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.litSet_inj

/-- info: 'IxCC.Grounding.natPrimBin_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natPrimBin_accel

/-- info: 'IxCC.Grounding.natPow_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natPow_accel

/-- info: 'IxCC.Grounding.natPred_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natPred_accel

/-- info: 'IxCC.Grounding.natPrimCmp_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.natPrimCmp_accel

/-- info: 'IxCC.Grounding.arrayBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayBasis_of_check

/-- info: 'IxCC.Grounding.listSet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listSet_mem

/-- info: 'IxCC.Grounding.arraySet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arraySet_mem

/-- info: 'IxCC.Grounding.toList_eq_projVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.toList_eq_projVal

/-- info: 'IxCC.Grounding.toList_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.toList_mk

/-- info: 'IxCC.Grounding.toList_arraySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.toList_arraySet

/-- info: 'IxCC.Grounding.array_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.array_eta

/-- info: 'IxCC.Grounding.array_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.array_ext

/-- info: 'IxCC.Grounding.arraySet_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arraySet_inj

/-- info: 'IxCC.Grounding.listLength_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listLength_accel

/-- info: 'IxCC.Grounding.listConcat_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listConcat_accel

/-- info: 'IxCC.Grounding.listDropLast_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listDropLast_accel

/-- info: 'IxCC.Grounding.listSet_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listSet_accel

/-- info: 'IxCC.Grounding.listGetD_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listGetD_accel

/-- info: 'IxCC.Grounding.arrayEmpty_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayEmpty_accel

/-- info: 'IxCC.Grounding.arraySize_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arraySize_accel

/-- info: 'IxCC.Grounding.arrayPush_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayPush_accel

/-- info: 'IxCC.Grounding.arrayPop_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayPop_accel

/-- info: 'IxCC.Grounding.arraySetIfInBounds_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arraySetIfInBounds_accel

/-- info: 'IxCC.Grounding.arrayGetD_accel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayGetD_accel

/-- info: 'IxCC.Grounding.arraySet_of_toList_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arraySet_of_toList_eqn

/-- info: 'IxCC.Grounding.towV_mem_of_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.towV_mem_of_ofNat

/-- info: 'IxCC.Grounding.limbElems_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbElems_mem

/-- info: 'IxCC.Grounding.limbArraySet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbArraySet_mem

/-- info: 'IxCC.Grounding.toNatPrefix_limbArraySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.toNatPrefix_limbArraySet

/-- info: 'IxCC.Grounding.toNat_limbArraySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.toNat_limbArraySet

/-- info: 'IxCC.Grounding.bigNatBinThm_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNatBinThm_of_check

/-- info: 'IxCC.Grounding.bigNatBinThm_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNatBinThm_eval

/-- info: 'IxCC.Grounding.bigNat_binop_layer3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_binop_layer3_sound

/-- info: 'IxCC.Grounding.bigNatBinWFThm_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNatBinWFThm_of_check

/-- info: 'IxCC.Grounding.bigNat_binop_layer3_wf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_binop_layer3_wf_sound

/-- info: 'IxCC.Grounding.bigNatCmpThm_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNatCmpThm_of_check

/-- info: 'IxCC.Grounding.bigNat_cmp_layer3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_cmp_layer3_sound

/-- info: 'IxCC.Grounding.bigNat_unop_layer3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_unop_layer3_sound

/-! **`rootSound_678AGpWPP_of_check` discharges `pcInstB`**, and
**`rootSound_678AGpStrWPP_of_check` widens root soundness to `Lit.str` + `Pc-Prop` + words**,
with the same kernel model laws and zero extra axioms. -/

section ConclusionsW3

open IxCC.Grounding Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Src (Value CId Program Levels)

variable {V : Type} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- `rootSound_678AGpWPP_of_check` has no `pcInstB` hypothesis: `PUnit.casesOn` at `Prop`
(`Step Pc-Prop`) is discharged directly via `M.mem` + `mem_univ_zero` + `M.iota`. -/
example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AGpWPP_of_check hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

/-- `rootSound_678AGpStrWPP_of_check` covers words, `PUnit.casesOn` at `Prop`, and `Lit.str`
inputs/outputs/literals directly over `Ix.Kernel.Model`. -/
example {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyStr} {res : FoTyStr} {Inst : List (CId × Levels)}
    (hchk : groundCheckStrWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res)
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hA : FoArgsStr p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTagStr p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObsStr p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678AGpStrWPP_of_check hchk hnc hld hsb hinst hhr hR hA hrun hrb hRT hO φ ρ X hX

end ConclusionsW3

/-! ## Phase 2.2 Tier-2 `guess f c θ [θc]` verification, zero-TCB grounding, and `SrcG` (`S2`) -/

/-- info: 'IxCC.Src.Table.Guess.checkDoesNotReach_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.Guess.checkDoesNotReach_sound

/-- info: 'IxCC.Src.Table.Guess.checkGuess_ok_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.Guess.checkGuess_ok_props

/-- info: 'IxCC.Src.Table.Guess.validateGuess_ok_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.Guess.validateGuess_ok_props

/-- info: 'IxCC.Src.Table.Guess.validateGuess_with_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.Guess.validateGuess_with_table

/-- info: 'IxCC.Src.Table.validate_guess_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.validate_guess_ok

/-- info: 'IxCC.Src.runG_iff_src_of_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.runG_iff_src_of_empty

/-- info: 'IxCC.Src.evalG_iff_eval_of_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.evalG_iff_eval_of_empty

/-- info: 'IxCC.Grounding.Guess.guessBoolBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guessBoolBasis_of_check

/-- info: 'IxCC.Grounding.Guess.guessShape_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guessShape_of_check

/-- info: 'IxCC.Grounding.Guess.guessCompShape_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guessCompShape_of_check

/-- info: 'IxCC.Grounding.Guess.guess_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guess_sound

/-- info: 'IxCC.Grounding.Guess.guess_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guess_complete

/-- info: 'IxCC.Grounding.Guess.guess_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.guess_iff

/-- info: 'IxCC.Grounding.Guess.checkGuess_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.checkGuess_ground

/-- info: 'IxCC.Grounding.Guess.runG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.runG_sound

/-- info: 'IxCC.Grounding.Guess.runG_guess_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.runG_guess_eq

/-- info: 'IxCC.Grounding.Guess.runG_sound_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.runG_sound_of_cert

/-- info: 'IxCC.Grounding.Guess.runG_sound_of_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.runG_sound_of_validate

/-- info: 'IxCC.Grounding.Guess.evalG_guess_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.Guess.evalG_guess_eq

/-! ## BigNat Layer-3 `Array` (F6a) & `LimbOps` (F6l) firing (`ArrayFire`, `LimbFire`, `BigNatRoot`) -/

/-- info: 'IxCC.Grounding.limbFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbFacts_of_check

/-- info: 'IxCC.Grounding.divWide64_pf_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.divWide64_pf_pt

/-- info: 'IxCC.Grounding.relV_mkProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_mkProd

/-- info: 'IxCC.Grounding.limbFires_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbFires_of_facts

/-- info: 'IxCC.Grounding.arrayFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayFacts_of_check

/-- info: 'IxCC.Grounding.list_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.list_canon

/-- info: 'IxCC.Grounding.array_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.array_canon

/-- info: 'IxCC.Grounding.listOpsModel_of_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.listOpsModel_of_stored

/-- info: 'IxCC.Grounding.relV_mkArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_mkArray

/-- info: 'IxCC.Grounding.arrayFires_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayFires_of_facts

/-- info: 'IxCC.Grounding.allPK_of_checkBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_checkBigNat

/-- info: 'IxCC.Grounding.rootSound_678AGBigNat_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGBigNat_of_check

/-- info: 'IxCC.Grounding.rootSound_678AGpBigNat_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpBigNat_of_check

/-- info: 'IxCC.Grounding.relV_mkLimbArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_mkLimbArray

/-- info: 'IxCC.Grounding.limbArraySet_of_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.limbArraySet_of_relV

/-- info: 'IxCC.Grounding.bigNat_binop_src_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_binop_src_sound

/-- info: 'IxCC.Grounding.bigNat_cmp_src_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.bigNat_cmp_src_sound

/-! ## Theorem-free array entries never fire in the grounding (array-entry review + E1)

`Array.mk` has no stored-equation reading (`arrayStmtOk_mk_false`): in `arrayB`, `Array.mk` is
admitted only as the `Array` structure's constructor key (`ArrayMkOk`), whose meaning is the
constructor's own reading. `Array.getInternal` has a stored-equation reading (IxMP lane R, E1), and
every admitted array entry other than `Array.mk` must name a stored theorem (`arrayStmtOk_thm`) and
can never be theorem-free (`arrayStmtOk_self`, `arrayEntryB_theoremFree`). -/

example : ∀ {env ak lo kc kThm},
    ¬ IxCC.Grounding.arrayStmtOk env ak lo kc kThm IxCC.Src.ArrayOp.mk :=
  IxCC.Grounding.arrayStmtOk_mk_false

/-- info: 'IxCC.Grounding.arrayStmtOk_mk_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayStmtOk_mk_false

/-- info: 'IxCC.Grounding.arrayStmtOk_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayStmtOk_thm

/-- info: 'IxCC.Grounding.arrayStmtOk_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayStmtOk_self

/-- info: 'IxCC.Grounding.arrayEntryB_theoremFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayEntryB_theoremFree

/-! IxMP lane R, E2: the ternary carry components in the word clause (`IxCCGrounding.WordTernary`,
`WordStmt3`, `wordStmt3B`). -/

/-- info: 'IxCC.Grounding.spec_arity_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec_arity_three

/-- info: 'IxCC.Grounding.form_den3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.form_den3

/-- info: 'IxCC.Grounding.div_of_lt_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.div_of_lt_two

/-- info: 'IxCC.Grounding.mod_of_lt_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.mod_of_lt_two

/-- info: 'IxCC.Grounding.cin_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.cin_eq

/-- info: 'IxCC.Grounding.spec3_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.spec3_val

/-- info: 'IxCC.Grounding.spec3_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec3_ok

/-- info: 'IxCC.Grounding.spec3_arity' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec3_arity

/-- info: 'IxCC.Grounding.resultWidth_of_arity3' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.resultWidth_of_arity3

/-- info: 'IxCC.Grounding.eval3_word_of_stmt3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval3_word_of_stmt3

/-- info: 'IxCC.Grounding.thm_inst3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.thm_inst3

/-- info: 'IxCC.Grounding.wordAccel3_of_eqns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordAccel3_of_eqns

/-- info: 'IxCC.Grounding.wordFires_of_factsOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordFires_of_factsOnly

/-- info: 'IxCC.Grounding.stmt3_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.stmt3_of

/-- info: 'IxCC.Grounding.stmts_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.stmts_of

/-- info: 'IxCC.Grounding.wordFactsOnly_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.wordFactsOnly_of_check

/-! IxMP lane R, E1: `getInternal` and `Array.mk` in the array clause (`ArrayFire`). -/

/-- info: 'IxCC.Grounding.relVs_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relVs_getElem?

/-- info: 'IxCC.Grounding.arrayMkOk_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayMkOk_of_check

/-! IxMP lane R, task 3: the `proj` conjunct relaxed to structures whose every field is a proof
(`Check.projPropB`, `projGB`; `ProjGuard`). -/

/-- info: 'IxCC.Grounding.eval_eq_zero_of_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_eq_zero_of_always

/-- info: 'IxCC.Grounding.projVal_ctor_of_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projVal_ctor_of_guard

/-- info: 'IxCC.Grounding.proj_conG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.proj_conG

/-- info: 'IxCC.Grounding.projG_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projG_of

/-- info: 'IxCC.Grounding.projSortG_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.projSortG_of

/-! IxMP lane R, class 1: recursors of recursive inductives without parameters (`RecSelfFacts`,
`RecOrdinary.fire_ordinaryGK`, `fire_noParamsRecK`, `Check.recShapeNoParamsRec_of`). -/

/-- info: 'IxCC.Grounding.recClassB_noParamsRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recClassB_noParamsRec

/-- info: 'IxCC.Grounding.recCtorsNoLevels_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recCtorsNoLevels_of_check

/-- info: 'IxCC.Grounding.fire_ordinaryGK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_ordinaryGK

/-- info: 'IxCC.Grounding.fire_noParamsRecK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_noParamsRecK

/-- info: 'IxCC.Grounding.recShapeNoParamsRec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.recShapeNoParamsRec_of

/-! Trap-free arrays: the in-range statement of `Array.getInternal` (`ArrayLt`). -/

/-- info: 'IxCC.Grounding.arrayLtStmtOk_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayLtStmtOk_of_check

/-- info: 'IxCC.Grounding.getInternal_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.getInternal_lt

/-- info: 'IxCC.Grounding.arrayNoTrap_of_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayNoTrap_of_facts

/-! Trap-free empty eliminators: F4 is unreachable from fitting arguments (`EmptyRec`). -/

/-- info: 'IxCC.Grounding.emptyShapeAt_unfit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.emptyShapeAt_unfit

/-- info: 'IxCC.Grounding.emptyRec_unfit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.emptyRec_unfit

/-- info: 'IxCC.Grounding.emptyCases_unfit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.emptyCases_unfit

/-- info: 'IxCC.Grounding.fire_noParamsNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_noParamsNT

/-- info: 'IxCC.Grounding.fire_ordinaryGNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_ordinaryGNT

/-- info: 'IxCC.Grounding.fire_stepNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fire_stepNT

/-- info: 'IxCC.Grounding.eval_stepNT_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_stepNT_of

/-- info: 'IxCC.Grounding.noTrapK_of_lets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noTrapK_of_lets

/-- info: 'IxCC.Grounding.RunsS.lax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.RunsS.lax

/-- info: 'IxCC.Grounding.RelVS.lax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.RelVS.lax

/-- info: 'IxCC.Grounding.runs_of_corrS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_corrS

/-- info: 'IxCC.Grounding.eval_inert_ne_trap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_inert_ne_trap

/-- info: 'IxCC.Grounding.eval_stepNTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.eval_stepNTS

/-- info: 'IxCC.Grounding.noTrapK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noTrapK

/-- info: 'IxCC.Grounding.noTrap_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noTrap_term

/-- info: 'IxCC.Grounding.noTrap_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.noTrap_const

/-- info: 'IxCC.Grounding.strictLets_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strictLets_of_check

/-- info: 'IxCC.Grounding.strictLetsL_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strictLetsL_of_check

/-- info: 'IxCC.Grounding.strictLetsOk_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.strictLetsOk_of_check

/-- info: 'IxCC.Grounding.runs_of_sitesS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sitesS

/-- info: 'IxCC.Grounding.trapOrigins_of_checkArrL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.trapOrigins_of_checkArrL

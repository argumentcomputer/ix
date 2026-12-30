import IxCCAiur.StreamElimRewriteCore
import IxCCAiur.StreamElimRewriteEnv
import IxCCAiur.StreamElimRewriteArms
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon isPlainExpr isPlainList isPlainArms
   isPlainExpr_qualifyExprF vE litE letE matchE callE funName ctorNameOf)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_binary_inv
   evalExprN_call_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_construct_inv)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName scanFeatures dataIsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields firValCtorDepth firValCtorDepthList isUnboundFnName BigLoweredWorld)
open IxCC.AiurBackend.BigNatChainBridge
  (aiurValInlineDepth aiurValListInlineDepth romMaxInlineDepth romValDepthBound
   aiurValInlineDepth_le_romMaxInlineDepth)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel DataByteListDesc IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList
   consArmBinds)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.BoundLink (DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.CodecBytesBoundSound
  (StreamInBridge DataByteListLayout FirByteListVal
   BigSlotBridge BigBoundSoundRelativeBelow)


open private lookup_mem_se from IxCCAiur.StreamElimTransport
open private exprHintsFieldOnly_firstConsArm isZbsName_zbsRestVar_se zbsHasVar_ne_zbsByteVar_se zbsHasVar_ne_zbsRestVar_se zbsByteVar_ne_zbsRestVar_se exprSafeForByteListElim_plain_se lookup_dropBoundLoadMap_se consAbsEnvPrefix_se consOptLocals_se consOptHeap_se evalExprN_let_tuple3_inv_se evalExprN_call1_inv_se evalExprN_assertEq_inv_se StreamBridgeElig_se RewriteExprIH_se from IxCCAiur.StreamElimRewriteCore
open private StreamEnvRel2.bind_zbs3 StreamEnvRel2.add_stepped StreamEnvRel2.extend_cons from IxCCAiur.StreamElimRewriteEnv
open private firstConsArm_selectArm_se firstConsArm_safe_ty_se armsMatchByteList_scrutTy_se varOnlyLoadedIn_firstConsArm_se wrapConsPat_backward_se from IxCCAiur.StreamElimRewriteArms

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_rewriteByteList_matchValue_noneNil_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    (hEligFacts : StreamBridgeElig_se prog d)
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {scrut : Expr} {arms : List (Pat × Expr)}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.matchValue scrut arms : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.matchValue scrut arms) = true)
    (hHints : exprHintsFieldOnly extSet (.matchValue scrut arms) = true)
    (hTy : inferAbsTy? prog d env (.matchValue scrut arms) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.matchValue scrut arms) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms)).1) hOpt vOpt hOpt')
    (hBLArms : armsMatchByteList d arms = true)
    (hNil : firstNilArm d arms = none) :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.matchValue scrut arms)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  obtain ⟨hNoColD, hNeCtor, hEnAnyD, hEnSomeD, hNilF, hConsF, hEnumsAll', hFnsAll'⟩ := hEligFacts
  simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
  obtain ⟨⟨hScrutSafe, hArmsCond⟩, hArmsSafe⟩ := hSafe
  simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
  obtain ⟨hScrutHints, hArmsHints⟩ := hHints
  simp only [inferAbsTy?] at hTy
  cases htScrut : inferAbsTy? prog d env scrut with
  | none => rw [htScrut] at hTy; simp at hTy
  | some tScrut =>
    rw [htScrut] at hTy; dsimp only at hTy
    have hszScrut : sizeOf scrut < sz := by simp at hsz; omega
    have hLMscrut : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v scrut = true := by
      intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
    have hLMarms : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v arms = true := by
      intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
    simp only [hBLArms, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hArmsCond
    obtain ⟨hValidArms, hHasArm⟩ := hArmsCond
    have htScrutEq : tScrut = .enum d.enumName :=
      armsMatchByteList_scrutTy_se hEnSomeD hBLArms hValidArms hTy
    subst htScrutEq
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    cases hCons : firstConsArm d arms with
    | none =>
      simp [hNil, hCons] at hHasArm
    | some pCons =>
      rcases pCons with ⟨p0, p1, eCons⟩
      rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBLArms hNil hCons] at ev
      obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
        firstConsArm_safe_ty_se hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
      have hConsHints := exprHintsFieldOnly_firstConsArm hArmsHints hCons
      have hszCons : sizeOf eCons < sz := by
        have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
      cases hHit : lookupSteppedScrut stepped scrut with
      | some pair =>
        rcases pair with ⟨bNm, rNm⟩
        rw [hHit] at ev
        cases scrut with
        | var sVar =>
          simp only [lookupSteppedScrut] at hHit
          obtain ⟨_, k, hk, rfl, rfl⟩ := hEnv.stepped_fresh sVar bNm rNm (lookup_mem_se hHit)
          obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hBFind, hRFind, hBSRest,
            hfindOrigS, hgetTail, hDLRest⟩ := hEnv.stepped_ok sVar _ _ hHit
          have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se k)
            hBFind hRFind ev
          let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
          let loadMap1 : List (String × String) := (match p1 with
            | .bind q1 =>
              if useLM
              then (q1, zbsRestVar k) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
              else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
            | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
          have hEnvCons := StreamEnvRel2.extend_cons (h := hEnv) (k := k) (b := b) (useLM := useLM)
            hk hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
          have hEnvCons' : StreamEnvRel2 d prog.enums closed c
              (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
              loadMap1
              (consAbsEnvPrefix_se d p0 p1 ++ env)
              (consOptHeap_se p1 useLM hOpt rVal) hOrig
              (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
              (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                localsOrig) := by
            cases p1 with
            | wildcard => exact hEnvCons
            | bind q1 => exact hEnvCons
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
              varOnlyLoadedIn v eCons = true := by
            intro v hv
            have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                varOnlyLoadedIn v eCons = true := by
              intro hv0
              rw [lookup_dropBoundLoadMap_se] at hv0
              cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
              | true => rw [hct] at hv0; simp at hv0
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                · rw [hmem] at hct; cases hct
                · exact hok
            cases p1 with
            | wildcard => exact hOldLM hv
            | bind q1 =>
              dsimp only [loadMap1, useLM] at hv
              cases hvol : varOnlyLoadedIn q1 eCons with
              | false =>
                simp only [hvol] at hv
                simp only [Bool.false_eq_true, ↓reduceIte] at hv
                exact hOldLM hv
              | true =>
                simp only [hvol] at hv
                simp only [↓reduceIte, List.lookup] at hv
                cases hvq : (v == q1) with
                | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                | false => rw [hvq] at hv; exact hOldLM hv
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          have hExtStep : ∀ (u : Bool), Heap.Extends hOpt (consOptHeap_se p1 u hOpt rVal) := by
            intro u; cases p1 <;> cases u <;>
              first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
          have evBody' : EvalExprN worldOpt depth []
              (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
              (qualifyExprF F (rewriteByteListExpr d
                (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                loadMap1 c eCons).1)
              (consOptHeap_se p1 useLM hOpt rVal)
              vOpt hOpt' := by
            cases p1 with
            | wildcard => exact evBody
            | bind q1 => exact evBody
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
            ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ c _ tOut _ _ _ hOrig vOpt hOpt'
              hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh.mono_opt (hExtStep useLM)) evBody'
          refine ⟨vOrig, hOrig2, ?_, (hExtStep useLM).trans extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
            Function.comp_def]
          exact .matchValue (.var hfindOrigS)
            (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO
        | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
        | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
        | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
        | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
          simp [lookupSteppedScrut] at hHit
      | none =>
        rw [hHit] at ev
        dsimp only at ev
        simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_one] at ev
        obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_se ev
        obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_se evStep
        obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS, hsh1a⟩ :=
          ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
            localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
        have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
          (rewriteByteListExpr_plain d stepped loadMap c scrut
            (exprSafeForByteListElim_plain_se hScrutSafe)).2
        obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
        have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
          cases hBS0 <;> exact ⟨_, rfl⟩
        obtain ⟨addr, rfl⟩ := hPtrS
        obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
        obtain ⟨hEqStep, hStepRes⟩ :=
          WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
        rw [hEqStep] at evSeq
        set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
        obtain ⟨_, hOpt1b, evAssert, evConsWrap⟩ := evalExprN_let_wildcard_inv evSeq
        obtain ⟨vEq, hOpt1c, evHVar, evOne, _⟩ := evalExprN_assertEq_inv_se evAssert
        obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
        rw [hEqH] at evOne
        simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
          true_and] at hfindH; subst hfindH
        obtain ⟨hEq1, hEqZ⟩ := evalExprN_literal_inv evOne
        rw [hEqZ] at evConsWrap
        cases bs with
        | nil =>
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
          rcases hStepRes with ⟨rfl, rfl, rfl⟩
          exact absurd (Value.field.inj hEq1) zero_ne_one
        | cons b rest =>
          obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
          rcases hTupEq with ⟨rfl, rfl, rfl⟩
          cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
          have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
              (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
              some (zbsByteVar c1, .field (b.toNat : F)) := by
            simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar_se c1 c1)]
          have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
              (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
              some (zbsRestVar c1, vR) := by
            simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar_se c1 c1),
              beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar_se c1 c1)]
          have evBody := wrapConsPat_backward_se hs0 hs1 (isZbsName_zbsRestVar_se c1)
            hBFind hRFind evConsWrap
          have hEnvBase := StreamEnvRel2.bind_zbs3 (h := (hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le)
            (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
          let stepped0 : List (String × String × String) := (match scrut with
            | .var sVar => if (loadMap.lookup sVar).isNone then
                (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
            | _ => stepped)
          let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
          let loadMap1 : List (String × String) := (match p1 with
            | .bind q1 =>
              if useLM
              then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
              else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
            | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
          have hEnvStepped : StreamEnvRel2 d prog.enums closed (c1 + 1)
              stepped0 loadMap env hOpt1a hOrig1a
              ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
            dsimp only [stepped0]
            cases scrut with
            | var sVar =>
              dsimp only
              split
              · simp only [exprSafeForByteListElim] at hScrutSafe
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                obtain ⟨hfindOrigS, _⟩ := evalExprN_var_inv evScrutO
                exact StreamEnvRel2.add_stepped (h := hEnvBase) (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                  hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
              · exact hEnvBase
            | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
            | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
            | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
            | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
              exact hEnvBase
          have hEnvCons := StreamEnvRel2.extend_cons (h := hEnvStepped)
            (k := c1) (b := b) (useLM := useLM)
            (Nat.lt_succ_self c1) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
          have hEnvCons' : StreamEnvRel2 d prog.enums closed (c1 + 1)
              (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
              loadMap1
              (consAbsEnvPrefix_se d p0 p1 ++ env)
              (consOptHeap_se p1 useLM hOpt1a vR) hOrig1a
              (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                  (zbsRestVar c1, vR) :: localsOpt))
              (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                localsOrig) := by
            cases p1 with
            | wildcard => exact hEnvCons
            | bind q1 => exact hEnvCons
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
              varOnlyLoadedIn v eCons = true := by
            intro v hv
            have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                varOnlyLoadedIn v eCons = true := by
              intro hv0
              rw [lookup_dropBoundLoadMap_se] at hv0
              cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
              | true => rw [hct] at hv0; simp at hv0
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                rcases varOnlyLoadedIn_firstConsArm_se (hLMarms v hv0) hCons with hmem | hok
                · rw [hmem] at hct; cases hct
                · exact hok
            cases p1 with
            | wildcard => exact hOldLM hv
            | bind q1 =>
              dsimp only [loadMap1, useLM] at hv
              cases hvol : varOnlyLoadedIn q1 eCons with
              | false =>
                simp only [hvol] at hv
                simp only [Bool.false_eq_true, ↓reduceIte] at hv
                exact hOldLM hv
              | true =>
                simp only [hvol] at hv
                simp only [↓reduceIte, List.lookup] at hv
                cases hvq : (v == q1) with
                | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                | false => rw [hvq] at hv; exact hOldLM hv
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap_se p1 u hOpt1a vR) := by
            intro u; cases p1 <;> cases u <;>
              first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
          have evBody' : EvalExprN worldOpt depth []
              (consOptLocals_se p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                  (zbsRestVar c1, vR) :: localsOpt))
              (qualifyExprF F (rewriteByteListExpr d
                (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                loadMap1 (c1 + 1) eCons).1)
              (consOptHeap_se p1 useLM hOpt1a vR)
              vOpt hOpt' := by
            cases p1 with
            | wildcard => cases scrut <;> exact evBody
            | bind q1 => cases scrut <;> exact evBody
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
          obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
            ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
              hConsSafe hConsHints hConsTy hLMcons hEnvCons' (hsh1a.mono_opt (hExtStep useLM)) evBody'
          refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
            extOrig1a.trans extOrig2, hRelRes, hTyRes, hsh2⟩
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
            Function.comp_def]
          exact .matchValue evScrutO
            (firstConsArm_selectArm_se hNoColD hNeCtor hValidArms hCons) evConsO


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge

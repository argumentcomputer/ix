import IxCCAiur.StreamElimRewriteCore
import IxCCAiur.StreamElimRewriteEnv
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


open private qualifyName_eq_qualified_of_noColon_se qualifyName_eq_self_of_colon_se exprSafeForByteListElim_plain_se lookup_dropBoundLoadMap_se StreamBridgeElig_se RewriteExprIH_se RewriteArgsIH_se RewriteDepthIH_se from IxCCAiur.StreamElimRewriteCore
open private StreamEnvRel2.extend_pat streamEnvRel2_init_params from IxCCAiur.StreamElimRewriteEnv

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_rewriteByteList_call_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    (hEligFacts : StreamBridgeElig_se prog d)
    {depth sz : Nat}
    (ihDepth : RewriteDepthIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth)
    (evalList : RewriteArgsIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.call nm targs xs : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.call nm targs xs) = true)
    (hHints : exprHintsFieldOnly extSet (.call nm targs xs) = true)
    (hTy : inferAbsTy? prog d env (.call nm targs xs) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.call nm targs xs) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.call nm targs xs)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.call nm targs xs)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  obtain ⟨hNoColD, hNeCtor, hEnAnyD, hEnSomeD, hNilF, hConsF, hEnumsAll', hFnsAll'⟩ := hEligFacts
  simp only [exprSafeForByteListElim, Bool.and_eq_true, beq_iff_eq] at hSafe
  obtain ⟨rfl, hXsSafe⟩ := hSafe
  simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
  obtain ⟨hCallExt, hXsHints⟩ := hHints
  simp only [inferAbsTy?, bne_self_eq_false, Bool.false_eq_true, ite_false] at hTy
  cases hts : inferAbsTyList? prog d env xs with
  | none => rw [hts] at hTy; simp at hTy
  | some ts =>
    rw [hts] at hTy; dsimp only at hTy
    simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map_map, Function.comp_def] at ev ⊢
    obtain ⟨d', vsOpt, hOpt1, hlt, evArgs, hcal⟩ := evalExprN_call_inv ev
    have hszXs : sizeOf xs < sz := by simp at hsz; omega
    obtain ⟨vsOrig, hOrig1, evArgsO, extOpt1, extOrig1, hRelA, hTyA, hsh1⟩ :=
      evalList hszXs hXsSafe hXsHints hts hLM hEnv hsh evArgs
    cases hfn : prog.functions.find? (·.name == nm) with
    | some fnDecl =>
      rw [hfn] at hTy; dsimp only at hTy
      split at hTy
      · next htsEq =>
        simp only [Option.some.injEq] at hTy; subst hTy
        have htsEq' : ts = absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) := beq_iff_eq.mp htsEq
        subst htsEq'
        have hFnMem : fnDecl ∈ prog.functions := List.mem_of_find?_eq_some hfn
        have hFnNm : fnDecl.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hfn)
        subst hFnNm
        obtain ⟨hNoColF, _, hParamNd, hBodySafe, hBodyTy⟩ := hFnsAll' fnDecl hFnMem
        rw [qualifyName_eq_qualified_of_noColon_se hNoColF] at hcal ⊢
        have hinstQ : instanceName [] (qualified fnDecl.name) (some []) = qualified fnDecl.name := by
          simp [instanceName, Aiur.Generic.Instance.symbol]
        by_cases hBound : fnDecl.name ∈ boundNames
        · obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
            hBridge.bound_call fnDecl hFnMem hBound hRelA hTyA hsh1 hcal
          refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
            hRelRes, hTyRes, hsh2⟩
          exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
        · have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d fnDecl).body) = true := by
            rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
            exact (rewriteByteListExpr_plain d [] [] 0 fnDecl.body
              (exprSafeForByteListElim_plain_se hBodySafe)).1
          obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt fnDecl hFnMem hBound) hPlainBody hcal
          have hEnvInit := streamEnvRel2_init_params hParamNd hRelA hTyA
          obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
            ihDepth d' hlt fnDecl.body [] [] 0
              (fnDecl.params.map fun (pnm, pty) => (pnm, absTyOfLower prog.enums pty))
              (absTyOfLower prog.enums fnDecl.result)
              ((fnDecl.params.map Prod.fst).zip vsOpt)
              ((fnDecl.params.map Prod.fst).zip vsOrig)
              hOpt1 hOrig1 vOpt hOpt' hBodySafe
              (hBridge.hintsFieldOnly fnDecl hFnMem hBound) hBodyTy
              (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh1 evBody
          have hEvalFnO : EvalFnN worldOrig d' (qualified fnDecl.name) vsOrig hOrig1 vOrig hOrig2 :=
            .intro (hBridge.progOrig fnDecl hFnMem hBound hRelA hTyA) evBodyO
          refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
            hRelRes, hTyRes, hsh2⟩
          exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
      · cases hTy
    | none =>
      rw [hfn] at hTy; dsimp only at hTy
      split at hTy
      · next hcond =>
        simp only [Option.some.injEq] at hTy; subst hTy
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hCol, hNotProg⟩, hAllPf⟩ := hcond
        rw [qualifyName_eq_self_of_colon_se hCol] at hcal ⊢
        have hNoDArgs : ∀ a ∈ vsOpt, ValNoStreamOrD d hOpt1 a := valHasAbsTy2_all_pf hAllPf hTyA
        have hHVRArgs : List.Forall₂ (HeapValRel hOpt1 hOrig1) vsOpt vsOrig := by
          clear hcal hBridge evArgs evArgsO hTyA hAllPf
          induction hRelA with
          | nil => exact .nil
          | cons hd _ ih =>
            exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hNoDArgs _ List.mem_cons_self))
              (ih fun a ha => hNoDArgs a (List.mem_cons_of_mem _ ha))
        have hNmExt : nm ∈ extSet := by
          have hNpF : isProgQualified nm = false := by cases h : isProgQualified nm <;> simp_all
          simp only [hCol, hNpF, Bool.not_true, Bool.false_or] at hCallExt
          exact List.contains_iff_mem.mp hCallExt
        obtain ⟨vOrig, hOrig2, hEvalFnO, extOpt2, extOrig2, hNoDRes, hHVRRes, hsh2⟩ :=
          hBridge.ext_call (by simp [hfn]) hCol (by simpa using hNotProg) hNmExt
            hNoDArgs hHVRArgs hsh1 hcal
        refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
          HeapValRel.toStreamValRel_of_noStreamOrD hHVRRes hNoDRes, .noD rfl hNoDRes, hsh2⟩
        have hinstN : instanceName [] nm (some []) = nm := by
          simp [instanceName, Aiur.Generic.Instance.symbol]
        exact .call hlt evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstN])
      · cases hTy

private theorem evalExprN_rewriteByteList_letValue_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {pat : Pat} {val body : Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.letValue pat val body : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.letValue pat val body) = true)
    (hHints : exprHintsFieldOnly extSet (.letValue pat val body) = true)
    (hTy : inferAbsTy? prog d env (.letValue pat val body) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.letValue pat val body) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.letValue pat val body)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.letValue pat val body)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
  obtain ⟨⟨hPatSafe, hValSafe⟩, hBodySafe⟩ := hSafe
  simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
  simp only [inferAbsTy?] at hTy
  cases htVal : inferAbsTy? prog d env val with
  | none => rw [htVal] at hTy; simp at hTy
  | some tVal =>
    rw [htVal] at hTy; dsimp only at hTy
    cases hBind : bindPatAbsTy? prog.enums pat tVal env with
    | none => rw [hBind] at hTy; simp at hTy
    | some env1 =>
      rw [hBind] at hTy; dsimp only at hTy
      simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with | letValue evVal hMatch evBody =>
      rename_i vValOpt hOpt1 bindsOpt
      have hszVal : sizeOf val < sz := by simp at hsz; omega
      have hszBody : sizeOf body < sz := by simp at hsz; omega
      have hLMval : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v val = true := by
        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
      obtain ⟨vValOrig, hOrig1, evValO, extOpt1, extOrig1, hRelVal, hTyVal, hsh1⟩ :=
        ihSz (sizeOf val) hszVal val (Nat.le_refl _) stepped loadMap c env tVal
          localsOpt localsOrig hOpt hOrig vValOpt hOpt1 hValSafe hHints.1 htVal hLMval hEnv hsh evVal
      obtain ⟨bindsOrig, hMatchO, hRelBinds, hZbsBinds, hNamesBinds⟩ :=
        (StreamValRel.matchPattern_sim hPatSafe hRelVal).1 bindsOpt hMatch
      obtain ⟨bindsAbs, rfl, hTyBinds⟩ :=
        ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPatSafe hTyVal hBind hMatch
      have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c val).2 :=
        (rewriteByteListExpr_plain d stepped loadMap c val
          (exprSafeForByteListElim_plain_se hValSafe)).2
      have hEnv1 := StreamEnvRel2.extend_pat (h := (hEnv.mono extOpt1 extOrig1).weaken_c hcLe)
        hRelBinds hTyBinds hZbsBinds hNamesBinds
      have hLMbody : ∀ v, ((dropBoundLoadMap pat.bindingNames loadMap).lookup v).isSome →
          varOnlyLoadedIn v body = true := by
        intro v hv
        rw [lookup_dropBoundLoadMap_se] at hv
        cases hct : pat.bindingNames.contains v with
        | true => rw [hct] at hv; simp at hv
        | false =>
          simp only [hct, Bool.not_false, ↓reduceIte] at hv
          have hlv := hLM v hv
          simp only [varOnlyLoadedIn, hct, Bool.false_or, Bool.and_eq_true] at hlv
          exact hlv.2
      obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
        ihSz (sizeOf body) hszBody body (Nat.le_refl _)
          (dropBoundStepped pat.bindingNames stepped)
          (dropBoundLoadMap pat.bindingNames loadMap)
          _ (bindsAbs ++ env) tOut
          (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
          hOpt1 hOrig1 vOpt hOpt' hBodySafe hHints.2 hTy hLMbody hEnv1 hsh1 evBody
      exact ⟨vOrig, hOrig2, .letValue evValO hMatchO evBodyO,
        extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩

private theorem evalExprN_rewriteByteList_matchValue_nonBL_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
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
    (hBLFalse : armsMatchByteList d arms = false) :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.matchValue scrut arms)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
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
    simp only [hBLFalse, Bool.false_eq_true, ↓reduceIte] at hArmsCond
    rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBLFalse] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
      Function.comp_def] at ev ⊢
    cases ev with | matchValue evScrut hSel evBranch =>
    rename_i vSOpt hOpt1 bindsOpt armBodyOpt
    obtain ⟨vSOrig, hOrig1, evScrutO, extOpt1, extOrig1, hRelS, hTyS, hsh1⟩ :=
      ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env tScrut
        localsOpt localsOrig hOpt hOrig vSOpt hOpt1 hScrutSafe hScrutHints htScrut hLMscrut hEnv hsh evScrut
    have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
      (rewriteByteListExpr_plain d stepped loadMap c scrut
        (exprSafeForByteListElim_plain_se hScrutSafe)).2
    have hSelSim : ∀ {as : List (Pat × Expr)} {c0 : Nat},
        sizeOf as < sz →
        as.all (fun a => patSafeForByteListElim d a.1) = true →
        armsSafeForByteListElim d as = true →
        armsHintsFieldOnly extSet as = true →
        inferArmsAbsTy? prog d env tScrut as = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v as = true) →
        SourceSemantics.selectArm worldOpt [] hOpt1 vSOpt
          ((rewriteByteListArms d stepped loadMap c0 as).1.map fun a =>
            (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bindsOpt, armBodyOpt)) →
        ∃ (p : Pat) (b : Expr) (cArm : Nat) (bindsOrig : Environment F Nat)
          (bindsAbs : List (String × ByteListAbsTy)),
          c0 ≤ cArm ∧ sizeOf b < sz ∧
          armBodyOpt = qualifyExprF F (rewriteByteListExpr d
            (dropBoundStepped p.bindingNames stepped)
            (dropBoundLoadMap p.bindingNames loadMap) cArm b).1 ∧
          exprSafeForByteListElim d b = true ∧
          exprHintsFieldOnly extSet b = true ∧
          inferAbsTy? prog d (bindsAbs ++ env) b = some tOut ∧
          (∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
            varOnlyLoadedIn v b = true) ∧
          SourceSemantics.selectArm worldOrig [] hOrig1 vSOrig
            (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
            .ok (some (bindsOrig, qualifyExprF F b)) ∧
          List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt1 hOrig1 a.2 b.2)
            bindsOpt bindsOrig ∧
          List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy2 d prog.enums closed hOpt1 a.2 b.2)
            bindsOpt bindsAbs ∧
          (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
          bindsOpt.map Prod.fst = p.bindingNames := by
      intro as
      induction as with
      | nil =>
        intro c0 _ _ _ _ _ _ hs
        simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
      | cons arm rest ihA =>
        rcases arm with ⟨p, b⟩
        intro c0 hszA hPAll hASafe hAHints hATy hALM hs
        simp only [List.all_cons, Bool.and_eq_true] at hPAll
        simp only [armsSafeForByteListElim, Bool.and_eq_true] at hASafe
        simp only [armsHintsFieldOnly, Bool.and_eq_true] at hAHints
        unfold inferArmsAbsTy? at hATy
        cases hbind : bindPatAbsTy? prog.enums p tScrut env with
        | none => rw [hbind] at hATy; simp at hATy
        | some env' =>
          rw [hbind] at hATy; dsimp only at hATy
          cases htb : inferAbsTy? prog d env' b with
          | none => rw [htb] at hATy; simp at hATy
          | some t1 =>
            rw [htb] at hATy; dsimp only at hATy
            have hArmRes : t1 = tOut ∧
                (rest ≠ [] → inferArmsAbsTy? prog d env tScrut rest = some tOut) := by
              cases rest with
              | nil => simp only [Option.some.injEq] at hATy; exact ⟨hATy, fun h => absurd rfl h⟩
              | cons a1 as1 =>
                cases ht2 : inferArmsAbsTy? prog d env tScrut (a1 :: as1) with
                | none => rw [ht2] at hATy; simp at hATy
                | some t2 =>
                  rw [ht2] at hATy; dsimp only at hATy
                  split at hATy
                  · next heq =>
                    simp only [Option.some.injEq] at hATy
                    have heq' : t1 = t2 := beq_iff_eq.mp heq
                    exact ⟨hATy, fun _ => by rw [← heq', hATy]⟩
                  · cases hATy
            simp only [rewriteByteListArms, List.map_cons, SourceSemantics.selectArm,
              bind, Except.bind, pure, Except.pure] at hs ⊢
            cases hmOpt : worldOpt.matchPattern [] hOpt1 (qualifyPatF F p) vSOpt with
            | error _ => rw [hmOpt] at hs; cases hs
            | ok optB =>
              rw [hmOpt] at hs
              cases optB with
              | some bOpt =>
                simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                obtain ⟨bOrig, hmOrig, hRelB, hZbsB, hNmsB⟩ :=
                  (StreamValRel.matchPattern_sim hPAll.1 hRelS).1 bOpt hmOpt
                obtain ⟨bAbs, rfl, hTyB⟩ :=
                  ValHasAbsTy2.matchPattern_bind hBridge.enumClosed hPAll.1 hTyS hbind hmOpt
                rw [hmOrig]
                have hszB : sizeOf b < sz := by simp at hszA; omega
                have hLMB : ∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                    varOnlyLoadedIn v b = true := by
                  intro v hv
                  rw [lookup_dropBoundLoadMap_se] at hv
                  cases hct : p.bindingNames.contains v with
                  | true => rw [hct] at hv; simp at hv
                  | false =>
                    simp only [hct, Bool.not_false, ↓reduceIte] at hv
                    have ha := hALM v hv
                    simp only [varOnlyLoadedInArms, hct, Bool.false_or, Bool.and_eq_true] at ha
                    exact ha.1
                exact ⟨p, b, c0, bOrig, bAbs, Nat.le_refl _, hszB, rfl, hASafe.1, hAHints.1,
                  by rw [htb, hArmRes.1], hLMB, rfl, hRelB, hTyB, hZbsB, hNmsB⟩
              | none =>
                simp only at hs
                have hmOrig : worldOrig.matchPattern [] hOrig1 (qualifyPatF F p) vSOrig = Except.ok none :=
                  (StreamValRel.matchPattern_sim hPAll.1 hRelS).2 hmOpt
                rw [hmOrig]; simp only
                cases rest with
                | nil =>
                  simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
                | cons a1 as1 =>
                  have hszRest : sizeOf (a1 :: as1) < sz := by simp at hszA ⊢; omega
                  have hcBLe : c0 ≤ (rewriteByteListExpr d
                      (dropBoundStepped p.bindingNames stepped)
                      (dropBoundLoadMap p.bindingNames loadMap) c0 b).2 :=
                    (rewriteByteListExpr_plain d _ _ c0 b
                      (exprSafeForByteListElim_plain_se hASafe.1)).2
                  have hLMR : ∀ v, (loadMap.lookup v).isSome →
                      varOnlyLoadedInArms v (a1 :: as1) = true := by
                    intro v hv
                    have ha := hALM v hv
                    simp only [varOnlyLoadedInArms, Bool.and_eq_true] at ha
                    simpa only [varOnlyLoadedInArms, Bool.and_eq_true] using ha.2
                  obtain ⟨p', b', cArm, bOrig, bAbs, hcArmLe, hszB', hBodyEq, hBSafe',
                    hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
                    ihA hszRest hPAll.2 hASafe.2 hAHints.2 (hArmRes.2 (by simp)) hLMR hs
                  exact ⟨p', b', cArm, bOrig, bAbs, Nat.le_trans hcBLe hcArmLe, hszB',
                    hBodyEq, hBSafe', hBHints', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩
    have hszArms : sizeOf arms < sz := by simp at hsz; omega
    obtain ⟨p, b, cArm, bindsOrig, bindsAbs, hcArmLe, hszB, rfl, hBSafe, hBHints, hBTy, hLMB,
      hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
      hSelSim hszArms hArmsCond hArmsSafe hArmsHints hTy hLMarms hSel
    have hEnvArm := StreamEnvRel2.extend_pat (h := (hEnv.mono extOpt1 extOrig1).weaken_c (Nat.le_trans hc1Le hcArmLe))
      hRelB hTyB hZbsB hNmsB
    obtain ⟨vOrig, hOrig2, evBranchO, extOpt2, extOrig2, hRelRes, hTyRes, hsh2⟩ :=
      ihSz (sizeOf b) hszB b (Nat.le_refl _)
        (dropBoundStepped p.bindingNames stepped)
        (dropBoundLoadMap p.bindingNames loadMap)
        cArm (bindsAbs ++ env) tOut
        (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
        hOpt1 hOrig1 vOpt hOpt' hBSafe hBHints hBTy hLMB hEnvArm hsh1 evBranch
    exact ⟨vOrig, hOrig2, .matchValue evScrutO hSelO evBranchO,
      extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes, hsh2⟩


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge

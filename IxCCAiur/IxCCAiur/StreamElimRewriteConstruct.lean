import IxCCAiur.StreamElimRewriteCore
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


open private qualifyName_ne_of_safe_se qualifyName_eq_qualified_of_noColon_se dataByteListRel_type_se exprSafeForByteListElim_plain_se evalExprN_call0_inv_se evalExprN_call2_inv_se StreamBridgeElig_se RewriteExprIH_se RewriteArgsIH_se from IxCCAiur.StreamElimRewriteCore

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_rewriteByteList_construct_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    (hEligFacts : StreamBridgeElig_se prog d)
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    (evalList : RewriteArgsIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {nm : String} {targs : Option (List Lower.Ty)} {ctor : String} {xs : List Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.construct nm targs ctor xs : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.construct nm targs ctor xs) = true)
    (hHints : exprHintsFieldOnly extSet (.construct nm targs ctor xs) = true)
    (hTy : inferAbsTy? prog d env (.construct nm targs ctor xs) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.construct nm targs ctor xs) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.construct nm targs ctor xs)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.construct nm targs ctor xs)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  obtain ⟨hNoColD, hNeCtor, hEnAnyD, hEnSomeD, hNilF, hConsF, hEnumsAll', hFnsAll'⟩ := hEligFacts
  simp only [exprSafeForByteListElim] at hSafe
  simp only [exprHintsFieldOnly] at hHints
  simp only [inferAbsTy?] at hTy
  cases hta : (targs != some []) with
  | true => rw [hta] at hTy; simp at hTy
  | false =>
    rw [hta] at hTy; simp only [Bool.false_eq_true, ite_false] at hTy
    have htargsEq : targs = some [] := by simpa using hta
    subst htargsEq
    cases hts : inferAbsTyList? prog d env xs with
    | none => rw [hts] at hTy; simp at hTy
    | some ts =>
      rw [hts] at hTy; dsimp only at hTy
      by_cases hnmD : nm = d.enumName
      · subst hnmD
        simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at hSafe
        rcases hSafe with ⟨hNilOrCons, hXsSafe⟩
        rcases hNilOrCons with ⟨rfl, hEmpty⟩ | ⟨rfl, hLen2⟩
        · have hXsNil : xs = [] := List.isEmpty_iff.mp hEmpty
          subst hXsNil
          simp only [inferAbsTyList?, Option.some.injEq] at hts; subst hts
          simp only [hNilF, absTyOfLowerList, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hTy; subst hTy
          rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
          simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
            ↓reduceIte, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev ⊢
          have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
          rw [hqNil] at ev
          obtain ⟨_, _, hcal⟩ := evalExprN_call0_inv_se ev
          obtain ⟨extOpt, hBS⟩ := WitnessIO.ixvmIo_stream_nil_sound hBridge.ixvm hcal.toEvalFn
          refine ⟨.construct (qualified d.enumName) d.nilCtor [], hOrig, ?_,
            extOpt, Heap.Extends.refl _, .byteList hBS .nil, .byteList hBS,
            hsh.mono_opt extOpt⟩
          have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
            simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
          rw [← hinst]
          exact .construct .nil
        · rcases xs with _ | ⟨eB, _ | ⟨eTail, _ | _⟩⟩ <;> simp at hLen2
          simp only [hConsF] at hTy
          have hAbsC : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
              [.pf, .ptr (.enum d.enumName)] := by
            simp [absTyOfLowerList, absTyOfLower, hEnAnyD]
          rw [hAbsC] at hTy
          split at hTy
          · next htsEq =>
            simp only [Option.some.injEq] at hTy; subst hTy
            have htsEq' : ts = [.pf, .ptr (.enum d.enumName)] := beq_iff_eq.mp htsEq
            subst htsEq'
            simp only [inferAbsTyList?] at hts
            cases htB : inferAbsTy? prog d env eB with
            | none => rw [htB] at hts; simp at hts
            | some tB =>
              cases htT : inferAbsTy? prog d env eTail with
              | none => rw [htB, htT] at hts; simp at hts
              | some tT =>
                rw [htB, htT] at hts
                simp only [Option.some.injEq, List.cons.injEq, and_true] at hts
                rcases hts with ⟨rfl, rfl⟩
                simp only [exprListSafeForByteListElim, Bool.and_true, Bool.and_eq_true] at hXsSafe
                simp only [exprListHintsFieldOnly, Bool.and_true, Bool.and_eq_true] at hHints
                have hLMb : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eB = true := by
                  intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.1
                have hLMt : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eTail = true := by
                  intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.2
                have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
                have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                  simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon_se hNoColD]
                by_cases hStTail : ∃ eT, eTail = .store eT
                · obtain ⟨eT, rfl⟩ := hStTail
                  have hRWConsSt : (rewriteByteListExpr d stepped loadMap c
                      (.construct d.enumName (some []) d.consCtor [eB, .store eT])).1 =
                      callE "IxVMIO::stream_cons"
                        [(rewriteByteListExpr d stepped loadMap c eB).1,
                         (rewriteByteListExpr d stepped loadMap
                           (rewriteByteListExpr d stepped loadMap c eB).2 eT).1] := by
                    rw [rewriteByteListExpr.eq_def]; dsimp only
                    simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                  rw [hRWConsSt] at ev
                  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                  obtain ⟨_, vBOpt, vTOpt, hOpt1, hOpt2, _, evB, evT, hcal⟩ := evalExprN_call2_inv_se ev
                  have hszB : sizeOf eB < sz := by simp at hsz; omega
                  have hszT : sizeOf eT < sz := by simp at hsz; omega
                  simp only [exprSafeForByteListElim] at hXsSafe
                  simp only [exprHintsFieldOnly] at hHints
                  simp only [inferAbsTy?] at htT
                  cases htT0 : inferAbsTy? prog d env eT with
                  | none => rw [htT0] at htT; simp at htT
                  | some tT0 =>
                    rw [htT0] at htT; simp only [Option.some.injEq, ByteListAbsTy.ptr.injEq] at htT
                    subst htT
                    obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                      ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                        localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                    have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                      (rewriteByteListExpr_plain d stepped loadMap c eB
                        (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                    obtain ⟨vTOrig, hOrig2, evTO, extOpt2, extOrig2, hRelT, hTyT, hsh2⟩ :=
                      ihSz (sizeOf eT) hszT eT (Nat.le_refl _) stepped loadMap _ env (.enum d.enumName)
                        localsOpt localsOrig hOpt1 hOrig1 vTOpt hOpt2 hXsSafe.2 hHints.2 htT0 hLMt
                        ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evT
                    obtain ⟨bs0, hBS0⟩ := hTyT.byteList_inv
                    have hPtrBS : ∃ addr, vTOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                      cases hBS0 <;> exact ⟨_, rfl⟩
                    obtain ⟨addr, rfl⟩ := hPtrBS
                    obtain ⟨bs, hBS, hDL⟩ := hRelT.byteStream_inv
                    obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                      WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                    have hVBOrig : vBOrig = .field (b.toNat : F) := by
                      cases hRelB with
                      | field _ => rfl
                      | byteList hs _ => cases hs
                    subst hVBOrig
                    have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                        (hOrig2 ++ [vTOrig]) (b :: bs)
                        (.construct (qualified d.enumName) d.consCtor
                          [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig2.length]) :=
                      .cons (by simp) (hDL.mono (Heap.Extends.snoc _ _))
                    have hsh3 : ShadowHeap d hOpt' (hOrig2 ++ [vTOrig]) :=
                      (hsh2.snoc_orig_byteList hBS hDL).mono_opt extOpt3
                    refine ⟨_, hOrig2 ++ [vTOrig], ?_,
                      (extOpt1.trans extOpt2).trans extOpt3,
                      (extOrig1.trans extOrig2).trans (Heap.Extends.snoc _ _),
                      .byteList hBS' hDL', .byteList hBS', hsh3⟩
                    dsimp only [Option.map, List.map]
                    have hTyO : vTOrig.type = .enum (qualified d.enumName) := dataByteListRel_type_se hDL
                    have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                      (ctor := d.consCtor) (.cons evBO (.cons (.store evTO) .nil))
                    simpa only [hinst, hTyO, qualifyExprF] using hEv
                · have hRWCons : (rewriteByteListExpr d stepped loadMap c
                      (.construct d.enumName (some []) d.consCtor [eB, eTail])).1 =
                      callE "IxVMIO::stream_cons"
                        [(rewriteByteListExpr d stepped loadMap c eB).1,
                         .load (rewriteByteListExpr d stepped loadMap
                           (rewriteByteListExpr d stepped loadMap c eB).2 eTail).1] := by
                    cases eTail with
                    | store eT => exact absurd ⟨eT, rfl⟩ hStTail
                    | _ =>
                      rw [rewriteByteListExpr.eq_def]; dsimp only
                      simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                  rw [hRWCons] at ev
                  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                  obtain ⟨_, vBOpt, uTailOpt, hOpt1, hOpt2, _, evB, evLoadT, hcal⟩ :=
                    evalExprN_call2_inv_se ev
                  obtain ⟨vPtrOpt, evTail, hloadT⟩ := evalExprN_load_inv evLoadT
                  have hszB : sizeOf eB < sz := by simp at hsz; omega
                  have hszT : sizeOf eTail < sz := by simp at hsz; omega
                  obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _, hsh1⟩ :=
                    ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                      localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 hHints.1 htB hLMb hEnv hsh evB
                  have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap c eB
                      (exprSafeForByteListElim_plain_se hXsSafe.1)).2
                  obtain ⟨vPtrOrig, hOrig2, evTO, extOpt2, extOrig2, hRelPtr, hTyPtr, hsh2⟩ :=
                    ihSz (sizeOf eTail) hszT eTail (Nat.le_refl _) stepped loadMap _ env (.ptr (.enum d.enumName))
                      localsOpt localsOrig hOpt1 hOrig1 vPtrOpt hOpt2 hXsSafe.2 hHints.2 htT hLMt
                      ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evTail
                  cases vPtrOpt with
                  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hloadT
                  | ptr tyOpt aOpt =>
                    obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyPtr.ptr_inv_of_ptr
                    simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hloadT
                    subst hloadT
                    cases hRelPtr with
                    | byteList hs _ => cases hs <;> exact absurd rfl hNeBS
                    | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                      rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                      obtain ⟨bs0, hBS0⟩ := hTyU.byteList_inv
                      have hPtrBS : ∃ addr, uOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                        cases hBS0 <;> exact ⟨_, rfl⟩
                      obtain ⟨addr, rfl⟩ := hPtrBS
                      obtain ⟨bs, hBS, hDL⟩ := hRelU.byteStream_inv
                      obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                        WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                      have hVBOrig : vBOrig = .field (b.toNat : F) := by
                        cases hRelB with
                        | field _ => rfl
                        | byteList hs _ => cases hs
                      subst hVBOrig
                      have hTyOrigEq : _ = Aiur.Ty.enum (qualified d.enumName) :=
                        htyOrig.symm.trans (dataByteListRel_type_se hDL)
                      rw [hTyOrigEq] at evTO
                      have hDL' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                          hOrig2 (b :: bs)
                          (.construct (qualified d.enumName) d.consCtor
                            [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) _]) :=
                        .cons hgetOrig hDL
                      refine ⟨_, hOrig2, ?_,
                        (extOpt1.trans extOpt2).trans extOpt3, extOrig1.trans extOrig2,
                        .byteList hBS' hDL', .byteList hBS', hsh2.mono_opt extOpt3⟩
                      dsimp only [Option.map, List.map]
                      have hEv := EvalExprN.construct (name := qualifyName d.enumName) (typeArgs := some [])
                        (ctor := d.consCtor) (.cons evBO (.cons evTO .nil))
                      simpa only [hinst, qualifyExprF] using hEv
          · cases hTy
      · simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_eq_true, ite_false,
          Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSafe
        obtain ⟨⟨⟨_, hneQ⟩, hNoDol⟩, hXsSafe⟩ := hSafe
        rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
        simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_and,
          Bool.false_eq_true, ite_false, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          List.map_map, Function.comp_def] at ev ⊢
        obtain ⟨vsOpt, evArgs, rfl⟩ := evalExprN_construct_inv ev
        have hszXs : sizeOf xs < sz := by simp at hsz; omega
        obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
          evalList hszXs hXsSafe hHints hts hLM hEnv hsh evArgs
        have hQNe := qualifyName_ne_of_safe_se hnmD hneQ hNoDol
        have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
          simp [instanceName, Aiur.Generic.Instance.symbol]
        dsimp only [Option.map, List.map]
        refine ⟨.construct (qualifyName nm) ctor vsOrig, hOrig', ?_, extOpt, extOrig,
          .construct hQNe.1 hQNe.2 hRelA, ?_, hsh'⟩
        · have hEv := EvalExprN.construct (name := qualifyName nm) (typeArgs := some [])
            (ctor := ctor) evArgsO
          have hmap : List.map (qualifyExprF F) xs =
              List.map (fun x => Aiur.Generic.Expr.map Nat.cast (qualifyExpr x)) xs := rfl
          simpa only [hinst, hmap] using hEv
        · cases hF : findEnumCtorFields prog.enums nm ctor with
          | some fields =>
            rw [hF] at hTy; dsimp only at hTy
            split at hTy
            · next htsEq =>
              simp only [Option.some.injEq] at hTy; subst hTy
              have htsEq' : ts = absTyOfLowerList prog.enums fields := beq_iff_eq.mp htsEq
              subst htsEq'
              unfold findEnumCtorFields at hF
              cases hed : prog.enums.find? (·.name == nm) with
              | none => rw [hed] at hF; simp at hF
              | some ed =>
                rw [hed] at hF; dsimp only at hF
                cases hc : ed.constructors.find? (·.name == ctor) with
                | none => rw [hc] at hF; simp at hF
                | some ctorDecl =>
                  rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                  have hEdNm : ed.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hed)
                  have hNoColNm : hasDoubleColon nm.toList = false := by
                    rw [← hEdNm]; exact (hEnumsAll' ed (List.mem_of_find?_eq_some hed)).1
                  rw [qualifyName_eq_qualified_of_noColon_se hNoColNm]
                  exact .enum hnmD hed hc hTyA
            · cases hTy
          | none =>
            rw [hF] at hTy; dsimp only at hTy
            split at hTy
            · next hcond =>
              simp only [Option.some.injEq] at hTy; subst hTy
              simp only [Bool.and_eq_true] at hcond
              exact .noD rfl (.construct hQNe.1 hQNe.2 (valHasAbsTy2_all_pf hcond.2 hTyA))
            · cases hTy


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge

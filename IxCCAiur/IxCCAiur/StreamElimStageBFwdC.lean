import IxCCAiur.StreamElimStageBFwdPrep
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimStageBBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open IxCC.AiurBackend
open IxCC.AiurBackend.StreamElimBridge
open IxCC.AiurBackend.StreamElimStageB
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.WitnessIO
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.Backward
open IxCC.Fir
open IxCC.Fir.Shape
open Aiur
open Aiur.Generic
open Aiur.Generic.SourceSemantics
open Blake3Spec


open private absTyOfLower_named_of_any_ab qualifyName_eq_qualified_of_noColon_ab safeStageBEnumName_parts_ab from IxCCAiur.StreamElimStageBSub
open private qualifyExprF_stageBWrapBool qualifyExprF_letValue_ab qualifyExprF_letE_ab qualifyExprF_callE_ab qualifyExprF_construct_ab qualifyExprF_vE_ab evalExprN_var_eq_ab evalExprN_let_bind_mk_ab evalExprN_let_inv_ab evalExprN_construct_inv_ab evalExprN_construct_mk_ab streamValRel_byteList_inv_ab streamValRel_field_inv_ab valHasAbsTy2_field_ab evalExprN_stageBWrapBool_fwd from IxCCAiur.StreamElimStageBFwdPrep

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


set_option maxHeartbeats 800000 in
private theorem bound_call_stageB_readBytesSlice_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {bd? : Option StageBBytesDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .readBytesSlice bd? } : StageBSpec).virtualOrigBodyF d))
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.readBytesSlice bd? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .readBytesSlice bd? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .readBytesSlice bd? } : StageBSpec).expectedRunBody = some expBody)
    {d' : Nat} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evRunBody : EvalExprN wOpt d' [] (ps.zip argsOpt) (qualifyExprF F expBody) hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN wOrig d' (qualified fnNm) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  unfold checkStageBOrigSig at hOrigMatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOrigMatch
  obtain ⟨⟨⟨hOrigPs, _⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hNodupPs hCodecW ⊢
  rcases hFP : f.params with _ | ⟨⟨nNm, nT⟩, _ | ⟨⟨sNm, sT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  have hNeNS : nNm ≠ sNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
  have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptN, _ | ⟨aOptS, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigN, _ | ⟨aOrigS, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons hTyN hTy1 =>
  cases hTy1 with | cons hTyS hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelN hRel1 =>
  cases hRel1 with | cons hRelS hRelNil =>
  cases hRelNil
  have hqC : qualifyName "IxCodec::read_bytes_slice" = "IxCodec::read_bytes_slice" := by decide
  -- Helper: forward lockstep for `IxCodec::read_bytes_slice` on ANY `vNOpt`/`vNOrig` related by `StreamValRel`
  have hSliceCall : ∀ {dSub : Nat} {vNOpt vNOrig sPtr vD rS : SourceValue F}
      {bs : List UInt8} {hS hS' hD : Heap F},
      StreamValRel d hS hD vNOpt vNOrig →
      ByteStreamRel hS bs sPtr →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
      ShadowHeap d hS hD →
      EvalFnN wOpt dSub "IxCodec::read_bytes_slice" [vNOpt, sPtr] hS rS hS' →
      ∃ okF sSlS vSlD sResS vResD bsSl bsRes hD',
        rS = .tuple [.field okF, sSlS, sResS] ∧
        Heap.Extends hS hS' ∧ Heap.Extends hD hD' ∧
        ByteStreamRel hS' bsSl sSlS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsSl vSlD ∧
        ByteStreamRel hS' bsRes sResS ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsRes vResD ∧
        ShadowHeap d hS' hD' ∧
        EvalFnN wOrig dSub (vCodecQual d "read_bytes_slice") [vNOrig, vD] hD
          (.tuple [.field okF, vSlD, vResD]) hD' := by
    intro dSub vNOpt vNOrig sPtr vD rS bs hS hS' hD hRN hBS0 hDL0 hsh0 evS0
    by_cases hField : ∃ x, vNOpt = .field x
    · obtain ⟨x, rfl⟩ := hField
      have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
      exact vCodec_read_bytes_slice_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 hsh0 evS0
    · -- Non-field `n`: neither `vNOpt` nor `vNOrig` matches literals 0..7; both hit wildcard `_`,
      -- and if `bs.length ≥ 8`, `evalBinOp .sub vNOpt (.field 8)` fails — so `bs.length < 8`!
      have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := fun c h => hField ⟨c, h⟩
      have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
        intro c heq; subst heq
        cases hRN with
        | field _ => exact hNotFieldOpt _ rfl
        | byteList _ hdl => cases hdl
      have hfnS : WorldHasFn wOpt "IxCodec::read_bytes_slice" ["n", "s"]
          (elabNatExpr (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) :=
        (hCodecW rfl).hasFn _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
      have hplainS : isPlainExpr (elabNatExpr (F := F)
          (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
        rw [elabNatExpr, isPlainExpr_map]; rfl
      obtain ⟨_, bodyS⟩ := Backward.evalFnN_plain_inv hfnS hplainS evS0
      simp only [CodecPrimSpec.codecReadBytesSliceBody, matchE, vE, litE, subE, callE, elabNatExpr,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at bodyS
      obtain ⟨vn, _, _, _, evN, hselS, evArmS⟩ := KernelPrimSpec.evalExprN_match_inv bodyS
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
      have hSkipLit : ∀ {v : SourceValue F} {c : F} {eA : Aiur.Generic.Expr F} {rest}
          {w : World F} {h : Heap F},
          (∀ k : F, v ≠ .field k) →
          SourceSemantics.selectArm w [] h v ((.literal c, eA) :: rest) =
          SourceSemantics.selectArm w [] h v rest := by
        intro v c eA rest w h hnf
        have hm : w.matchPattern [] h (.literal c) v = .ok none := by
          cases hv : v with
          | field k => exact False.elim (hnf k hv)
          | ptr _ _ | tuple _ | construct _ _ _ =>
            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
        simp [SourceSemantics.selectArm, hm, bind, Except.bind]
      rw [hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
          hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
          hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt] at hselS
      rcases Blake3Spec.selectArm_cons_inv hselS with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
        rw [List.nil_append] at evArmS
        -- Invert `popBytesE` on 8 bytes: continuation is impossible because `subE (vE "n") 8` fails!
        have hPopFail : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs1 : List UInt8} {s1 : SourceValue F} (curVar : String),
            bVars ≠ [] →
            loc.find? (·.1 == "s") = some ("s", sPtr) →
            loc.find? (·.1 == "n") = some ("n", vNOpt) →
            loc.find? (·.1 == curVar) = some (curVar, s1) →
            ByteStreamRel hS bs1 s1 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
            ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
            ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
            EvalExprN wOpt dSub [] loc
              (elabNatExpr (CodecPrimSpec.popBytesE .field
                (.tuple [litE 0, CodecPrimSpec.listNilE .field, vE "s"]) bVars (vE curVar) "r8"
                (.letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
                  (callE ("IxCodec::" ++ "read_bytes_slice") [subE (vE "n") (litE 8), vE "r8"])
                  (matchE (vE "ok")
                    [(.literal 1, .tuple [litE 1, CodecPrimSpec.consVarsE .field ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "tl"), vE "rest"]),
                     (.wildcard, .tuple [litE 0, vE "tl", vE "s"])]))))
              hS rS hS' →
            bs1.length < bVars.length ∧
            ∃ emptyPtr, Heap.Extends hS hS' ∧ ByteStreamRel hS' [] emptyPtr ∧
              rS = .tuple [.field 0, emptyPtr, sPtr] := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
          | cons b rest ihP =>
            intro loc bs1 s1 curVar _ hSl hNl hCur hBS1 hSF hNF hRF evP
            have hFailStep : ∀ (evF : EvalExprN wOpt dSub [] loc
                (elabNatExpr (.tuple [litE 0, CodecPrimSpec.listNilE .field, vE "s"])) hS rS hS'),
                ∃ emptyPtr, Heap.Extends hS hS' ∧ ByteStreamRel hS' [] emptyPtr ∧
                  rS = .tuple [.field 0, emptyPtr, sPtr] := by
              intro evF
              simp only [CodecPrimSpec.listNilE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
              cases evF with
              | tuple ha =>
                rcases ha with _ | ⟨e0, _ | ⟨eNil, _ | ⟨eS, hnil⟩⟩⟩; cases hnil
                obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                cases eNil with
                | store evC =>
                  cases evC with
                  | construct haN =>
                    cases haN
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hSl eS
                    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
                      Blake3Spec.byteStreamEnum_inst
                    simp only [hinst]
                    exact ⟨_, Heap.Extends.snoc _ _,
                      ByteStreamRel.allocNil (F := F) _, by simp⟩
            cases rest with
            | nil =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evP
              obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS1 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact ⟨by simp, hFailStep (by simpa [elabNatExpr, CodecPrimSpec.listNilE, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      simp only [callE, subE, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map] at evArmP
                      obtain ⟨_, _, _, evRec, _, _⟩ := evalExprN_let_inv_ab evArmP
                      obtain ⟨_, _, _, _, _, _, eSub, _, _⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
                      obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl]; rfl) eN'
                      simp only [litE, Aiur.Generic.Expr.map] at e8'
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                      cases hVN : vNOpt with
                      | field c => exact False.elim (hNotFieldOpt c hVN)
                      | ptr _ _ | tuple _ | construct _ _ _ =>
                        rw [hVN] at hopSub; simp [evalBinOp] at hopSub
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
            | cons b2 rest2 =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evP
              obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS1 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact ⟨by simp, hFailStep (by simpa [elabNatExpr, CodecPrimSpec.listNilE, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                      have hneBB : b ≠ b ++ "_r" := by
                        intro h; have := congrArg String.length h; simp at this
                      obtain ⟨hltTl, hres⟩ := ihP _ (b ++ "_r") (by simp)
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl])
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl])
                        (by simp [beq_eq_false_iff_ne.mpr hneBB])
                        htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                          fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                          fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                        evArmP
                      exact ⟨by simp only [List.length_cons] at hltTl ⊢; omega, hres⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        obtain ⟨hlt8, emptyPtr, extS, hBSEmpty, rfl⟩ :=
          hPopFail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] [("n", vNOpt), ("s", sPtr)] "s"
            (by simp) (by simp) (by simp) (by simp) hBS0 (by decide) (by decide) (by decide) evArmS
        -- Build matching short-stream failure on `wOrig` (`vCodecQual d "read_bytes_slice"`)
        have hBuildPopShort : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs1 : List UInt8} {v1 : SourceValue F} (curVar : String)
            (failD contD : Aiur.Generic.Expr F),
            bs1.length < bVars.length →
            loc.find? (·.1 == "s") = some ("s", vD) →
            loc.find? (·.1 == curVar) = some (curVar, v1) →
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs1 v1 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ (∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") ∧ ∀ b ∈ bVars, b ≠ "_v_p") →
            (∀ l1, l1.find? (·.1 == "s") = some ("s", vD) →
              EvalExprN wOrig dSub [] l1 failD hD
                (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD) →
            EvalExprN wOrig dSub [] loc (popDBytesF d failD bVars (.var curVar) "r8" contD) hD
              (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ _ _ hlt; simp at hlt
          | cons b rest ihD =>
            intro loc bs1 v1 curVar failD contD hlt hSl hCur hDL1 hSF hFailD
            have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
              simp [constructorName, Generic.Ty.toCore, Instance.symbol]
            cases rest with
            | nil =>
              cases hDL1 with
              | nil =>
                simp only [popDBytesF, popDOneF]
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.nilCtor [])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind "r8") (.load (.var "_v_p")) contD) ] = .ok (some ([], failD)) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
              | cons _ _ => simp at hlt
            | cons b2 rest2 =>
              cases hDL1 with
              | nil =>
                simp only [popDBytesF, popDOneF]
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.nilCtor [])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                    .ok (some ([], failD)) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
              | @cons hd tl addr tailV hget htl =>
                simp only [popDBytesF, popDOneF]
                have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2.1 b (by simp [List.dropLast])
                have htyTail : tailV.type = .enum (qualified d.enumName) := by
                  cases htl <;> simp
                have hsel : SourceSemantics.selectArm wOrig [] hD
                    (.construct (qualified d.enumName) d.consCtor [.field (hd.toNat : F), .ptr (.enum (qualified d.enumName)) addr])
                    [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                    , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                    .ok (some ([(b, .field (hd.toNat : F)), ("_v_p", .ptr (.enum (qualified d.enumName)) addr)],
                       .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                         (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD))) := by
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                    matchListWith, bind, Except.bind, pure, Except.pure]
                have hneBVp : b ≠ "_v_p" := hSF.2.2.2 b List.mem_cons_self
                refine .matchValue (.var hCur) hsel
                  (evalExprN_let_bind_mk_ab
                    (.load (.var (by simp [hneBVp]; rfl))
                      (by simp [loadValue, hget, htyTail, bind, Except.bind, pure, Except.pure]; rfl)) ?_)
                exact ihD _ (b ++ "_r") failD contD (by simp only [List.length_cons] at hlt ⊢; omega)
                  (by simp [Ne.symm hneBRS, Ne.symm hneBS, hSl])
                  (by simp) htl
                  ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                    fun y hy => hSF.2.2.1 y (by simp [List.dropLast, hy]),
                    fun y hy => hSF.2.2.2 y (List.mem_cons_of_mem _ hy)⟩ hFailD
        have hprepVC : wOrig.prepare (vCodecQual d "read_bytes_slice") [vNOrig, vD] =
            .ok ([], [("n", vNOrig), ("s", vD)], vCodecReadBytesSliceBodyF d) :=
          hVCOrig.prep (vCodecQual d "read_bytes_slice", ["n", "s"], vCodecReadBytesSliceBodyF d)
            (by simp [vCodecFns]) [vNOrig, vD] rfl
        have hnoLit : ∀ (c : F), wOrig.matchPattern [] hD (.literal c) vNOrig = .ok none := by
          intro c; cases hv : vNOrig with
          | field k => exact False.elim (hNotFieldOrig k hv)
          | ptr _ _ | tuple _ | construct _ _ _ =>
            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
        have hSkipOrig : ∀ {c : F} {eA : Aiur.Generic.Expr F} {rest},
            SourceSemantics.selectArm wOrig [] hD vNOrig ((.literal c, eA) :: rest) =
            SourceSemantics.selectArm wOrig [] hD vNOrig rest := by
          intro c eA rest
          simp [SourceSemantics.selectArm, hnoLit c, bind, Except.bind]
        have evBodyOrig : EvalExprN wOrig dSub [] [("n", vNOrig), ("s", vD)]
            (vCodecReadBytesSliceBodyF d) hD
            (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD := by
          unfold vCodecReadBytesSliceBodyF
          refine .matchValue (.var (by simp; rfl)) (bindings := []) (by
            rw [hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig]
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]; rfl) ?_
          rw [List.nil_append]
          exact hBuildPopShort ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
            [("n", vNOrig), ("s", vD)] "s" _ _ (by simpa using hlt8) (by simp) (by simp) hDL0
            (by decide) (fun l1 hSl1 =>
              .tuple (.cons .literal (.cons (evalExprN_construct_mk_ab .nil) (.cons (.var hSl1) .nil))))
        exact ⟨0, emptyPtr, .construct (qualified d.enumName) d.nilCtor [], sPtr, vD, [], bs, hD,
          rfl, extS, Heap.Extends.refl _, hBSEmpty, .nil, hBS0.mono extS, hDL0,
          hsh0.mono_opt extS, EvalFnN.intro hprepVC evBodyOrig⟩
      · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
  cases bd? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSl⟩ :=
      KernelPrimSpec.evalExprN_call2_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
    obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hOrig', rfl, extOpt, extOrig,
      hBSSl, hDLSl, hBSRes, hDLRes, hsh', calOrig⟩ :=
      hSliceCall hRelN hBS hDL hsh calSl
    have hinst : instanceName [] (vCodecQual d "read_bytes_slice") (some []) = vCodecQual d "read_bytes_slice" := by
      simp [instanceName, Instance.symbol]
    have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .named d.enumName [], .named d.enumName []]) =
        .tuple [.pf, .enum d.enumName, .enum d.enumName] := by
      simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
    refine ⟨.tuple [.field okF, vSlD, vResD], hOrig',
      EvalFnN.intro (hPrepOrig _ rfl)
        (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
          (by rw [hinst]; exact calOrig)),
      extOpt, extOrig,
      .tuple (.cons (.field okF) <| .cons (.byteList hBSSl hDLSl) <| .cons (.byteList hBSRes hDLRes) .nil),
      ?_, hsh'⟩
    rw [hResEq, hTup]
    exact .tuple (.cons (valHasAbsTy2_field_ab okF) <| .cons (.byteList hBSSl) <| .cons (.byteList hBSRes) .nil)
  | some bd =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hSafeBd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    obtain ⟨hneBd, hNoColBd, hQBdNeD, hQBdNeBS⟩ := safeStageBEnumName_parts_ab hSafeBd
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == bd.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == bd.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tSl, _ | ⟨tR, _ | _⟩⟩⟩
        all_goals simp [hcf] at hEdMatch
        obtain ⟨⟨hOkRep, rfl⟩, rfl⟩ := hEdMatch.2
        have hnoOk : match bd.okKind with | .field => True | .boolEnum be => hasDoubleColon be.enumName.toList = false := by
          cases hk : bd.okKind with
          | field => trivial
          | boolEnum be =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hqOk := qualifyExprF_stageBWrapBool (F := F) bd.okKind (vE "_c_ok") hnoOk
        rw [qualifyExprF_vE_ab] at hqOk
        have hqBd := qualifyName_eq_qualified_of_noColon_ab hNoColBd
        have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
            (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm]) <|
            letE "_c_ok_b" (stageBWrapBoolE bd.okKind (vE "_c_ok")) <|
            letE "_c_sl_w" (vE "_c_sl") <|
            letE "_c_rest_w" (vE "_c_rest") <|
            .construct bd.enumName (some []) bd.mkCtor [vE "_c_ok_b", vE "_c_sl_w", vE "_c_rest_w"]) =
            (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
              (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, .var sNm]) <|
            .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
            .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
            .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
            .construct (qualified bd.enumName) (some []) bd.mkCtor
              [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
            qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
            Aiur.Generic.Pattern.map, List.map, hqC, hqBd, hqOk]
        rw [hqBody] at evRunBody
        obtain ⟨vSl, h1, bindsSl, evSl, hmSl, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSl⟩ :=
          KernelPrimSpec.evalExprN_call2_inv evSl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
        obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hOrig', rfl, extOpt, extOrig,
          hBSSl, hDLSl, hBSRes, hDLRes, hsh', calOrig⟩ :=
          hSliceCall hRelN hBS hDL hsh calSl
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmSl; subst hmSl
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
        obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
          evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
            (closed := closed)
            (locOrig := [("_c_ok", .field okF), ("_c_sl", vSlD), ("_c_rest", vResD),
                         (nNm, aOrigN), (sNm, aOrigS)])
            (okF := okF) hOkRep (by simp) (by simp) evOkB
        obtain ⟨vSlW, _, evSlW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evSlW
        obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
        obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
        rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
        have hEnAnyBd : lpOrig.program.enums.any (·.name == bd.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "read_bytes_slice") (some []) = vCodecQual d "read_bytes_slice" := by
          simp [instanceName, Instance.symbol]
        have hmSlOrig : wOrig.matchPattern [] hOrig' (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
            (.tuple [.field okF, vSlD, vResD]) =
            .ok (some [("_c_ok", .field okF), ("_c_sl", vSlD), ("_c_rest", vResD)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨.construct (qualified bd.enumName) bd.mkCtor [vOkB, vSlD, vResD], hOrig',
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
              (by rw [hinst]; exact calOrig)) hmSlOrig
              (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                  (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                    (evalExprN_construct_mk_ab
                      (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                       .cons (.var (by simp)) .nil)))))),
          extOpt, extOrig,
          .construct hQBdNeD hQBdNeBS
            (.cons hRelOkB <| .cons (.byteList hBSSl hDLSl) <| .cons (.byteList hBSRes hDLRes) .nil),
          ?_, hsh'⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyBd]
        exact .enum hneBd hFindEd hFindC (by
          simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
          exact .cons hTyOkB <| .cons (.byteList hBSSl) <| .cons (.byteList hBSRes) .nil)


end StageBForwardBridge

end IxCC.AiurBackend.StreamElimStageBBridge

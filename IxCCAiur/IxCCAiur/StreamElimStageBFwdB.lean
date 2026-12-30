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


open private absTyOfLower_named_of_any_ab safeStageBEnumName_parts_ab from IxCCAiur.StreamElimStageBSub
open private qualifyExprF_letValue_ab qualifyExprF_callE_ab qualifyExprF_vE_ab qualifyExprF_stageBTagCont evalExprN_var_eq_ab evalExprN_let_bind_mk_ab evalExprN_let_inv_ab evalExprN_construct_inv_ab evalExprN_construct_mk_ab streamValRel_byteList_inv_ab valHasAbsTy2_field_ab evalExprN_stageBWrapBool_fwd from IxCCAiur.StreamElimStageBFwdPrep

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_stageBTagCont_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {td : StageBTagDesc} {fromFlagVar : Bool} {d' : Nat}
    {locOpt locOrig : Environment F Nat}
    {okF loF hiF : F} {restBs : List UInt8} {sRestOpt vRestOrig rOpt : SourceValue F}
    {hOpt hOpt' hOrig : Heap F}
    (hHF : CodecHelperHeapFree wOpt wOrig)
    (hCodecC : CodecPrimSpec.CodecPrimContracts wOpt)
    (hSafe : safeStageBEnumName d td.enumName = true)
    (hEnAnyD : enums.any (·.name == d.enumName) = true)
    {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl} {tOk : Lower.Ty}
    (hFindEd : enums.find? (·.name == td.enumName) = some ed)
    (hFindC : ed.constructors.find? (·.name == td.mkCtor) = some c)
    (hCFields : c.fields =
      if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
      else [tOk, .field, .field, .named d.enumName []])
    (hOkRep : checkStageBBoolRep enums d td.okKind tOk = true)
    (hFromFlag : fromFlagVar = true → td.hasFlag = true ∧
      ∃ flF : F, locOpt.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
        locOrig.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF))
    (hLkOkOpt : locOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkOkOrig : locOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkLoOpt : locOpt.find? (·.1 == "_c_lo") = some ("_c_lo", .field loF))
    (hLkLoOrig : locOrig.find? (·.1 == "_c_lo") = some ("_c_lo", .field loF))
    (hLkHiOpt : locOpt.find? (·.1 == "_c_hi") = some ("_c_hi", .field hiF))
    (hLkHiOrig : locOrig.find? (·.1 == "_c_hi") = some ("_c_hi", .field hiF))
    (hLkRestOpt : locOpt.find? (·.1 == "_c_rest") = some ("_c_rest", sRestOpt))
    (hLkRestOrig : locOrig.find? (·.1 == "_c_rest") = some ("_c_rest", vRestOrig))
    (hBS : ByteStreamRel hOpt restBs sRestOpt)
    (hDL : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig)
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBTagContF td fromFlagVar) hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    ∃ rOrig,
      EvalExprN wOrig d' [] locOrig (stageBTagContF td fromFlagVar) hOrig rOrig hOrig ∧
      StreamValRel d hOpt hOrig rOpt rOrig ∧
      ValHasAbsTy2 d enums closed hOpt (.enum td.enumName) rOpt := by
  obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
  have mkOutStep : ∀ {loVar hiVar : String} {loV hiV : F} {lOpt lOrig : Environment F Nat},
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      lOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF) →
      lOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF) →
      lOpt.find? (·.1 == "_c_rest") = some ("_c_rest", sRestOpt) →
      lOrig.find? (·.1 == "_c_rest") = some ("_c_rest", vRestOrig) →
      lOpt.find? (·.1 == loVar) = some (loVar, .field loV) →
      lOrig.find? (·.1 == loVar) = some (loVar, .field loV) →
      lOpt.find? (·.1 == hiVar) = some (hiVar, .field hiV) →
      lOrig.find? (·.1 == hiVar) = some (hiVar, .field hiV) →
      (fromFlagVar = true → td.hasFlag = true ∧
        ∃ flF : F, lOpt.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
          lOrig.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF)) →
      EvalExprN wOpt d' [] lOpt
        (.letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
         .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
         if fromFlagVar then
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
         else if td.hasFlag then
           .letValue (.bind "_c_fl0") (.literal 0) <|
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
         else
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hOpt rOpt hOpt' →
      hOpt' = hOpt ∧ ∃ rOrig,
        EvalExprN wOrig d' [] lOrig
          (.letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
           .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
           if fromFlagVar then
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
           else if td.hasFlag then
             .letValue (.bind "_c_fl0") (.literal 0) <|
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
           else
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hOrig rOrig hOrig ∧
        StreamValRel d hOpt hOrig rOpt rOrig ∧
        ValHasAbsTy2 d enums closed hOpt (.enum td.enumName) rOpt := by
    intro loVar hiVar loV hiV lOpt lOrig hlo1 hlo2 hlo3 hhi1 hhi2 hhi3
      hOkO hOkR hReO hReR hLoO hLoR hHiO hHiR hFlF evM
    obtain ⟨vOkB, h1, evOkB, evM1⟩ := Backward.evalExprN_let_bind_inv evM
    obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
      evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := enums) (closed := closed)
        hOkRep hOkO hOkR evOkB
    obtain ⟨vRW, h2, evRW, evM2⟩ := Backward.evalExprN_let_bind_inv evM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hReO]; rfl) evRW
    have hLo2O : (("_c_rest_w", sRestOpt) :: ("_c_ok_b", vOkB) :: lOpt).find? (·.1 == loVar) =
        some (loVar, .field loV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoO]
    have hLo2R : (("_c_rest_w", vRestOrig) :: ("_c_ok_b", vOkB) :: lOrig).find? (·.1 == loVar) =
        some (loVar, .field loV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoR]
    have hHi2O : (("_c_rest_w", sRestOpt) :: ("_c_ok_b", vOkB) :: lOpt).find? (·.1 == hiVar) =
        some (hiVar, .field hiV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiO]
    have hHi2R : (("_c_rest_w", vRestOrig) :: ("_c_ok_b", vOkB) :: lOrig).find? (·.1 == hiVar) =
        some (hiVar, .field hiV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiR]
    cases fromFlagVar with
    | true =>
      obtain ⟨hHasFl, flF, hFlO, hFlR⟩ := hFlF rfl
      simp only [↓reduceIte] at evM2 ⊢
      obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
      rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩
      cases hnil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hFlO]; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2O e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2O e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
      refine ⟨rfl, _,
        evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]))
          (evalExprN_construct_mk_ab
            (.cons (.var (by simp)) <| .cons (.var (by simp [hFlR])) <|
             .cons (.var hLo2R) <| .cons (.var hHi2R) <| .cons (.var (by simp)) .nil))),
        .construct hQNeD hQNeBS
          (.cons hRelOkB <| .cons (.field flF) <| .cons (.field loV) <| .cons (.field hiV) <|
           .cons (.byteList hBS hDL) .nil),
        .enum hneD hFindEd hFindC (by
          simp only [hCFields, hHasFl, ↓reduceIte, absTyOfLowerList, absTyOfLower, hEnAnyD]
          exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab flF) <|
            .cons (valHasAbsTy2_field_ab loV) <| .cons (valHasAbsTy2_field_ab hiV) <|
            .cons (.byteList hBS) .nil)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evM2 ⊢
      cases hHasFl : td.hasFlag with
      | true =>
        rw [hHasFl] at evM2
        simp only [↓reduceIte] at evM2 ⊢
        obtain ⟨vFl0, _, eFl0, evM3⟩ := Backward.evalExprN_let_bind_inv evM2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eFl0
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM3
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2O]; rfl) e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2O]; rfl) e3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
        refine ⟨rfl, _,
          evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]; rfl))
            (evalExprN_let_bind_mk_ab .literal
              (evalExprN_construct_mk_ab
                (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                 .cons (.var (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2R])) <|
                 .cons (.var (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2R])) <|
                 .cons (.var (by simp)) .nil)))),
          .construct hQNeD hQNeBS
            (.cons hRelOkB <| .cons (.field 0) <| .cons (.field loV) <| .cons (.field hiV) <|
             .cons (.byteList hBS hDL) .nil),
          .enum hneD hFindEd hFindC (by
            simp only [hCFields, hHasFl, ↓reduceIte, absTyOfLowerList, absTyOfLower, hEnAnyD]
            exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab 0) <|
              .cons (valHasAbsTy2_field_ab loV) <| .cons (valHasAbsTy2_field_ab hiV) <|
              .cons (.byteList hBS) .nil)⟩
      | false =>
        rw [hHasFl] at evM2
        simp only [Bool.false_eq_true, ↓reduceIte] at evM2 ⊢
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, hnil⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2O e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2O e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
        refine ⟨rfl, _,
          evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]))
            (evalExprN_construct_mk_ab
              (.cons (.var (by simp)) <| .cons (.var hLo2R) <|
               .cons (.var hHi2R) <| .cons (.var (by simp)) .nil))),
          .construct hQNeD hQNeBS
            (.cons hRelOkB <| .cons (.field loV) <| .cons (.field hiV) <|
             .cons (.byteList hBS hDL) .nil),
          .enum hneD hFindEd hFindC (by
            simp only [hCFields, hHasFl, Bool.false_eq_true, ↓reduceIte, absTyOfLowerList,
              absTyOfLower, hEnAnyD]
            exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab loV) <|
              .cons (valHasAbsTy2_field_ab hiV) <| .cons (.byteList hBS) .nil)⟩
  unfold stageBTagContF at evOpt ⊢
  cases hSplit : td.splitTagToU32 with
  | false =>
    rw [hSplit] at evOpt
    simp only [Bool.false_eq_true, ↓reduceIte] at evOpt ⊢
    exact mkOutStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hLkOkOpt hLkOkOrig hLkRestOpt hLkRestOrig hLkLoOpt hLkLoOrig hLkHiOpt hLkHiOrig hFromFlag evOpt
  | true =>
    rw [hSplit] at evOpt
    simp only [↓reduceIte] at evOpt ⊢
    obtain ⟨vSp, h1, bindsSp, evSp, hmSp, evRest⟩ := evalExprN_let_inv_ab evOpt
    obtain ⟨dSub, vLo', vHi', _, _, hltD, eLo, eHi, calSp⟩ := KernelPrimSpec.evalExprN_call2_inv evSp
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkLoOpt eLo
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkHiOpt eHi
    obtain ⟨rfl, lo56, hi8, _, _, _, _, rfl⟩ := hCodecC.split_56_8_to_32_32 _ _ _ _ _ calSp.toEvalFn
    obtain ⟨_, calSpOrig⟩ := hHF.split56 calSp
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
      pure, Except.pure] at hmSp
    subst hmSp
    simp only [List.cons_append, List.nil_append] at evRest
    have hFl2 : fromFlagVar = true → td.hasFlag = true ∧
        ∃ flF : F,
          (("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)) ::
           ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)) :: locOpt).find?
            (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
          (("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)) ::
           ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)) :: locOrig).find?
            (·.1 == "_c_flag") = some ("_c_flag", .field flF) := by
      intro hfr; obtain ⟨h1, flF, h2, h3⟩ := hFromFlag hfr; exact ⟨h1, flF, by simp [h2], by simp [h3]⟩
    obtain ⟨rfl, rOrig, evRestOrig, hRelR, hTyR⟩ :=
      mkOutStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [hLkOkOpt]) (by simp [hLkOkOrig])
        (by simp [hLkRestOpt]) (by simp [hLkRestOrig])
        (by simp; rfl) (by simp) (by simp; rfl) (by simp) hFl2 evRest
    have hinst : instanceName [] "IxCodec::split_56_8_to_32_32" (some []) =
        "IxCodec::split_56_8_to_32_32" := by simp [instanceName, Instance.symbol]
    have evSpOrig : EvalExprN wOrig d' [] locOrig
        (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"]) hOrig
        (.tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                 .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)]) hOrig :=
      .call hltD (.cons (.var hLkLoOrig) (.cons (.var hLkHiOrig) .nil)) (by rw [hinst]; exact calSpOrig)
    have hmSpOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
        (.tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                 .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)]) =
        .ok (some [("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)),
                   ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F))]) := by
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
    exact ⟨rfl, rOrig, .letValue evSpOrig hmSpOrig (by simpa using evRestOrig), hRelR, hTyR⟩

/-- 4. Forward wrapper for `stageBUnpackDigestF` (extracts 8-element `digestWordsVal ws` in both
`wOpt` and `wOrig` for both boxed and unboxed `DigestWordsDesc` inputs). -/

private theorem bound_call_stageB_readTag0_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {td? : Option StageBTagDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .readTag0 td? } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.readTag0 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : (.readTag0 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : (.readTag0 td? : StageBOpKind).needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .readTag0 td? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .readTag0 td? } : StageBSpec).expectedRunBody = some expBody)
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
  obtain ⟨⟨⟨hOrigPs, _⟩, _⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hCodecW hCodecC hHF ⊢
  rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons hTyS hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelS hRelNil =>
  cases hRelNil
  have hqC : qualifyName "IxCodec::read_tag0" = "IxCodec::read_tag0" := by decide
  cases td? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨rfl, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
    obtain ⟨rfl, rD, hrD, calOrig⟩ :=
      vCodec_read_tag0_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
    have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt := by
      rw [hResEq]
      have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .named d.enumName []]) =
          .tuple [.pf, .pf, .pf, .enum d.enumName] := by
        simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
      rw [hTup]
      obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag0 _ _ _ _ _ hBS calT.toEvalFn
      cases hdec : CodecPrimSpec.decodeTagN0 bs with
      | none =>
        rw [hdec] at hCRes; subst hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
          .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
      | some p =>
        rcases p with ⟨v, restBs⟩; rw [hdec] at hCRes
        obtain ⟨_, restPtr, hBSR, rfl⟩ := hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
          .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
    have hinst : instanceName [] (vCodecQual d "read_tag0") (some []) = vCodecQual d "read_tag0" := by
      simp [instanceName, Instance.symbol]
    exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
      Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
  | some td =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨rfl, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        have hCData : ∃ tOk, c.fields =
            (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
             else [tOk, .field, .field, .named d.enumName []]) ∧
            checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
          have hc := hEdMatch.2
          rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
          all_goals simp [hcf] at hc
          · cases t1 <;> cases t2 <;> simp at hc
            obtain ⟨⟨hNF, hOk⟩, rfl⟩ := hc
            exact ⟨t0, by simp [hNF], hOk⟩
          · cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
            obtain ⟨⟨hHF', hOk⟩, rfl⟩ := hc
            exact ⟨t0, by simp [hHF'], hOk⟩
        obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
        have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
          cases hk : td.okKind with
          | field => trivial
          | boolEnum bd =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hqCont := qualifyExprF_stageBTagCont (F := F) td false
          (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
        have hqLet : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (callE "IxCodec::read_tag0" [vE sNm]) (stageBTagContE td false)) =
            .letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
              (.call "IxCodec::read_tag0" (some []) [.var sNm]) (stageBTagContF td false) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
            qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
        rw [hqLet] at evRunBody
        obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
        obtain ⟨rfl, rD, hrD, calOrig⟩ :=
          vCodec_read_tag0_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
        obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag0 _ _ _ _ _ hBS calT.toEvalFn
        have hResShape : ∃ okF loF hiF restBs sRestOpt vRestOrig,
            vT = .tuple [.field okF, .field loF, .field hiF, sRestOpt] ∧
            rD = .tuple [.field okF, .field loF, .field hiF, vRestOrig] ∧
            ByteStreamRel h1 restBs sRestOpt ∧
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
          cases hdec : CodecPrimSpec.decodeTagN0 bs with
          | none =>
            rw [hdec] at hCRes; subst hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, hnil⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd]
            exact ⟨0, 0, 0, bs, _, _, rfl, rfl, hBS, r3.stream_inv_fwd fc hBS⟩
          | some p =>
            rcases p with ⟨v, restBs⟩; rw [hdec] at hCRes
            obtain ⟨_, restPtr, hBSR, rfl⟩ := hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, hnil⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd]
            exact ⟨1, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r3.stream_inv_fwd fc hBSR⟩
        obtain ⟨okF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmT; subst hmT
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
          evalExprN_stageBTagCont_fwd
            (locOrig := [("_c_ok", .field okF), ("_c_lo", .field loF), ("_c_hi", .field hiF),
                         ("_c_rest", vRestOrig), (sNm, aOrigS)])
            (okF := okF) (loF := loF) (hiF := hiF)
            (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
            hCFields hOkRep (fun h => by cases h)
            (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
        have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "read_tag0") (some []) = vCodecQual d "read_tag0" := by
          simp [instanceName, Instance.symbol]
        have hmTOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (.tuple [.field okF, .field loF, .field hiF, vRestOrig]) =
            .ok (some [("_c_ok", .field okF), ("_c_lo", .field loF), ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨rOrig, hOrig,
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
              hmTOrig (by simpa using evContOrig)),
          Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR


private theorem bound_call_stageB_readTag2_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {td? : Option StageBTagDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .readTag2 td? } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.readTag2 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : (.readTag2 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : (.readTag2 td? : StageBOpKind).needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .readTag2 td? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .readTag2 td? } : StageBSpec).expectedRunBody = some expBody)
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
  obtain ⟨⟨⟨hOrigPs, _⟩, _⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hCodecW hCodecC hHF ⊢
  rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons hTyS hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelS hRelNil =>
  cases hRelNil
  have hqC : qualifyName "IxCodec::read_tag2" = "IxCodec::read_tag2" := by decide
  cases td? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨rfl, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
    obtain ⟨rfl, rD, hrD, calOrig⟩ :=
      vCodec_read_tag2_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
    have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt := by
      rw [hResEq]
      have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .field, .named d.enumName []]) =
          .tuple [.pf, .pf, .pf, .pf, .enum d.enumName] := by
        simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
      rw [hTup]
      obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag2 _ _ _ _ _ hBS calT.toEvalFn
      cases hdec : CodecPrimSpec.decodeTagN2 bs with
      | none =>
        rw [hdec] at hCRes; subst hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
          .cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
      | some p =>
        rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
        obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
          .cons (valHasAbsTy2_field_ab _) <| .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
    have hinst : instanceName [] (vCodecQual d "read_tag2") (some []) = vCodecQual d "read_tag2" := by
      simp [instanceName, Instance.symbol]
    exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
      Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
  | some td =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨⟨rfl, hHasFl⟩, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    simp only [hHasFl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        have hCData : ∃ tOk, c.fields =
            (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
             else [tOk, .field, .field, .named d.enumName []]) ∧
            checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
          have hc := hEdMatch.2
          rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
          all_goals simp [hcf] at hc
          cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
          obtain ⟨hOk, rfl⟩ := hc
          exact ⟨t0, by simp [hHasFl], hOk⟩
        obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
        have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
          cases hk : td.okKind with
          | field => trivial
          | boolEnum bd =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hqCont := qualifyExprF_stageBTagCont (F := F) td true
          (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
        have hqLet : qualifyExprF F (.letValue
            (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (callE "IxCodec::read_tag2" [vE sNm]) (stageBTagContE td true)) =
            .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
              (.call "IxCodec::read_tag2" (some []) [.var sNm]) (stageBTagContF td true) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
            qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
        rw [hqLet] at evRunBody
        obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
        obtain ⟨rfl, rD, hrD, calOrig⟩ :=
          vCodec_read_tag2_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
        obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag2 _ _ _ _ _ hBS calT.toEvalFn
        have hResShape : ∃ okF flF loF hiF restBs sRestOpt vRestOrig,
            vT = .tuple [.field okF, .field flF, .field loF, .field hiF, sRestOpt] ∧
            rD = .tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig] ∧
            ByteStreamRel h1 restBs sRestOpt ∧
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
          cases hdec : CodecPrimSpec.decodeTagN2 bs with
          | none =>
            rw [hdec] at hCRes; subst hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
            exact ⟨0, 0, 0, 0, bs, _, _, rfl, rfl, hBS, r4.stream_inv_fwd fc hBS⟩
          | some p =>
            rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
            obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
            exact ⟨1, _, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r4.stream_inv_fwd fc hBSR⟩
        obtain ⟨okF, flF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmT; subst hmT
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
          evalExprN_stageBTagCont_fwd
            (locOrig := [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                         ("_c_hi", .field hiF), ("_c_rest", vRestOrig), (sNm, aOrigS)])
            (okF := okF) (loF := loF) (hiF := hiF)
            (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
            hCFields hOkRep (fun _ => ⟨hHasFl, flF, by simp, by simp⟩)
            (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
        have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "read_tag2") (some []) = vCodecQual d "read_tag2" := by
          simp [instanceName, Instance.symbol]
        have hmTOrig : wOrig.matchPattern [] hOrig
            (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (.tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig]) =
            .ok (some [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                       ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨rOrig, hOrig,
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
              hmTOrig (by simpa using evContOrig)),
          Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR


private theorem bound_call_stageB_readTag4_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {td? : Option StageBTagDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .readTag4 td? } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.readTag4 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : (.readTag4 td? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : (.readTag4 td? : StageBOpKind).needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .readTag4 td? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .readTag4 td? } : StageBSpec).expectedRunBody = some expBody)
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
  obtain ⟨⟨⟨hOrigPs, _⟩, _⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hCodecW hCodecC hHF ⊢
  rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons hTyS hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelS hRelNil =>
  cases hRelNil
  have hqC : qualifyName "IxCodec::read_tag4" = "IxCodec::read_tag4" := by decide
  cases td? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨rfl, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
    obtain ⟨rfl, rD, hrD, calOrig⟩ :=
      vCodec_read_tag4_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
    have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt := by
      rw [hResEq]
      have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .field, .named d.enumName []]) =
          .tuple [.pf, .pf, .pf, .pf, .enum d.enumName] := by
        simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
      rw [hTup]
      obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag4 _ _ _ _ _ hBS calT.toEvalFn
      cases hdec : CodecPrimSpec.decodeTagN4 bs with
      | none =>
        rw [hdec] at hCRes; subst hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
          .cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
      | some p =>
        rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
        obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
          .cons (valHasAbsTy2_field_ab _) <| .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
    have hinst : instanceName [] (vCodecQual d "read_tag4") (some []) = vCodecQual d "read_tag4" := by
      simp [instanceName, Instance.symbol]
    exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
      Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
  | some td =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨⟨rfl, hHasFl⟩, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    simp only [hHasFl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        have hCData : ∃ tOk, c.fields =
            (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
             else [tOk, .field, .field, .named d.enumName []]) ∧
            checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
          have hc := hEdMatch.2
          rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
          all_goals simp [hcf] at hc
          cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
          obtain ⟨hOk, rfl⟩ := hc
          exact ⟨t0, by simp [hHasFl], hOk⟩
        obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
        have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
          cases hk : td.okKind with
          | field => trivial
          | boolEnum bd =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hqCont := qualifyExprF_stageBTagCont (F := F) td true
          (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
        have hqLet : qualifyExprF F (.letValue
            (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (callE "IxCodec::read_tag4" [vE sNm]) (stageBTagContE td true)) =
            .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
              (.call "IxCodec::read_tag4" (some []) [.var sNm]) (stageBTagContF td true) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
            qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
        rw [hqLet] at evRunBody
        obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
        obtain ⟨rfl, rD, hrD, calOrig⟩ :=
          vCodec_read_tag4_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
        obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag4 _ _ _ _ _ hBS calT.toEvalFn
        have hResShape : ∃ okF flF loF hiF restBs sRestOpt vRestOrig,
            vT = .tuple [.field okF, .field flF, .field loF, .field hiF, sRestOpt] ∧
            rD = .tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig] ∧
            ByteStreamRel h1 restBs sRestOpt ∧
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
          cases hdec : CodecPrimSpec.decodeTagN4 bs with
          | none =>
            rw [hdec] at hCRes; subst hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
            exact ⟨0, 0, 0, 0, bs, _, _, rfl, rfl, hBS, r4.stream_inv_fwd fc hBS⟩
          | some p =>
            rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
            obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
            exact ⟨1, _, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r4.stream_inv_fwd fc hBSR⟩
        obtain ⟨okF, flF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmT; subst hmT
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
          evalExprN_stageBTagCont_fwd
            (locOrig := [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                         ("_c_hi", .field hiF), ("_c_rest", vRestOrig), (sNm, aOrigS)])
            (okF := okF) (loF := loF) (hiF := hiF)
            (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
            hCFields hOkRep (fun _ => ⟨hHasFl, flF, by simp, by simp⟩)
            (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
        have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "read_tag4") (some []) = vCodecQual d "read_tag4" := by
          simp [instanceName, Instance.symbol]
        have hmTOrig : wOrig.matchPattern [] hOrig
            (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
            (.tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig]) =
            .ok (some [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                       ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨rOrig, hOrig,
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
              hmTOrig (by simpa using evContOrig)),
          Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR


end StageBForwardBridge

end IxCC.AiurBackend.StreamElimStageBBridge

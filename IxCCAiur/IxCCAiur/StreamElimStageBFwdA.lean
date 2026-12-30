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
open private qualifyExprF_stageBWrapBool qualifyExprF_stageBWrapWords8 qualifyExprF_letValue_ab qualifyExprF_letE_ab qualifyExprF_callE_ab qualifyExprF_construct_ab qualifyExprF_vE_ab qualifyExprF_stageBUnpackDigest evalExprN_var_eq_ab evalExprN_let_bind_mk_ab evalExprN_let_inv_ab evalExprN_construct_inv_ab evalExprN_construct_mk_ab evalExprN_array8_vars_inv_ab evalExprN_array8_vars_mk_ab streamValRel_list_eq_fields_ab streamValRel_byteList_inv_ab streamValRel_field_inv_ab valHasAbsTy2_field_ab valHasAbsTy2_array8_fields_ab evalExprN_stageBWrapBool_fwd from IxCCAiur.StreamElimStageBFwdPrep

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_stageBWrapWords8_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {k : CodecPrimLink.Words8RepKind} {tW : Lower.Ty} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {fs : List F} {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hChk : checkStageBWords8Rep enums d k tW = true)
    (hLen8 : fs.length = 8)
    (hLkOpt : locOpt.find? (·.1 == "_c_ws") = some ("_c_ws", .tuple (fs.map .field)))
    (hLkOrig : locOrig.find? (·.1 == "_c_ws") = some ("_c_ws", .tuple (fs.map .field)))
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBWrapWords8F k "_c_ws") hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    EvalExprN wOrig d' [] locOrig (stageBWrapWords8F k "_c_ws") hOrig rOpt hOrig ∧
    StreamValRel d hOpt hOrig rOpt rOpt ∧
    ValHasAbsTy2 d enums closed hOpt (absTyOfLower enums tW) rOpt := by
  rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hLen8; done)
  cases k with
  | array8 =>
    simp only [checkStageBWords8Rep, beq_iff_eq] at hChk; subst hChk
    simp only [stageBWrapWords8F] at evOpt ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOpt
    have hRel : StreamValRel d hOpt hOrig
        (.tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field))
        (.tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) :=
      .tuple (.cons (.field f0) <| .cons (.field f1) <| .cons (.field f2) <| .cons (.field f3) <|
        .cons (.field f4) <| .cons (.field f5) <| .cons (.field f6) <| .cons (.field f7) .nil)
    exact ⟨rfl, .var hLkOrig, hRel, by simpa [absTyOfLower] using valHasAbsTy2_array8_fields_ab (d := d) (enums := enums) (closed := closed) (hOpt := hOpt) (xs := [f0, f1, f2, f3, f4, f5, f6, f7])⟩
  | digestStruct dd =>
    simp only [checkStageBWords8Rep, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hSafe, hTW⟩, hEd⟩ := hChk
    subst hTW
    obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
    cases hFindEd : enums.find? (·.name == dd.enumName) with
    | none => rw [hFindEd] at hEd; cases hEd
    | some ed =>
      rw [hFindEd] at hEd
      simp only [Bool.and_eq_true] at hEd
      have hEnAny : enums.any (·.name == dd.enumName) = true :=
        List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
      cases hFindC : ed.constructors.find? (·.name == dd.mkCtor) with
      | none => rw [hFindC] at hEd; cases hEd.2
      | some c =>
        rw [hFindC] at hEd
        have hcFields : c.fields = List.replicate 8 .field := beq_iff_eq.mp hEd.2
        unfold stageBWrapWords8F at evOpt ⊢
        have idxStep : ∀ {loc : Environment F Nat} {i : Nat} {v : SourceValue F} {h1 h2 : Heap F},
            loc.find? (·.1 == "_c_ws") =
              some ("_c_ws", .tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) →
            EvalExprN wOpt d' [] loc (.index (.var "_c_ws") i) h1 v h2 →
            h2 = h1 ∧ ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? = some v := by
          intro loc i v h1 h2 hlk e
          cases e with
          | index evV hp =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk evV
            simp only [projectValue] at hp
            cases hget : ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? with
            | none => rw [hget] at hp; cases hp
            | some x => rw [hget] at hp; simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp; exact ⟨rfl, rfl⟩
        obtain ⟨v0, _, e0, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h0⟩ := idxStep hLkOpt e0; simp at h0; subst h0
        obtain ⟨v1, _, e1, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h1⟩ := idxStep (by simp [hLkOpt]) e1; simp at h1; subst h1
        obtain ⟨v2, _, e2, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h2⟩ := idxStep (by simp [hLkOpt]) e2; simp at h2; subst h2
        obtain ⟨v3, _, e3, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h3⟩ := idxStep (by simp [hLkOpt]) e3; simp at h3; subst h3
        obtain ⟨v4, _, e4, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h4⟩ := idxStep (by simp [hLkOpt]) e4; simp at h4; subst h4
        obtain ⟨v5, _, e5, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h5⟩ := idxStep (by simp [hLkOpt]) e5; simp at h5; subst h5
        obtain ⟨v6, _, e6, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h6⟩ := idxStep (by simp [hLkOpt]) e6; simp at h6; subst h6
        obtain ⟨v7, _, e7, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h7⟩ := idxStep (by simp [hLkOpt]) e7; simp at h7; subst h7
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evOpt
        rcases ha with _ | ⟨ev0, _ | ⟨ev1, _ | ⟨ev2, _ | ⟨ev3, _ | ⟨ev4, _ | ⟨ev5, _ | ⟨ev6, _ | ⟨ev7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev5
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev6
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev7
        have mkIdx : ∀ {loc : Environment F Nat} {i : Nat} {fi : F},
            loc.find? (·.1 == "_c_ws") =
              some ("_c_ws", .tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) →
            ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? = some (.field fi) →
            EvalExprN wOrig d' [] loc (.index (.var "_c_ws") i) hOrig (.field fi) hOrig :=
          fun hlk hget => .index (.var hlk) (by simp only [projectValue]; rw [hget]; rfl)
        have evOrig : EvalExprN wOrig d' [] locOrig
            (.letValue (.bind "_c_w0") (.index (.var "_c_ws") 0) <|
             .letValue (.bind "_c_w1") (.index (.var "_c_ws") 1) <|
             .letValue (.bind "_c_w2") (.index (.var "_c_ws") 2) <|
             .letValue (.bind "_c_w3") (.index (.var "_c_ws") 3) <|
             .letValue (.bind "_c_w4") (.index (.var "_c_ws") 4) <|
             .letValue (.bind "_c_w5") (.index (.var "_c_ws") 5) <|
             .letValue (.bind "_c_w6") (.index (.var "_c_ws") 6) <|
             .letValue (.bind "_c_w7") (.index (.var "_c_ws") 7) <|
             .construct (qualified dd.enumName) (some []) dd.mkCtor
               [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
                .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"])
            hOrig (.construct (qualified dd.enumName) dd.mkCtor
              [.field f0, .field f1, .field f2, .field f3,
               .field f4, .field f5, .field f6, .field f7]) hOrig :=
          evalExprN_let_bind_mk_ab (mkIdx hLkOrig rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_construct_mk_ab
            (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) .nil)
        refine ⟨rfl, evOrig, .construct hQNeD hQNeBS
          (.cons (.field f0) <| .cons (.field f1) <| .cons (.field f2) <| .cons (.field f3) <|
           .cons (.field f4) <| .cons (.field f5) <| .cons (.field f6) <| .cons (.field f7) .nil), ?_⟩
        rw [absTyOfLower_named_of_any_ab hEnAny]
        exact .enum hneD hFindEd hFindC (by
          simp only [hcFields, List.replicate, absTyOfLowerList, absTyOfLower]
          exact .cons (valHasAbsTy2_field_ab f0) <| .cons (valHasAbsTy2_field_ab f1) <|
            .cons (valHasAbsTy2_field_ab f2) <| .cons (valHasAbsTy2_field_ab f3) <|
            .cons (valHasAbsTy2_field_ab f4) <| .cons (valHasAbsTy2_field_ab f5) <|
            .cons (valHasAbsTy2_field_ab f6) <| .cons (valHasAbsTy2_field_ab f7) .nil)

/-- 3. Forward wrapper for `stageBTagContF` (0 heap allocs, transfers optional
`IxCodec::split_56_8_to_32_32` via `hHF.split56`, preserves `StreamValRel` & `ValHasAbsTy2`). -/

private theorem evalExprN_stageBUnpackDigest_inv_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {dw : BytesPrimLink.DigestWordsDesc} {dNm : String} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {vOpt vOrig : SourceValue F}
    {kOpt kOrig : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hSafe : safeStageBEnumName d dw.enumName = true)
    (hLkOpt : locOpt.find? (·.1 == dNm) = some (dNm, vOpt))
    (hLkOrig : locOrig.find? (·.1 == dNm) = some (dNm, vOrig))
    (hRelV : StreamValRel d hOpt hOrig vOpt vOrig)
    (evOpt : EvalExprN wOpt d' [] locOpt
      (stageBUnpackDigestF dw "d" (.var dNm) kOpt) hOpt rOpt hOpt') :
    ∃ (vsOpt vsOrig : List (SourceValue F)),
      vsOpt.length = 8 ∧
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig ∧
      let bNames := (List.range 8).map fun i => s!"_bp_d_{i}"
      let arrE : Aiur.Generic.Expr F := .array (bNames.map .var)
      EvalExprN wOpt d' [] (bNames.zip vsOpt ++ locOpt) (kOpt arrE) hOpt rOpt hOpt' ∧
      (∀ (hOrig' : Heap F) (rOrig : SourceValue F),
        EvalExprN wOrig d' [] (bNames.zip vsOrig ++ locOrig) (kOrig arrE) hOrig rOrig hOrig' →
        EvalExprN wOrig d' [] locOrig (stageBUnpackDigestF dw "d" (.var dNm) kOrig) hOrig rOrig hOrig') := by
  obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
  unfold stageBUnpackDigestF at evOpt ⊢
  obtain ⟨vScr, h1, binds, armBody, evScr, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evOpt
  have hScr : h1 = hOpt ∧ ∃ vScrOrig,
      EvalExprN wOrig d' [] locOrig (if dw.boxed then .load (.var dNm) else .var dNm) hOrig vScrOrig hOrig ∧
      StreamValRel d hOpt hOrig vScr vScrOrig := by
    cases hbox : dw.boxed with
    | false =>
      rw [hbox] at evScr
      simp only [Bool.false_eq_true, ↓reduceIte] at evScr ⊢
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evScr
      exact ⟨rfl, vOrig, .var hLkOrig, hRelV⟩
    | true =>
      rw [hbox] at evScr
      simp only [↓reduceIte] at evScr ⊢
      cases evScr with
      | load evP hgetOpt =>
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evP
        cases hRelV with
        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hgetOpt
        | ptr _ _ hgetO' hgetR' htyO htyR hRelU =>
          simp [loadValue, hgetO', htyO, bind, Except.bind, pure, Except.pure] at hgetOpt
          subst hgetOpt
          exact ⟨rfl, _, .load (.var hLkOrig)
            (by simp [loadValue, hgetR', htyR, bind, Except.bind, pure, Except.pure]), hRelU⟩
        | byteList hbs _ =>
          -- ByteStreamRel points to Lists::Node<$Field>, never qualified dw.enumName
          cases hbs with
          | nil hgetN | cons hgetN _ _ =>
            simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hgetOpt
            subst hgetOpt
            rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hnil⟩
            · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
                Instance.symbol, pure, Except.pure] at hm
            · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
  obtain ⟨rfl, vScrOrig, evScrOrig, hRelScr⟩ := hScr
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hnil⟩
  · have hctor : constructorName [] (.named (qualified dw.enumName) []) = qualified dw.enumName := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    cases vScr with
    | field _ | ptr _ _ | tuple _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | construct ty ctor xsOpt =>
      simp only [World.matchPattern, matchPatternWith, hctor] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, hLenEq⟩
        have hRelCons : ∃ xsOrig, vScrOrig = .construct (qualified dw.enumName) dw.ctorName xsOrig ∧
            List.Forall₂ (StreamValRel d h1 hOrig) xsOpt xsOrig := by
          cases hRelScr with
          | construct _ _ hfl => exact ⟨_, rfl, hfl⟩
          | byteList hbs _ => cases hbs
        obtain ⟨xsOrig, rfl, hflXs⟩ := hRelCons
        have hB8 : ((List.range 8).map fun i => s!"_bp_{"d"}_{i}") =
            ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
        rw [hB8] at hm hLenEq
        rcases xsOpt with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLenEq; done)
        simp only [List.map] at hm
        simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
        subst hm
        have hB8' : ((List.range 8).map fun i => s!"_bp_d_{i}") =
            ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
        have hlenOrig : xsOrig.length = 8 := hflXs.length_eq.symm
        rcases xsOrig with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hlenOrig; done)
        refine ⟨[x0, x1, x2, x3, x4, x5, x6, x7], [y0, y1, y2, y3, y4, y5, y6, y7], rfl, hflXs,
          by rw [hB8] at evArm; rw [hB8']; simpa using evArm, ?_⟩
        intro hOrig' rOrig evBodyOrig
        have hselOrig : SourceSemantics.selectArm wOrig [] hOrig
            (.construct (qualified dw.enumName) dw.ctorName [y0, y1, y2, y3, y4, y5, y6, y7])
            [ (.construct (.named (qualified dw.enumName) []) dw.ctorName
                (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map .bind),
               kOrig (.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map .var))) ] =
            .ok (some ((((List.range 8).map fun i => s!"_bp_d_{i}").zip
                [y0, y1, y2, y3, y4, y5, y6, y7]),
              kOrig (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)))) := by
          rw [hB8, hB8']
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
            matchListWith, bind, Except.bind, pure, Except.pure]
        exact .matchValue evScrOrig hselOrig evBodyOrig
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-- 5. Shape lemma for `IxCodec::skip_bytes_n` on arbitrary `x : F` (no `n < natLimit` needed):
recovers `h' = h` and `r = .tuple [.field okF, sRes]` with `ByteStreamRel h bsRes sRes`. -/

private theorem bound_call_stageB_digestToStream_ab
    {s : Generic.Source F}
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {dw : BytesPrimLink.DigestWordsDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .digestToStream dw } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hBytesC : (.digestToStream dw : StageBOpKind).needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .digestToStream dw } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .digestToStream dw } : StageBSpec).expectedRunBody = some expBody)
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
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hBytesC ⊢
  rcases hFP : f.params with _ | ⟨⟨dNm, dT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  simp only [Option.some.injEq] at hExp; subst hExp
  obtain ⟨hDigChk, hResEq⟩ := hSigMatch
  have hSafeDw : safeStageBEnumName d dw.enumName = true := by
    unfold checkStageBDigestIn at hDigChk; simp only [Bool.and_eq_true] at hDigChk; exact hDigChk.1.1
  obtain ⟨_, hNoColDw, _, _⟩ := safeStageBEnumName_parts_ab hSafeDw
  have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOpt0, _ | _⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrig0, _ | _⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons _ hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRel0 hRelNil =>
  cases hRelNil
  have hqBody := qualifyExprF_stageBUnpackDigest (F := F) dw "d" (vE dNm)
    (fun ed => callE "BytesPrim::digest_to_stream" [ed]) hNoColDw
  have hqCall : qualifyExprF F (callE "BytesPrim::digest_to_stream"
      [.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map vE)]) =
      .call "BytesPrim::digest_to_stream" (some [])
        [.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)] := by
    have hq : qualifyName "BytesPrim::digest_to_stream" = "BytesPrim::digest_to_stream" := by decide
    simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      List.range_succ, List.range_zero, hq]; decide
  rw [hqBody, qualifyExprF_vE_ab, hqCall] at evRunBody
  obtain ⟨vsOpt, vsOrig, hLen8, hflVs, evCallOpt, mkOrig⟩ :=
    evalExprN_stageBUnpackDigest_inv_fwd (wOrig := wOrig) (dNm := dNm)
      (locOpt := [(dNm, aOpt0)]) (locOrig := [(dNm, aOrig0)])
      (kOrig := fun ed => vPrependDigest8F d ed (dataNilF d))
      hSafeDw (by simp) (by simp) hRel0 evRunBody
  rcases vsOpt with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hLen8; done)
  obtain ⟨dSub, vArr, hArr, hltD, evArr, calB⟩ := KernelPrimSpec.evalExprN_call1_inv evCallOpt
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
  obtain ⟨rfl, rfl⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  obtain ⟨extOpt, ws, hWsEq, hBSOut⟩ := (hBytesC rfl).digest_to_stream calB.toEvalFn
  have hVsOptEq : [v0, v1, v2, v3, v4, v5, v6, v7] = ws.toList.map (fun w => .field (w.toNat : F)) := by
    simpa [BytesPrimSpec.digestWordsVal] using Value.tuple.inj hWsEq
  have hVsOrigEq : vsOrig = ws.toList.map (fun w => .field (w.toNat : F)) := by
    have h := streamValRel_list_eq_fields_ab (fs := ws.toList.map fun w => (w.toNat : F)) hflVs
      (by simpa [List.map_map, Function.comp_def] using hVsOptEq)
    simpa [List.map_map, Function.comp_def] using h
  have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
  have hBSApp : ByteStreamRel hOpt' ((Blake3.Pure.cvBytes ws).toList ++ []) rOpt := by
    simpa using hBSOut
  have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
  have evArrOrig : EvalExprN wOrig d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig ++ [(dNm, aOrig0)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var))
      hOrig (BytesPrimSpec.digestWordsVal ws) hOrig := by
    rw [hVsOrigEq]
    rcases hwl : ws.toList with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (have := congrArg List.length hwl; simp at this; done)
    simpa [BytesPrimSpec.digestWordsVal, hwl, List.range_succ, List.range_zero, List.zip] using
      evalExprN_array8_vars_mk_ab (w := wOrig) (d := d')
        (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)
  obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
    evalExprN_vPrependDigest8F_fwd_shadow hDepthPos hTypedOrig hU8Orig evArrOrig hBSApp
      (fun locExt _ => evalExprN_construct_mk_ab .nil) .nil hshOpt'
  have hDLOut' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig'
      (Blake3.Pure.cvBytes ws).toList vOutD := by simpa using hDLOut
  refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) (mkOrig hOrig' vOutD evPrepOrig),
    extOpt, extOrig, .byteList hBSOut hDLOut', ?_, hsh'⟩
  rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
  exact .byteList hBSOut


private theorem bound_call_stageB_prependDigest_ab
    {s : Generic.Source F}
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {dw : BytesPrimLink.DigestWordsDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .prependDigest dw } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hBytesC : (.prependDigest dw : StageBOpKind).needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .prependDigest dw } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .prependDigest dw } : StageBSpec).expectedRunBody = some expBody)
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
  obtain ⟨⟨⟨hOrigPs, hSafePs⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hSafePs hNodupPs hBytesC ⊢
  rcases hFP : f.params with _ | ⟨⟨dNm, dT⟩, _ | ⟨⟨tNm, tT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  simp only [Option.some.injEq] at hExp; subst hExp
  obtain ⟨⟨hDigChk, hTT⟩, hResEq⟩ := hSigMatch
  subst hTT
  have hSafeDw : safeStageBEnumName d dw.enumName = true := by
    unfold checkStageBDigestIn at hDigChk; simp only [Bool.and_eq_true] at hDigChk; exact hDigChk.1.1
  obtain ⟨_, hNoColDw, _, _⟩ := safeStageBEnumName_parts_ab hSafeDw
  have hNeDT : dNm ≠ tNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
  have hSafeT : safeStageBParamName tNm = true := by
    simp only [List.all_cons, Bool.and_eq_true] at hSafePs; exact hSafePs.2.1
  have hNotBpT : strHasPrefix "_bp_" tNm = false := by
    unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
    exact hSafeT.1.1.2
  have hNotSbT : strHasPrefix "_sb_" tNm = false := by
    unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
    exact hSafeT.1.1.1
  have hNeBp : ∀ sfx : String, tNm ≠ "_bp_d_" ++ sfx := fun sfx heq => by
    subst heq
    have : strHasPrefix "_bp_" ("_bp_d_" ++ sfx) = true := by
      unfold strHasPrefix; simp [String.toList_append]
    rw [this] at hNotBpT; cases hNotBpT
  have hBp0 : "_bp_d_0" ≠ tNm := Ne.symm (hNeBp "0")
  have hBp1 : "_bp_d_1" ≠ tNm := Ne.symm (hNeBp "1")
  have hBp2 : "_bp_d_2" ≠ tNm := Ne.symm (hNeBp "2")
  have hBp3 : "_bp_d_3" ≠ tNm := Ne.symm (hNeBp "3")
  have hBp4 : "_bp_d_4" ≠ tNm := Ne.symm (hNeBp "4")
  have hBp5 : "_bp_d_5" ≠ tNm := Ne.symm (hNeBp "5")
  have hBp6 : "_bp_d_6" ≠ tNm := Ne.symm (hNeBp "6")
  have hBp7 : "_bp_d_7" ≠ tNm := Ne.symm (hNeBp "7")
  have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOpt0, _ | ⟨aOptT, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrig0, _ | ⟨aOrigT, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons _ hTy1 =>
  cases hTy1 with | cons hTyT hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRel0 hRel1 =>
  cases hRel1 with | cons hRelT hRelNil =>
  cases hRelNil
  rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyT
  obtain ⟨tailBs, hBSTail, hDLTail⟩ := streamValRel_byteList_inv_ab hRelT hTyT
  have hqBody := qualifyExprF_stageBUnpackDigest (F := F) dw "d" (vE dNm)
    (fun ed => callE "BytesPrim::prepend_digest" [ed, vE tNm]) hNoColDw
  have hqCall : qualifyExprF F (callE "BytesPrim::prepend_digest"
      [.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map vE), vE tNm]) =
      .call "BytesPrim::prepend_digest" (some [])
        [.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var), .var tNm] := by
    have hq : qualifyName "BytesPrim::prepend_digest" = "BytesPrim::prepend_digest" := by decide
    simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      List.range_succ, List.range_zero, hq]; decide
  rw [hqBody, qualifyExprF_vE_ab, hqCall] at evRunBody
  obtain ⟨vsOpt, vsOrig, hLen8, hflVs, evCallOpt, mkOrig⟩ :=
    evalExprN_stageBUnpackDigest_inv_fwd (wOrig := wOrig) (dNm := dNm)
      (locOpt := [(dNm, aOpt0), (tNm, aOptT)]) (locOrig := [(dNm, aOrig0), (tNm, aOrigT)])
      (kOrig := fun ed => vPrependDigest8F d ed (.var tNm))
      hSafeDw (by simp) (by simp) hRel0 evRunBody
  rcases vsOpt with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hLen8; done)
  obtain ⟨dSub, vArr, vTl', _, _, hltD, evArr, evTl, calB⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evCallOpt
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr evTl
  obtain ⟨rfl, rfl⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  have hLkTOpt : (("_bp_d_0", v0) :: ("_bp_d_1", v1) :: ("_bp_d_2", v2) :: ("_bp_d_3", v3) ::
      ("_bp_d_4", v4) :: ("_bp_d_5", v5) :: ("_bp_d_6", v6) :: ("_bp_d_7", v7) ::
      [(dNm, aOpt0), (tNm, aOptT)]).find? (·.1 == tNm) = some (tNm, aOptT) := by
    simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkTOpt evTl
  obtain ⟨extOpt, ws, hWsEq, hBSOut⟩ := (hBytesC rfl).prepend_digest hBSTail calB.toEvalFn
  have hVsOptEq : [v0, v1, v2, v3, v4, v5, v6, v7] = ws.toList.map (fun w => .field (w.toNat : F)) := by
    simpa [BytesPrimSpec.digestWordsVal] using Value.tuple.inj hWsEq
  have hVsOrigEq : vsOrig = ws.toList.map (fun w => .field (w.toNat : F)) := by
    have h := streamValRel_list_eq_fields_ab (fs := ws.toList.map fun w => (w.toNat : F)) hflVs
      (by simpa [List.map_map, Function.comp_def] using hVsOptEq)
    simpa [List.map_map, Function.comp_def] using h
  have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
  have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
  rcases hwl : ws.toList with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := congrArg List.length hwl; simp at this; done)
  have evArrOrig : EvalExprN wOrig d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig ++ [(dNm, aOrig0), (tNm, aOrigT)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var))
      hOrig (BytesPrimSpec.digestWordsVal ws) hOrig := by
    rw [hVsOrigEq]
    simpa [BytesPrimSpec.digestWordsVal, hwl, List.range_succ, List.range_zero, List.zip] using
      evalExprN_array8_vars_mk_ab (w := wOrig) (d := d')
        (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)
  have hLkTOrig : ((((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig) ++ [(dNm, aOrig0), (tNm, aOrigT)]).find?
      (·.1 == tNm) = some (tNm, aOrigT) := by
    have hB8 : ((List.range 8).map fun i => s!"_bp_d_{i}") =
        ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
    rw [hB8, hVsOrigEq, hwl]
    simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
  obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
    evalExprN_vPrependDigest8F_fwd_shadow hDepthPos hTypedOrig hU8Orig evArrOrig hBSOut
      (fun locExt hpres => .var (by rw [hpres tNm (by simp [hNotSbT])]; exact hLkTOrig))
      hDLTail hshOpt'
  refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) (mkOrig hOrig' vOutD evPrepOrig),
    extOpt, extOrig, .byteList hBSOut hDLOut, ?_, hsh'⟩
  rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
  exact .byteList hBSOut


private theorem bound_call_stageB_writeU32Le_ab
    {s : Generic.Source F}
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String}
    {f : Fn} {expBody : Lower.Expr}
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .writeU32Le } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hCodecC : (.writeU32Le : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .writeU32Le } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .writeU32Le } : StageBSpec).expectedRunBody = some expBody)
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
  obtain ⟨⟨⟨hOrigPs, hSafePs⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hSafePs hNodupPs hCodecC ⊢
  rcases hFP : f.params with _ | ⟨⟨wNm, wT⟩, _ | ⟨⟨tNm, tT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
  rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
  subst hOrigPs
  simp only [Option.some.injEq] at hExp; subst hExp
  obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
  have hNeWT : wNm ≠ tNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
  have hSafeT : safeStageBParamName tNm = true := by
    simp only [List.all_cons, Bool.and_eq_true] at hSafePs; exact hSafePs.2.1
  have hNotSbT : strHasPrefix "_sb_" tNm = false := by
    unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
    exact hSafeT.1.1.1
  have hTNeSb : ∀ sfx : String, tNm ≠ "_sb_u32" ++ sfx := by
    intro sfx heq; subst heq
    have : strHasPrefix "_sb_" ("_sb_u32" ++ sfx) = true := by
      unfold strHasPrefix; simp [String.toList_append]
    rw [this] at hNotSbT; cases hNotSbT
  have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
  have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
  rcases argsOpt with _ | ⟨aOptW, _ | ⟨aOptT, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
  rcases argsOrig with _ | ⟨aOrigW, _ | ⟨aOrigT, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
  cases hTyArgs with | cons _ hTy1 =>
  cases hTy1 with | cons hTyT hTyNil =>
  cases hTyNil
  cases hRelArgs with | cons hRelW hRel1 =>
  cases hRel1 with | cons hRelT hRelNil =>
  cases hRelNil
  rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyT
  obtain ⟨tailBs, hBSTail, hDLTail⟩ := streamValRel_byteList_inv_ab hRelT hTyT
  have hqCall : qualifyExprF F (callE "IxCodec::write_u32_le" [vE wNm, vE tNm]) =
      .call "IxCodec::write_u32_le" (some []) [.var wNm, .var tNm] := by
    have hq : qualifyName "IxCodec::write_u32_le" = "IxCodec::write_u32_le" := by decide
    simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq]
  rw [hqCall] at evRunBody
  obtain ⟨dSub, vW', vTl', _, _, hltD, evW, evTl, calW⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evRunBody
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evW
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeWT]; rfl) evTl
  obtain ⟨n, hnLt, hWEq, extOpt, hBSOut⟩ := (hCodecC rfl).write_u32_le _ _ _ _ _ _ hBSTail calW.toEvalFn
  have hWOrigEq := streamValRel_field_inv_ab hRelW hWEq
  subst hWEq; subst hWOrigEq
  have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
  have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
  have h0 : "_sb_u32_0" ≠ tNm := Ne.symm (hTNeSb "_0")
  have h1 : "_sb_u32_1" ≠ tNm := Ne.symm (hTNeSb "_1")
  have h2 : "_sb_u32_2" ≠ tNm := Ne.symm (hTNeSb "_2")
  have h3 : "_sb_u32_3" ≠ tNm := Ne.symm (hTNeSb "_3")
  have hw : "_sb_u32_w" ≠ tNm := Ne.symm (hTNeSb "_w")
  obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
    evalExprN_vPrependWord4F_fwd_shadow (pfx := "_sb_u32")
      (locD := [(wNm, .field (n : F)), (tNm, aOrigT)])
      (wExpr := .var wNm) (tailExpr := .var tNm) hDepthPos hTypedOrig hU8Orig hnLt
      (.var (by simp)) hBSOut
      (.var (by simp [h0, h1, h2, h3, hw, hNeWT]))
      hDLTail hshOpt'
  refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) evPrepOrig,
    extOpt, extOrig, .byteList hBSOut hDLOut, ?_, hsh'⟩
  rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
  exact .byteList hBSOut


private theorem bound_call_stageB_readAddr32_ab
    (fc : FieldCompatible F)
    {wOpt wOrig : World F}
    {lpOrig : LoweredProgram}
    {d : DataByteListDesc} {closed : List String}
    {fnNm : String} {ps : List String} {ad? : Option StageBAddrDesc}
    {f : Fn} {expBody : Lower.Expr}
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hPrepOrig : ∀ args, args.length = ps.length → wOrig.prepare (qualified fnNm) args = .ok ([], ps.zip args, ({ fnName := fnNm, params := ps, kind := .readAddr32 ad? } : StageBSpec).virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hCodecW : (.readAddr32 ad? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : (.readAddr32 ad? : StageBOpKind).needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hOrigMatch : checkStageBOrigSig lpOrig.program.enums d ({ fnName := fnNm, params := ps, kind := .readAddr32 ad? } : StageBSpec) f = true)
    (hExp : ({ fnName := fnNm, params := ps, kind := .readAddr32 ad? } : StageBSpec).expectedRunBody = some expBody)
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
  dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs evRunBody hCodecW hCodecC ⊢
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
  have hqC : qualifyName "IxCodec::read_addr32" = "IxCodec::read_addr32" := by decide
  cases ad? with
  | none =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨rfl, hResEq⟩ := hSigMatch
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
    obtain ⟨dSub, vS', _, hltD, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
    obtain ⟨rfl, rD, hrD, calOrig⟩ :=
      vCodec_read_addr32_fwd fc hNeCtor (hCodecW rfl) hU8Orig hVCOrig hBS hDL calA
    have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt := by
      rw [hResEq]
      have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .array .field 8, .named d.enumName []]) =
          .tuple [.pf, .pf, .enum d.enumName] := by
        simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
      rw [hTup]
      obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_addr32 _ _ _ _ _ hBS calA.toEvalFn
      cases hdec : CodecPrimSpec.decodeAddr32 bs with
      | none =>
        rw [hdec] at hCRes; subst hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 0) <|
          .cons (by simpa [List.replicate] using valHasAbsTy2_array8_fields_ab (d := d) (enums := lpOrig.program.enums) (closed := closed) (hOpt := hOpt') (xs := List.replicate 8 (0 : F))) <|
          .cons (.byteList hBS) .nil)
      | some p =>
        rcases p with ⟨ws, restBs⟩; rw [hdec] at hCRes
        obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
        exact .tuple (.cons (valHasAbsTy2_field_ab 1) <|
          .cons valHasAbsTy2_array8_fields_ab <|
          .cons (.byteList hBSR) .nil)
    have hinst : instanceName [] (vCodecQual d "read_addr32") (some []) = vCodecQual d "read_addr32" := by
      simp [instanceName, Instance.symbol]
    exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
      Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
  | some ad =>
    simp only [Option.some.injEq] at hExp; subst hExp
    simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
    obtain ⟨⟨⟨rfl, hSafeAd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
    obtain ⟨hneAd, hNoColAd, hQAdNeD, hQAdNeBS⟩ := safeStageBEnumName_parts_ab hSafeAd
    rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
    obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
    cases hFindEd : lpOrig.program.enums.find? (·.name == ad.enumName) with
    | none => rw [hFindEd] at hEdMatch; cases hEdMatch
    | some ed =>
      rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
      cases hFindC : ed.constructors.find? (·.name == ad.mkCtor) with
      | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
      | some c =>
        rw [hFindC] at hEdMatch
        rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tW, _ | ⟨tR, _ | _⟩⟩⟩
        all_goals simp [hcf] at hEdMatch
        obtain ⟨⟨hOkRep, hWRep⟩, rfl⟩ := hEdMatch.2
        have hnoOk : match ad.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
          cases hk : ad.okKind with
          | field => trivial
          | boolEnum bd =>
            rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
            exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
        have hnoW : match ad.wordsKind with | .array8 => True | .digestStruct dd => hasDoubleColon dd.enumName.toList = false := by
          cases hk : ad.wordsKind with
          | array8 => trivial
          | digestStruct dd =>
            rw [hk] at hWRep; unfold checkStageBWords8Rep at hWRep; simp only [Bool.and_eq_true] at hWRep
            exact (safeStageBEnumName_parts_ab hWRep.1.1).2.1
        have hqOk := qualifyExprF_stageBWrapBool (F := F) ad.okKind (vE "_c_ok") hnoOk
        rw [qualifyExprF_vE_ab] at hqOk
        have hqW := qualifyExprF_stageBWrapWords8 (F := F) ad.wordsKind "_c_ws" hnoW
        have hqAd := qualifyName_eq_qualified_of_noColon_ab hNoColAd
        have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
            (callE "IxCodec::read_addr32" [vE sNm]) <|
            letE "_c_ok_b" (stageBWrapBoolE ad.okKind (vE "_c_ok")) <|
            letE "_c_ws_w" (stageBWrapWords8E ad.wordsKind "_c_ws") <|
            letE "_c_rest_w" (vE "_c_rest") <|
            .construct ad.enumName (some []) ad.mkCtor [vE "_c_ok_b", vE "_c_ws_w", vE "_c_rest_w"]) =
            (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
              (.call "IxCodec::read_addr32" (some []) [.var sNm]) <|
            .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
            .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
            .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
            .construct (qualified ad.enumName) (some []) ad.mkCtor
              [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]) := by
          simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
            qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
            Aiur.Generic.Pattern.map, List.map, hqC, hqAd, hqOk, hqW]
        rw [hqBody] at evRunBody
        obtain ⟨vA, h1, bindsA, evA, hmA, evCont⟩ := evalExprN_let_inv_ab evRunBody
        obtain ⟨dSub, vS', _, hltD, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evA
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
        obtain ⟨rfl, rD, hrD, calOrig⟩ :=
          vCodec_read_addr32_fwd fc hNeCtor (hCodecW rfl) hU8Orig hVCOrig hBS hDL calA
        obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_addr32 _ _ _ _ _ hBS calA.toEvalFn
        have hResShape : ∃ (okF : F) (fs : List F) (restBs : List UInt8)
            (sRestOpt vRestOrig : SourceValue F),
            fs.length = 8 ∧
            vA = .tuple [.field okF, .tuple (fs.map .field), sRestOpt] ∧
            rD = .tuple [.field okF, .tuple (fs.map .field), vRestOrig] ∧
            ByteStreamRel h1 restBs sRestOpt ∧
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
          have hRelFs : ∀ {fs : List F} {uD : SourceValue F},
              CodecValRel d h1 hOrig (.tuple (fs.map .field)) uD → uD = .tuple (fs.map .field) := by
            intro fs uD h
            exact (codecValRel_eq_of_fieldOnly_left (by simp [valIsFieldOnly, List.map_map]) h).symm
          cases hdec : CodecPrimSpec.decodeAddr32 bs with
          | none =>
            rw [hdec] at hCRes; subst hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, hnil⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd]
            have hrep : List.replicate 8 (Value.field (0 : F) : SourceValue F) =
                (List.replicate 8 (0 : F)).map Value.field := by simp [List.replicate]
            rw [hrep] at r1 ⊢
            rw [hRelFs r1]
            exact ⟨0, List.replicate 8 0, bs, _, _, rfl, rfl, rfl, hBS, r2.stream_inv_fwd fc hBS⟩
          | some p =>
            rcases p with ⟨ws, restBs⟩; rw [hdec] at hCRes
            obtain ⟨hlenW, _, restPtr, hBSR, rfl⟩ := hCRes
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, hnil⟩⟩⟩; cases hnil
            rw [r0.field_inv_fwd]
            rw [hRelFs r1]
            exact ⟨1, _, restBs, restPtr, _, by simpa using hlenW,
              rfl, rfl, hBSR, r2.stream_inv_fwd fc hBSR⟩
        obtain ⟨okF, fs, restBs, sRestOpt, vRestOrig, hLenFs, rfl, rfl, hBSR, hDLR⟩ := hResShape
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmA; subst hmA
        simp only [List.cons_append, List.nil_append] at evCont
        obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
        obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
          evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
            (closed := closed)
            (locOrig := [("_c_ok", .field okF), ("_c_ws", .tuple (fs.map .field)),
                         ("_c_rest", vRestOrig), (sNm, aOrigS)])
            (okF := okF) hOkRep (by simp) (by simp) evOkB
        obtain ⟨vWsW, _, evWsW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
        obtain ⟨rfl, evWsWOrig, hRelWsW, hTyWsW⟩ :=
          evalExprN_stageBWrapWords8_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
            (closed := closed)
            (locOrig := [("_c_ok_b", vOkB), ("_c_ok", .field okF),
                         ("_c_ws", .tuple (fs.map .field)), ("_c_rest", vRestOrig), (sNm, aOrigS)])
            (fs := fs) hWRep hLenFs (by simp) (by simp) evWsW
        obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
        obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
        rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
        have hEnAnyAd : lpOrig.program.enums.any (·.name == ad.enumName) = true :=
          List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
        have hinst : instanceName [] (vCodecQual d "read_addr32") (some []) = vCodecQual d "read_addr32" := by
          simp [instanceName, Instance.symbol]
        have hmAOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
            (.tuple [.field okF, .tuple (fs.map .field), vRestOrig]) =
            .ok (some [("_c_ok", .field okF), ("_c_ws", .tuple (fs.map .field)), ("_c_rest", vRestOrig)]) := by
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
        refine ⟨.construct (qualified ad.enumName) ad.mkCtor [vOkB, vWsW, vRestOrig], hOrig,
          EvalFnN.intro (hPrepOrig _ rfl)
            (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)) hmAOrig
              (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                (evalExprN_let_bind_mk_ab (by simpa using evWsWOrig)
                  (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                    (evalExprN_construct_mk_ab
                      (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                       .cons (.var (by simp)) .nil)))))),
          Heap.Extends.refl _, Heap.Extends.refl _,
          .construct hQAdNeD hQAdNeBS (.cons hRelOkB <| .cons hRelWsW <| .cons (.byteList hBSR hDLR) .nil),
          ?_, hsh⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyAd]
        exact .enum hneAd hFindEd hFindC (by
          simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
          exact .cons hTyOkB <| .cons hTyWsW <| .cons (.byteList hBSR) .nil)


end StageBForwardBridge

end IxCC.AiurBackend.StreamElimStageBBridge

import IxCCAiur.StreamElimStageBSub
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

open private qualified_ne_of_ne_ab find?_eq_some_of_mem_nodup_ab absTyOfLower_named_of_any_ab qualifyName_eq_qualified_of_noColon_ab safeStageBEnumName_parts_ab from IxCCAiur.StreamElimStageBSub

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


/-! #### `qualifyExprF` Identities for Stage B Expressions -/

omit [DecidableEq F] in
private theorem qualifyExprF_stageBWrapBool (k : CodecPrimLink.BoolRepKind) (e : Lower.Expr)
    (hno : match k with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false) :
    qualifyExprF F (stageBWrapBoolE k e) = stageBWrapBoolF k (qualifyExprF F e) := by
  cases k with
  | field => rfl
  | boolEnum bd =>
    have hq := qualifyName_eq_qualified_of_noColon_ab hno
    simp [stageBWrapBoolE, stageBWrapBoolF, matchE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hq]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBWrapWords8 (k : CodecPrimLink.Words8RepKind) (wsVar : String)
    (hno : match k with | .array8 => True | .digestStruct dd => hasDoubleColon dd.enumName.toList = false) :
    qualifyExprF F (stageBWrapWords8E k wsVar) = stageBWrapWords8F k wsVar := by
  cases k with
  | array8 =>
    simp [stageBWrapWords8E, stageBWrapWords8F, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  | digestStruct dd =>
    have hq := qualifyName_eq_qualified_of_noColon_ab hno
    simp [stageBWrapWords8E, stageBWrapWords8F, letE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hq]

omit [DecidableEq F] in
private theorem qualifyExprF_letValue_ab (p : Lower.Pat) (a b : Lower.Expr) :
    qualifyExprF F (.letValue p a b) =
    .letValue (qualifyPatF F p) (qualifyExprF F a) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, qualifyPatF, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_letE_ab (nm : String) (a b : Lower.Expr) :
    qualifyExprF F (letE nm a b) =
    .letValue (.bind nm) (qualifyExprF F a) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, letE, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]

omit [DecidableEq F] in
private theorem qualifyExprF_callE_ab (nm : String) (xs : List Lower.Expr) :
    qualifyExprF F (callE nm xs) =
    .call (qualifyName nm) (some []) (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, callE, Aiur.Generic.Expr.map, List.map_map]

omit [DecidableEq F] in
private theorem qualifyExprF_construct_ab (en ctor : String) (xs : List Lower.Expr) :
    qualifyExprF F (.construct en (some []) ctor xs) =
    .construct (qualifyName en) (some []) ctor (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map]

omit [DecidableEq F] in
private theorem qualifyExprF_vE_ab (nm : String) :
    qualifyExprF F (vE nm) = .var nm := by
  simp [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_litE_ab (n : Nat) :
    qualifyExprF F (litE n) = .literal (n : F) := by
  simp [qualifyExprF, qualifyExpr, litE, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBTagCont (td : StageBTagDesc) (fromFlagVar : Bool)
    (hnoTd : hasDoubleColon td.enumName.toList = false)
    (hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false) :
    qualifyExprF F (stageBTagContE td fromFlagVar) = stageBTagContF td fromFlagVar := by
  rcases td with ⟨en, mk, hasF, okK, sp⟩
  have hqTd := qualifyName_eq_qualified_of_noColon_ab hnoTd
  have hqSp : qualifyName "IxCodec::split_56_8_to_32_32" = "IxCodec::split_56_8_to_32_32" := by decide
  have hOk := qualifyExprF_stageBWrapBool (F := F) okK (vE "_c_ok") hnoOk
  rw [qualifyExprF_vE_ab] at hOk
  unfold stageBTagContE stageBTagContF
  cases sp <;> cases fromFlagVar <;> cases hasF <;>
    simp [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
      qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyExprF_litE_ab,
      qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqTd, hqSp, hOk]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBUnpackDigest (dw : BytesPrimLink.DigestWordsDesc)
    (pfx : String) (e : Lower.Expr) (k : Lower.Expr → Lower.Expr)
    (hnoDw : hasDoubleColon dw.enumName.toList = false) :
    qualifyExprF F (stageBUnpackDigestE dw pfx e k) =
      stageBUnpackDigestF dw pfx (qualifyExprF F e)
        (fun _ => qualifyExprF F (k (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map vE)))) := by
  have hqDw := qualifyName_eq_qualified_of_noColon_ab hnoDw
  unfold stageBUnpackDigestE stageBUnpackDigestF
  cases dw.boxed <;>
    simp [matchE, qualifyExprF, qualifyExpr, qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, List.range_succ, List.range_zero, hqDw]

/-! #### Pure Value / Pattern Helpers for Forward Stage B Bridge -/

private theorem evalExprN_var_eq_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : loc.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN w d [] loc (.var nm) h r h') :
    h = h' ∧ v = r := by
  obtain ⟨hlk', rfl⟩ := Backward.evalExprN_var_inv ev
  rw [hf] at hlk'; injection hlk' with hEq
  exact ⟨rfl, (Prod.mk.inj hEq).2⟩

private theorem evalExprN_let_bind_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {e body : Aiur.Generic.Expr F} {v r : SourceValue F} {h h1 h2 : Heap F}
    (ev1 : EvalExprN w d [] loc e h v h1)
    (ev2 : EvalExprN w d [] ((nm, v) :: loc) body h1 r h2) :
    EvalExprN w d [] loc (.letValue (.bind nm) e body) h r h2 :=
  .letValue ev1 (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]; rfl) ev2

private theorem evalExprN_let_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' := by
  cases ev with
  | letValue ev1 hm ev2 => exact ⟨_, _, _, ev1, hm, ev2⟩

private theorem evalExprN_construct_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.construct ty (some []) ctor es) h r h') :
    ∃ vs, EvalArgsN w d [] loc es h vs h' ∧ r = .construct ty ctor vs := by
  cases ev with
  | construct ha =>
    have hinst : instanceName [] ty (some []) = ty := by simp [instanceName, Instance.symbol]
    rw [hinst]
    exact ⟨_, ha, rfl⟩

private theorem evalExprN_construct_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    (ha : EvalArgsN w d [] loc es h vs h') :
    EvalExprN w d [] loc (.construct ty (some []) ctor es) h (.construct ty ctor vs) h' := by
  have hinst : instanceName [] ty (some []) = ty := by simp [instanceName, Instance.symbol]
  have h := EvalExprN.construct (name := ty) (typeArgs := some []) (ctor := ctor) ha
  rwa [hinst] at h

private theorem evalExprN_array8_vars_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7))
    (ev : EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7]) h r h') :
    h' = h ∧ r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array ha =>
    rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h0 e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h1 e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h2 e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h3 e3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h4 e4
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h5 e5
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h6 e6
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h7 e7
    exact ⟨rfl, rfl⟩

private theorem evalExprN_array8_vars_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F} {h : Heap F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7)) :
    EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) h :=
  .array (.cons (.var h0) <| .cons (.var h1) <| .cons (.var h2) <| .cons (.var h3) <|
    .cons (.var h4) <| .cons (.var h5) <| .cons (.var h6) <| .cons (.var h7) .nil)

omit [DecidableEq F] in
private theorem streamValRel_list_eq_fields_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {xsOpt xsOrig : List (SourceValue F)} {fs : List F}
    (hrel : List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig)
    (heq : xsOpt = fs.map .field) :
    xsOrig = fs.map .field := by
  subst heq
  induction fs generalizing xsOrig with
  | nil => cases hrel; rfl
  | cons f rest ih =>
    cases hrel with
    | cons hd tl =>
      cases hd with
      | field => exact congrArg (Value.field f :: ·) (ih tl)
      | byteList hbs _ => cases hbs

omit [DecidableEq F] in
private theorem streamValRel_byteList_inv_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hrel : StreamValRel d hOpt hOrig vOpt vOrig)
    (hty : ValHasAbsTy2 d enums closed hOpt (.enum d.enumName) vOpt) :
    ∃ bs, ByteStreamRel hOpt bs vOpt ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig := by
  have hbs : ∃ bs, ByteStreamRel hOpt bs vOpt := by
    cases hty with
    | byteList hs => exact ⟨_, hs⟩
    | noD hno _ => simp [absTyNoDClosed] at hno
    | «enum» hne _ _ _ => exact False.elim (hne rfl)
  obtain ⟨bs, hs⟩ := hbs
  cases hrel with
  | byteList hs' hd' => exact ⟨_, hs', hd'⟩
  | field => cases hs
  | tuple => cases hs
  | construct => cases hs
  | ptr hno htyEq _ _ _ _ _ =>
    cases hs with
    | nil _ | cons _ _ _ =>
      exact False.elim (rewriteCoreTy_ne_byteStreamEnum' d hno htyEq.symm)

omit [DecidableEq F] in
private theorem streamValRel_field_inv_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} {x : F}
    (hrel : StreamValRel d hOpt hOrig vOpt vOrig) (heq : vOpt = .field x) :
    vOrig = .field x := by
  subst heq
  cases hrel with
  | field => rfl
  | byteList hbs _ => cases hbs

omit [Field F] [DecidableEq F] in
private theorem streamValRel_valNoStreamOrD_field_ab {d : DataByteListDesc} {hOpt : Heap F}
    {x : F} : ValNoStreamOrD d hOpt (.field x) := .field x

omit [DecidableEq F] in
private theorem valHasAbsTy2_field_ab {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F} (x : F) :
    ValHasAbsTy2 d enums closed hOpt .pf (.field x) :=
  .noD rfl (.field x)

omit [DecidableEq F] in
private theorem valHasAbsTy2_array8_fields_ab {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {xs : List F} :
    ValHasAbsTy2 d enums closed hOpt .pf (.tuple (xs.map .field)) :=
  .noD rfl (.tuple fun v hv => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hv; exact .field f)

/-- 1. Forward wrapper for `stageBWrapBoolF` (0 heap allocs, preserves `StreamValRel` & `ValHasAbsTy2`). -/
private theorem evalExprN_stageBWrapBool_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {k : CodecPrimLink.BoolRepKind} {tOk : Lower.Ty} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {okF : F} {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hChk : checkStageBBoolRep enums d k tOk = true)
    (hLkOpt : locOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkOrig : locOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBWrapBoolF k (.var "_c_ok")) hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    EvalExprN wOrig d' [] locOrig (stageBWrapBoolF k (.var "_c_ok")) hOrig rOpt hOrig ∧
    StreamValRel d hOpt hOrig rOpt rOpt ∧
    ValHasAbsTy2 d enums closed hOpt (absTyOfLower enums tOk) rOpt := by
  cases k with
  | field =>
    simp only [checkStageBBoolRep, beq_iff_eq] at hChk; subst hChk
    simp only [stageBWrapBoolF] at evOpt ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOpt
    exact ⟨rfl, .var hLkOrig, .field okF, valHasAbsTy2_field_ab okF⟩
  | boolEnum bd =>
    simp only [checkStageBBoolRep, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hSafe, hTOk⟩, hEd⟩ := hChk
    subst hTOk
    obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
    cases hFindEd : enums.find? (·.name == bd.enumName) with
    | none => rw [hFindEd] at hEd; cases hEd
    | some ed =>
      rw [hFindEd] at hEd
      simp only [Bool.and_eq_true] at hEd
      obtain ⟨⟨_, hCF⟩, hCT⟩ := hEd
      have hEnAny : enums.any (·.name == bd.enumName) = true :=
        List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
      cases hFindF : ed.constructors.find? (·.name == bd.falseCtor) with
      | none => rw [hFindF] at hCF; cases hCF
      | some cF =>
        rw [hFindF] at hCF
        cases hFindT : ed.constructors.find? (·.name == bd.trueCtor) with
        | none => rw [hFindT] at hCT; cases hCT
        | some cT =>
          rw [hFindT] at hCT
          have hCFNil : cF.fields = [] := List.isEmpty_iff.mp hCF
          have hCTNil : cT.fields = [] := List.isEmpty_iff.mp hCT
          simp only [stageBWrapBoolF] at evOpt ⊢
          obtain ⟨vOk, h1, bs, armBody, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evOpt
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOk
          have hselOrig : SourceSemantics.selectArm wOrig [] hOrig (.field okF)
              [ (.literal 0, .construct (qualified bd.enumName) (some []) bd.falseCtor [])
              , (.wildcard, .construct (qualified bd.enumName) (some []) bd.trueCtor []) ] =
              .ok (some (bs, armBody)) := by
            simpa [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure] using hsel
          rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hselW⟩
          · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
            split at hm0
            · simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
              obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evArm
              cases ha
              refine ⟨rfl, .matchValue (.var hLkOrig) hselOrig (evalExprN_construct_mk_ab .nil),
                .construct hQNeD hQNeBS .nil, ?_⟩
              rw [absTyOfLower_named_of_any_ab hEnAny]
              exact .enum hneD hFindEd hFindF (by simp [hCFNil, absTyOfLowerList])
            · cases hm0
          · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselNil⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
              obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evArm
              cases ha
              refine ⟨rfl, .matchValue (.var hLkOrig) hselOrig (evalExprN_construct_mk_ab .nil),
                .construct hQNeD hQNeBS .nil, ?_⟩
              rw [absTyOfLower_named_of_any_ab hEnAny]
              exact .enum hneD hFindEd hFindT (by simp [hCTNil, absTyOfLowerList])
            · exact False.elim (Blake3Spec.selectArm_nil_inv hselNil)

/-- 2. Forward wrapper for `stageBWrapWords8F` (0 heap allocs, preserves `StreamValRel` & `ValHasAbsTy2`). -/

private theorem evalExprN_var_eq_ab_prep {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : loc.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN w d [] loc (.var nm) h r h') :
    h = h' ∧ v = r :=
  evalExprN_var_eq_ab hf ev

private theorem evalExprN_let_inv_ab_prep {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' :=
  evalExprN_let_inv_ab ev

private theorem evalExprN_construct_inv_ab_prep {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.construct ty (some []) ctor es) h r h') :
    ∃ vs, EvalArgsN w d [] loc es h vs h' ∧ r = .construct ty ctor vs :=
  evalExprN_construct_inv_ab ev

private theorem evalExprN_array8_vars_inv_ab_prep {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7))
    (ev : EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7]) h r h') :
    h' = h ∧ r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] :=
  evalExprN_array8_vars_inv_ab h0 h1 h2 h3 h4 h5 h6 h7 ev

end StageBForwardBridge

end IxCC.AiurBackend.StreamElimStageBBridge

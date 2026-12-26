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
private theorem skip_bytes_n_shape_ab {wS : World F}
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) :
    ∀ (dSub : Nat) {x : F} {bs : List UInt8} {sPtr rS : SourceValue F} {hS hS' : Heap F},
      ByteStreamRel hS bs sPtr →
      EvalFnN wS dSub "IxCodec::skip_bytes_n" [.field x, sPtr] hS rS hS' →
      hS' = hS ∧ ∃ (okF : F) (bsRes : List UInt8) (sRes : SourceValue F),
        ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro x bs sPtr rS hS hS' hs ev
    have hfn : WorldHasFn wS "IxCodec::skip_bytes_n" ["n", "s"]
        (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
      hCodecS.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    have hplain : isPlainExpr (elabNatExpr (F := F)
        (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
      rw [elabNatExpr, isPlainExpr_map]; rfl
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain ev
    simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, bs_b, armBody_b, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
    have popKShape : ∀ (k : Nat) (bVars : List String) (loc : Environment F Nat)
        {bs0 : List UInt8} {s0 r0 : SourceValue F} {h1 : Heap F}
        (failE contE : Aiur.Generic.Expr Nat),
        bVars.length = k →
        loc.find? (·.1 == "s") = some ("s", sPtr) →
        ByteStreamRel hS bs0 s0 →
        (∀ l1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          EvalExprN wS dSub [] l1 (elabNatExpr failE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        (∀ l1 bs1 s1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
          EvalExprN wS dSub [] l1 (elabNatExpr contE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        ∀ curVar, loc.find? (·.1 == curVar) = some (curVar, s0) →
        curVar ≠ "s" ∨ s0 = sPtr →
        ("s" ∉ bVars ∧ "s" ≠ "rest" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
        ("rest" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "rest" ≠ b ++ "_r") →
        EvalExprN wS dSub [] loc
          (elabNatExpr (CodecPrimSpec.popBytesE .field failE bVars (vE curVar) "rest" contE)) hS r0 h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes] := by
      intro k bVars
      induction bVars generalizing k with
      | nil =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 _ hCont curVar hCur _ hSFr _ evP
        simp only [CodecPrimSpec.popBytesE, letE, vE, elabNatExpr, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evP
        obtain ⟨vr, _, evV, evC⟩ := Backward.evalExprN_let_bind_inv evP
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evV
        exact hCont (("rest", s0) :: loc) bs0 s0
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hSFr.2.1), hSlk]) (by simp) hBS0 evC
      | cons b rest ihB =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 hFail hCont curVar hCur _ hSFr hRFr evP
        cases rest with
        | nil =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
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
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBR : "rest" ≠ b := fun h => hRFr.1 (h ▸ List.mem_cons_self)
                  exact hCont _ _ _
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSlk])
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]) htl evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        | cons b2 rest2 =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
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
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBRS : "s" ≠ b ++ "_r" := hSFr.2.2 b (by simp [List.dropLast])
                  have hneBB : b ≠ b ++ "_r" := by
                    intro h; have := congrArg String.length h; simp at this
                  refine ihB (b2 :: rest2).length _ failE contE rfl
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                              beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSlk])
                    htl hFail hCont (b ++ "_r")
                    (by simp [beq_eq_false_iff_ne.mpr hneBB])
                    (Or.inl (Ne.symm hneBRS))
                    ⟨fun h => hSFr.1 (List.mem_cons_of_mem _ h), hSFr.2.1,
                      fun x hx => hSFr.2.2 x (by simp [List.dropLast, hx])⟩
                    ⟨fun h => hRFr.1 (List.mem_cons_of_mem _ h),
                      fun x hx => hRFr.2 x (by simp [List.dropLast, hx])⟩
                    evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
    have hFail2 : ∀ (l1 : Environment F Nat) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 h1 hlk evF
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
      cases evF with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
    have hOk2 : ∀ (l1 : Environment F Nat) (bs1 : List UInt8) (s1 : SourceValue F) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 1, vE "rest"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 bs1 s1 h1 _ hlk hBS1 evO
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evO
      cases evO with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
    have matchLitStep : ∀ {v : SourceValue F} {c : F} {armE : Aiur.Generic.Expr F} {rest}
        {bsX armX},
        SourceSemantics.selectArm wS [] hS v ((.literal c, armE) :: rest) =
          .ok (some (bsX, armX)) →
        (bsX = [] ∧ armX = armE) ∨
        SourceSemantics.selectArm wS [] hS v rest = .ok (some (bsX, armX)) := by
      intro v c armE rest bsX armX h
      rcases Blake3Spec.selectArm_cons_inv h with ⟨hm, rfl⟩ | ⟨_, hr⟩
      · cases v with
        | field y =>
          simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
          split at hm
          · simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨hm.symm, rfl⟩
          · cases hm
        | ptr _ _ | tuple _ | construct _ _ _ =>
          simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      · exact Or.inr hr
    rcases matchLitStep hsel with ⟨rfl, rfl⟩ | hsel1
    · rw [List.nil_append] at evArm
      cases evArm with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        exact ⟨rfl, 1, bs, sPtr, hs, by simp⟩
    rcases matchLitStep hsel1 with ⟨rfl, rfl⟩ | hsel2
    · exact popKShape 1 ["b0"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel2 with ⟨rfl, rfl⟩ | hsel3
    · exact popKShape 2 ["b0", "b1"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel3 with ⟨rfl, rfl⟩ | hsel4
    · exact popKShape 3 ["b0", "b1", "b2"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel4 with ⟨rfl, rfl⟩ | hsel5
    · exact popKShape 4 ["b0", "b1", "b2", "b3"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel5 with ⟨rfl, rfl⟩ | hsel6
    · exact popKShape 5 ["b0", "b1", "b2", "b3", "b4"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel6 with ⟨rfl, rfl⟩ | hsel7
    · exact popKShape 6 ["b0", "b1", "b2", "b3", "b4", "b5"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel7 with ⟨rfl, rfl⟩ | hselW
    · exact popKShape 7 ["b0", "b1", "b2", "b3", "b4", "b5", "b6"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
      rw [List.nil_append] at evArm
      -- Recursive 8-byte step
      have hPop8 : ∀ (l : Environment F Nat),
          l.find? (·.1 == "s") = some ("s", sPtr) →
          l.find? (·.1 == "n") = some ("n", .field x) →
          EvalExprN wS dSub [] l
            (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"])
              ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8"
              (.letValue (.tuple [.bind "ok", .bind "rest"])
                (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                   (.wildcard, .tuple [litE 0, vE "s"])]))))
            hS rS hS' →
          hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
        intro l hSl hNl evP
        have hPopR8 : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs0 : List UInt8} {s0 : SourceValue F} (curVar : String),
            bVars ≠ [] →
            loc.find? (·.1 == "s") = some ("s", sPtr) →
            loc.find? (·.1 == "n") = some ("n", .field x) →
            loc.find? (·.1 == curVar) = some (curVar, s0) →
            ByteStreamRel hS bs0 s0 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
            ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
            ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
            EvalExprN wS dSub [] loc
              (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                (.letValue (.tuple [.bind "ok", .bind "rest"])
                  (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                  (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                     (.wildcard, .tuple [litE 0, vE "s"])]))))
              hS rS hS' →
            hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
          | cons b rest ihR =>
            intro loc bs0 s0 curVar _ hSl0 hNl0 hCur hBS0 hSF hNF hRF evQ
            cases rest with
            | nil =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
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
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBR : "r8" ≠ b := fun h => hRF.1 (h ▸ List.mem_cons_self)
                      simp only [callE, subE, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map] at evArmP
                      obtain ⟨vRec, hRec, bindsRec, evRec, hmRec, evMRec⟩ := evalExprN_let_inv_ab evArmP
                      obtain ⟨d1, vsub, vr8, _, _, hlt1, eSub, eR8, calRec⟩ :=
                        KernelPrimSpec.evalExprN_call2_inv evRec
                      obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl0]; rfl) eN'
                      simp only [litE, Aiur.Generic.Expr.map] at e8'
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]; rfl) eR8
                      obtain ⟨rfl, ok1, bs1, s1, hBS1, rfl⟩ := ih d1 hlt1 htl calRec
                      simp [World.matchPattern, matchPatternWith, matchListWith, bind,
                        Except.bind, pure, Except.pure] at hmRec
                      subst hmRec
                      obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ :=
                        KernelPrimSpec.evalExprN_match_inv (by simpa using evMRec)
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evOk
                      rcases matchLitStep hselM with ⟨rfl, rfl⟩ | hselMW
                      · rw [List.nil_append] at evArmM
                        cases evArmM with
                        | tuple ha =>
                          rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                          cases hnil
                          simp only [litE, Aiur.Generic.Expr.map] at e0
                          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
                          exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
                      · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hnilMW⟩
                        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                          rw [List.nil_append] at evArmM
                          cases evArmM with
                          | tuple ha =>
                            rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                            cases hnil
                            simp only [litE, Aiur.Generic.Expr.map] at e0
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSl0]; rfl) e1
                            exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
                        · exact False.elim (Blake3Spec.selectArm_nil_inv hnilMW)
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
            | cons b2 rest2 =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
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
                      exact ihR _ (b ++ "_r") (by simp)
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl0])
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl0])
                        (by simp [beq_eq_false_iff_ne.mpr hneBB])
                        htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                          fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                          fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                        evArmP
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        exact hPopR8 ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] l "s" (by simp)
          hSl hNl hSl hs (by decide) (by decide) (by decide) evP
      exact hPop8 [("n", .field x), ("s", sPtr)] (by simp) (by simp) evArm
    · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-! #### Unified Stage B `bound_call` Discharge (`bound_call_stageB_spec`) -/

set_option maxHeartbeats 800000 in
/-- **Unified Forward Stage B `bound_call` Theorem (`bound_call_stageB_spec`):**
discharges all 9 Stage B stream-typed bindings (`digest_to_stream`, `prepend_digest`,
`write_u32_le`, `read_tag0`, `read_tag2`, `read_tag4`, `read_addr32`, `read_bytes_slice`,
`skip_bytes_n` — both canonical and adapted monomorphic result structs) at exact depth
`dOrig = dOpt` (`+0` depth slack, `+0` ROM slack). -/
theorem bound_call_stageB_spec (fc : FieldCompatible F)
    {s : Generic.Source F} {wOpt wOrig : World F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {closed boundNames : List String}
    {f13Spec? : Option F13StageASpec} {sp : StageBSpec} {f : Fn}
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hHasRun : ∀ g ∈ fnsRun, WorldHasFn wOpt (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body))
    (hPrepOrig : ∀ args, args.length = sp.params.length →
      wOrig.prepare (qualified sp.fnName) args = .ok ([], sp.params.zip args, sp.virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt)
    (hCodecW : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : sp.kind.needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hSpChk : checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp = true)
    (hfMem : f ∈ lpOrig.program.functions)
    (hFnEq : f.name = sp.fnName)
    {d' : Nat} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt)
      (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evOpt : EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN wOrig d' (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  unfold checkStageBSpec at hSpChk
  simp only [Bool.and_eq_true] at hSpChk
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hOrigMatch⟩, hRunMatch⟩ := hSpChk
  have hFindOrig : lpOrig.program.functions.find? (·.name == sp.fnName) = some f := by
    rw [← hFnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hfMem
  rw [hFindOrig] at hOrigMatch
  cases hFindRun : fnsRun.find? (·.name == sp.fnName) with
  | none => rw [hFindRun] at hRunMatch; cases hRunMatch
  | some fRun =>
    rw [hFindRun] at hRunMatch
    cases hExp : sp.expectedRunBody with
    | none => rw [hExp] at hRunMatch; cases hRunMatch
    | some expBody =>
      rw [hExp] at hRunMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
      obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
      have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
      have hRunNm : fRun.name = sp.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
      have hwfRun : WorldHasFn wOpt (qualified sp.fnName) sp.params (qualifyExprF F expBody) := by
        have h := hHasRun fRun hRunMem
        rwa [hRunNm, hRunPs, hRunBody] at h
      rw [hFnEq] at evOpt ⊢
      obtain ⟨_, evRunBody⟩ := Backward.evalFnN_plain_inv hwfRun
        (by
          -- Every expectedRunBody is plain; we extract via evalFnN_inv directly below if needed
          rw [isPlainExpr_qualifyExprF]
          rcases sp with ⟨fnNm, ps, kind⟩
          dsimp only [StageBSpec.expectedRunBody] at hExp
          cases kind with
          | digestToStream dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | _⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | prependDigest dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | writeU32Le =>
            rcases ps with _ | ⟨wNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
          | readTag0 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              simp at hExp; subst hExp
              cases spT <;> cases hasF <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE, litE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readTag2 td? | readTag4 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              cases hasF <;> simp at hExp
              subst hExp
              cases spT <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readAddr32 ad? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases ad? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some ad =>
              rcases ad with ⟨en, mk, okK, wK⟩
              simp at hExp; subst hExp
              cases okK <;> cases wK <;>
                simp [stageBWrapBoolE, stageBWrapWords8E, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readBytesSlice bd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases bd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some bd =>
              rcases bd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms]
          | skipBytesN sd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases sd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some sd =>
              rcases sd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms])
        evOpt
      unfold checkStageBOrigSig at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOrigMatch
      obtain ⟨⟨⟨hOrigPs, hSafePs⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
      rcases sp with ⟨fnNm, ps, kind⟩
      dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs hSafePs hNodupPs hwfRun evRunBody hBytesC hCodecW hCodecC hHF ⊢
      -- Dispatch on all 9 `StageBOpKind`s
      cases kind with
      | digestToStream dw =>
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
      | prependDigest dw =>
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
      | writeU32Le =>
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
      | readTag0 td? =>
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
      | readTag2 td? =>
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
      | readTag4 td? =>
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
      | readAddr32 ad? =>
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
      | readBytesSlice bd? =>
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
          cases hVN : vNOpt with
          | field x =>
            rw [hVN] at hRN evS0
            have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
            exact vCodec_read_bytes_slice_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 hsh0 evS0
          | ptr _ _ | tuple _ | construct _ _ _ =>
            -- Non-field `n`: neither `vNOpt` nor `vNOrig` matches literals 0..7; both hit wildcard `_`,
            -- and if `bs.length ≥ 8`, `evalBinOp .sub vNOpt (.field 8)` fails — so `bs.length < 8`!
            have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := by rw [hVN]; intro c h; cases h
            have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
              intro c heq; subst heq; rw [hVN] at hRN
              cases hRN with | byteList _ hdl => cases hdl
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
                            cases hVN; simp [evalBinOp] at hopSub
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
      | skipBytesN sd? =>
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
        have hqC : qualifyName "IxCodec::skip_bytes_n" = "IxCodec::skip_bytes_n" := by decide
        -- Helper: forward lockstep for `IxCodec::skip_bytes_n` on ANY `vNOpt`/`vNOrig` related by `StreamValRel`
        have hSkipCall : ∀ {dSub : Nat} {vNOpt vNOrig sPtr vD rS : SourceValue F}
            {bs : List UInt8} {hS hS' hD : Heap F},
            StreamValRel d hS hD vNOpt vNOrig →
            ByteStreamRel hS bs sPtr →
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
            EvalFnN wOpt dSub "IxCodec::skip_bytes_n" [vNOpt, sPtr] hS rS hS' →
            hS' = hS ∧ ∃ okF sResS vResD bsRes,
              rS = .tuple [.field okF, sResS] ∧
              ByteStreamRel hS bsRes sResS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bsRes vResD ∧
              EvalFnN wOrig dSub (vCodecQual d "skip_bytes_n") [vNOrig, vD] hD
                (.tuple [.field okF, vResD]) hD := by
          intro dSub vNOpt vNOrig sPtr vD rS bs hS hS' hD hRN hBS0 hDL0 evS0
          cases hVN : vNOpt with
          | field x =>
            rw [hVN] at hRN evS0
            have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
            obtain ⟨rfl, rD, hrD, calOrig⟩ :=
              vCodec_skip_bytes_n_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 evS0
            obtain ⟨_, okF, bsRes, sResS, hBSRes, rfl⟩ := skip_bytes_n_shape_ab (hCodecW rfl) dSub hBS0 evS0
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, hnil⟩⟩; cases hnil
            rw [r0.field_inv_fwd] at calOrig
            exact ⟨rfl, okF, sResS, _, bsRes, rfl, hBSRes, r1.stream_inv_fwd fc hBSRes, calOrig⟩
          | ptr _ _ | tuple _ | construct _ _ _ =>
            have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := by rw [hVN]; intro c h; cases h
            have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
              intro c heq; subst heq; rw [hVN] at hRN; cases hRN with | byteList _ hdl => cases hdl
            have hfnS : WorldHasFn wOpt "IxCodec::skip_bytes_n" ["n", "s"]
                (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
              (hCodecW rfl).hasFn _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
            have hplainS : isPlainExpr (elabNatExpr (F := F)
                (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
              rw [elabNatExpr, isPlainExpr_map]; rfl
            obtain ⟨_, bodyS⟩ := Backward.evalFnN_plain_inv hfnS hplainS evS0
            simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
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
                      (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                      (.letValue (.tuple [.bind "ok", .bind "rest"])
                        (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                        (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                           (.wildcard, .tuple [litE 0, vE "s"])]))))
                    hS rS hS' →
                  bs1.length < bVars.length ∧ hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
                intro bVars
                induction bVars with
                | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
                | cons b rest ihP =>
                  intro loc bs1 s1 curVar _ hSl hNl hCur hBS1 hSF hNF hRF evP
                  have hFailStep : ∀ (evF : EvalExprN wOpt dSub [] loc
                      (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS hS'),
                      hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
                    intro evF
                    simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
                    cases evF with
                    | tuple ha =>
                      rcases ha with _ | ⟨e0, _ | ⟨eS, hnil⟩⟩; cases hnil
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hSl eS
                      exact ⟨rfl, by simp⟩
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
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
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
                            cases hVN; simp [evalBinOp] at hopSub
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
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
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
              obtain ⟨hlt8, rfl, rfl⟩ :=
                hPopFail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] [("n", vNOpt), ("s", sPtr)] "s"
                  (by simp) (by simp) (by simp) (by simp) hBS0 (by decide) (by decide) (by decide) evArmS
              have hBuildPopShort : ∀ (bVars : List String) (loc : Environment F Nat)
                  {bs1 : List UInt8} {v1 : SourceValue F} (curVar : String)
                  (failD contD : Aiur.Generic.Expr F),
                  bs1.length < bVars.length →
                  loc.find? (·.1 == "s") = some ("s", vD) →
                  loc.find? (·.1 == curVar) = some (curVar, v1) →
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs1 v1 →
                  ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ (∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") ∧ ∀ b ∈ bVars, b ≠ "_v_p") →
                  (∀ l1, l1.find? (·.1 == "s") = some ("s", vD) →
                    EvalExprN wOrig dSub [] l1 failD hD (.tuple [.field 0, vD]) hD) →
                  EvalExprN wOrig dSub [] loc (popDBytesF d failD bVars (.var curVar) "r8" contD) hD
                    (.tuple [.field 0, vD]) hD := by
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
              have hprepVC : wOrig.prepare (vCodecQual d "skip_bytes_n") [vNOrig, vD] =
                  .ok ([], [("n", vNOrig), ("s", vD)], vCodecSkipBytesNBodyF d) :=
                hVCOrig.prep (vCodecQual d "skip_bytes_n", ["n", "s"], vCodecSkipBytesNBodyF d)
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
                  (vCodecSkipBytesNBodyF d) hD (.tuple [.field 0, vD]) hD := by
                unfold vCodecSkipBytesNBodyF
                refine .matchValue (.var (by simp; rfl)) (bindings := []) (by
                  rw [hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig]
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]; rfl) ?_
                rw [List.nil_append]
                exact hBuildPopShort ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
                  [("n", vNOrig), ("s", vD)] "s" _ _ (by simpa using hlt8) (by simp) (by simp) hDL0
                  (by decide) (fun l1 hSl1 => .tuple (.cons .literal (.cons (.var hSl1) .nil)))
              exact ⟨rfl, 0, sPtr, vD, bs, rfl, hBS0, hDL0, EvalFnN.intro hprepVC evBodyOrig⟩
            · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
        cases sd? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
            KernelPrimSpec.evalExprN_call2_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
          obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
            hSkipCall hRelN hBS hDL calSk
          have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
            simp [instanceName, Instance.symbol]
          have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .named d.enumName []]) =
              .tuple [.pf, .enum d.enumName] := by
            simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
          refine ⟨.tuple [.field okF, vResD], hOrig,
            EvalFnN.intro (hPrepOrig _ rfl)
              (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _,
            .tuple (.cons (.field okF) <| .cons (.byteList hBSRes hDLRes) .nil),
            ?_, hsh⟩
          rw [hResEq, hTup]
          exact .tuple (.cons (valHasAbsTy2_field_ab okF) <| .cons (.byteList hBSRes) .nil)
        | some sd =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨⟨rfl, rfl⟩, hSafeSd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          obtain ⟨hneSd, hNoColSd, hQSdNeD, hQSdNeBS⟩ := safeStageBEnumName_parts_ab hSafeSd
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == sd.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == sd.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tR, _ | _⟩⟩
              all_goals simp [hcf] at hEdMatch
              obtain ⟨hOkRep, rfl⟩ := hEdMatch.2
              have hnoOk : match sd.okKind with | .field => True | .boolEnum be => hasDoubleColon be.enumName.toList = false := by
                cases hk : sd.okKind with
                | field => trivial
                | boolEnum be =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqOk := qualifyExprF_stageBWrapBool (F := F) sd.okKind (vE "_c_ok") hnoOk
              rw [qualifyExprF_vE_ab] at hqOk
              have hqSd := qualifyName_eq_qualified_of_noColon_ab hNoColSd
              have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
                  (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm]) <|
                  letE "_c_ok_b" (stageBWrapBoolE sd.okKind (vE "_c_ok")) <|
                  letE "_c_rest_w" (vE "_c_rest") <|
                  .construct sd.enumName (some []) sd.mkCtor [vE "_c_ok_b", vE "_c_rest_w"]) =
                  (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
                    (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, .var sNm]) <|
                  .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
                  .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
                  .construct (qualified sd.enumName) (some []) sd.mkCtor
                    [.var "_c_ok_b", .var "_c_rest_w"]) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
                  qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
                  Aiur.Generic.Pattern.map, List.map, hqC, hqSd, hqOk]
              rw [hqBody] at evRunBody
              obtain ⟨vSk, h1, bindsSk, evSk, hmSk, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
                KernelPrimSpec.evalExprN_call2_inv evSk
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
              obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
                hSkipCall hRelN hBS hDL calSk
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmSk; subst hmSk
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
              obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
                evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
                  (closed := closed)
                  (locOrig := [("_c_ok", .field okF), ("_c_rest", vResD), (nNm, aOrigN), (sNm, aOrigS)])
                  (okF := okF) hOkRep (by simp) (by simp) evOkB
              obtain ⟨vRW, _, evRW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
              obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC2
              rcases haOut with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩; cases hnil
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
              have hEnAnySd : lpOrig.program.enums.any (·.name == sd.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
                simp [instanceName, Instance.symbol]
              have hmSkOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_rest"])
                  (.tuple [.field okF, vResD]) =
                  .ok (some [("_c_ok", .field okF), ("_c_rest", vResD)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨.construct (qualified sd.enumName) sd.mkCtor [vOkB, vResD], hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                    (by rw [hinst]; exact calOrig)) hmSkOrig
                    (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                      (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                        (evalExprN_construct_mk_ab
                          (.cons (.var (by simp)) <| .cons (.var (by simp)) .nil))))),
                Heap.Extends.refl _, Heap.Extends.refl _,
                .construct hQSdNeD hQSdNeBS (.cons hRelOkB <| .cons (.byteList hBSRes hDLRes) .nil),
                ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnySd]
              exact .enum hneSd hFindEd hFindC (by
                simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
                exact .cons hTyOkB <| .cons (.byteList hBSRes) .nil)

/-! #### Main Stage A × Stage B `StreamWorldBridgeN` Constructor -/

omit [Field F] [DecidableEq F] in
private theorem isProgQName_false_of_not_isProgQualified_ab {nm : String}
    (h : !isProgQualified nm = true) : InlineFuseProof.isProgQName nm = false := by
  cases hq : InlineFuseProof.isProgQName nm with
  | false => rfl
  | true =>
    have hEq : isProgQualified nm = true := by
      unfold isProgQualified
      unfold InlineFuseProof.isProgQName at hq
      simpa [moduleName, String.toList_append] using hq
    rw [hEq] at h; cases h

omit [Field F] [DecidableEq F] in
private theorem qualifyName_ne_of_safe_ab {d : DataByteListDesc} {nm : String}
    (hneD : nm ≠ d.enumName) (hneQ : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  unfold qualifyName
  split
  · refine ⟨hneQ, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp only [Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol] at h1
    have hmem : '$' ∈ nm.toList := by
      cases hnm : nm.toList with
      | nil => simp [hnm] at h1
      | cons c cs =>
        simp [hnm] at h1
        exact h1 ▸ List.mem_cons_self
    have hdol : nm.toList.contains '$' = true := List.contains_iff_mem.mpr hmem
    rw [hNoDol] at hdol; cases hdol
  · refine ⟨qualified_ne_of_ne_ab hneD, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
      String.toList_append, String.toList_ofList] at h1

/-- **Main Stage A × Stage B `StreamWorldBridgeN` Constructor
(`streamWorldBridgeN_of_virtualOrigWorldAB`):**
constructs `StreamWorldBridgeN lpOrig.program d closed boundNames extSet wOpt wOrigAB` directly
from `checkStreamElimStageABBridge = true`, `checkLibNoProgCallsExcept`, `IxVMIOWorld wOpt`,
`Blake3LibraryWorld s.world`, and the rewritten unbound-function inclusion `hRunSubStream`
(handling all 9 Stage B stream-typed bindings + `f13` + all 21 `D`-free `kp`/`bp` bindings with
exact `dOrig = dOpt` and `+0` ROM slack!). -/
theorem streamWorldBridgeN_of_virtualOrigWorldAB (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? stageBSpecs = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hixOpt : IxVMIOWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world)
    (hRunSubStream : ∀ f ∈ lpOrig.program.functions, f.name ∉ boundNames →
      rewriteByteListFn d f ∈ fnsRun) :
    StreamWorldBridgeN lpOrig.program d closed boundNames extSet
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hElig, hClosed⟩, hNdOrig⟩, hNdRun⟩, hNdSB⟩, hOrigNames⟩, _hRunNoVC⟩,
    hHintsB⟩, hExtSafeB⟩, hCertChk⟩, hSubClosed⟩, hNonSpec⟩, hF13Chk⟩, hSBChk⟩,
    hU8Map⟩, hSkipU8⟩, hBytesWChk⟩, hCodecWChk⟩, hSkipSBChk⟩ := hStageAB
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  have hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  have hF13Parts : ∀ spec, f13Spec? = some spec →
      checkF13StageA lpOrig fnsRun d closed boundNames cert spec = true ∧
      (vCodecLocalNames d).contains spec.fnName = false := by
    intro spec hsp; rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF13Chk; exact hF13Chk
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames := by
    intro spec hsp
    have h1 := (hF13Parts spec hsp).1
    unfold checkF13StageA at h1; simp only [Bool.and_eq_true] at h1
    exact List.contains_iff_mem.mp h1.1.1.1.1.1.1.1
  have hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundNames := by
    intro sp hsp
    have h := List.all_eq_true.mp hSBChk sp hsp
    unfold checkStageBSpec at h; simp only [Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1.1.1.1.1
  have hAgree : WorldRelAgreeOn wOpt wOrig (subworldPred subNames) :=
    worldRelAgreeOn_wOpt_virtualOrigWorldAB hlib hSubClosed
  have hHasRun := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hNdRun
  have hNeCtor : d.nilCtor ≠ d.consCtor := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne] at hE
    exact hE.1.1.1.1.1.1.1.1.2
  have hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true] at hE
    have hDesc := hE.1.1.1.1.1.1.1.1.1.1
    unfold findDataByteListDesc at hDesc; dsimp only at hDesc
    cases hEn : lpOrig.program.enums.find? (·.name == d.enumName) with
    | none => rw [hEn] at hDesc; simp at hDesc
    | some ed =>
      exact List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hEn, by simpa using List.find?_some hEn⟩
  have hU8Orig : U8FromFieldSpec wOrig :=
    u8FromFieldSpec_virtualOrigWorldAB hSkipU8 hU8Map hlib hSubClosed hb3S
  have hVCOrig : VCodecWorld wOrig d :=
    vCodecWorld_virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
      (fun spec hsp => (hF13Parts spec hsp).2)
  have hTypedOrig : wOrig.typed = s.world.typed := by
    exact ((sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)).typed_eq
  refine
    { elig := hElig
      enumClosed := hClosed
      hintsFieldOnly := fun f hf hUnb => by
        have h := List.all_eq_true.mp hHintsB f hf
        rcases (Bool.or_eq_true _ _).mp h with hc | hh
        · exact False.elim (hUnb (List.contains_iff_mem.mp hc))
        · exact hh
      ixvm := hixOpt
      progOpt := fun f hf hUnb => by
        have hMem := hRunSubStream f hf hUnb
        have hwf : WorldHasFn wOpt (qualified (rewriteByteListFn d f).name)
            ((rewriteByteListFn d f).params.map Prod.fst)
            (qualifyExprF F (rewriteByteListFn d f).body) := hHasRun (rewriteByteListFn d f) hMem
        have hNmEq : (rewriteByteListFn d f).name = f.name := rfl
        have hPsEq : (rewriteByteListFn d f).params.map Prod.fst = f.params.map Prod.fst := by
          simp [rewriteByteListFn]
        simpa only [hNmEq, hPsEq] using hwf
      progOrig := fun f hf hUnb _ _ _ argsOrig hRelArgs hTyArgs => by
        have hlen : argsOrig.length = f.params.length := by
          have h1 := hRelArgs.length_eq
          have h2 := hTyArgs.length_eq
          have h3 : (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)).length = f.params.length := by
            let rec aux : ∀ xs : List Lower.Ty, (absTyOfLowerList lpOrig.program.enums xs).length = xs.length
              | [] => rfl
              | _ :: rest => congrArg Nat.succ (aux rest)
            rw [aux, List.length_map]
          omega
        exact virtualOrigWorldAB_prepare_unbound wOpt lpOrig d boundNames f13Spec? stageBSpecs
          hNdOrig hNoTS hNoVC hF13InBound hSBInBound hf hUnb hlen
      bound_call := ?_
      hint_typed := ?_
      ext_call := ?_ }
  · intro f hf hBound d' argsOpt argsOrig hOpt hOpt' hOrig rOpt hRelArgs hTyArgs hsh evOpt
    by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ f.name = spec.fnName
    · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
      have hF13 := (hF13Parts spec hsp).1
      unfold checkF13StageA at hF13
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hF13
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hneTS⟩, hOutNeD⟩, hNoColOut⟩, hOutNoDol⟩, hPackSafe⟩, hOrigMatch⟩, hRunMatch⟩ := hF13
      have hFindOrig : lpOrig.program.functions.find? (·.name == spec.fnName) = some f := by
        rw [← hfnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hf
      rw [hFindOrig] at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hOrigMatch
      obtain ⟨hParamsEq, hResNoD⟩ := hOrigMatch
      cases hFindRun : fnsRun.find? (·.name == spec.fnName) with
      | none => rw [hFindRun] at hRunMatch; cases hRunMatch
      | some fRun =>
        rw [hFindRun] at hRunMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
        obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
        have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
        have hRunNm : fRun.name = spec.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
        have hwfOpt : WorldHasFn wOpt (qualified spec.fnName) [spec.argNm]
            (.letValue (.bind "_b3_ws")
              (.call "Blake3::pack_digest" (some [])
                [.call "Blake3::hash" (some []) [.var spec.argNm]])
              (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))) := by
          have hwf0 := hHasRun fRun hRunMem
          rw [hRunNm, hRunPs, hRunBody] at hwf0
          have hBodyQ : qualifyExprF F (letE "_b3_ws"
                (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
                (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) =
              .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var spec.argNm]])
                (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) := by
            have hq1 : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := by decide
            have hq2 : qualifyName "Blake3::hash" = "Blake3::hash" := by decide
            simp [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Pattern.map,
              Aiur.Generic.Expr.map, hq1, hq2]
          dsimp only [wOpt]
          rw [InlineFuseDriverBridge.unfusedWorldExcept]
          simpa only [hBodyQ] using hwf0
        rw [hParamsEq] at hTyArgs
        simp only [List.map_cons, List.map_nil, absTyOfLowerList,
          absTyOfLower_named_of_any_ab hEnAnyD] at hTyArgs
        cases hTyArgs with | cons hTy0 hTyRest =>
        cases hTyRest
        cases hRelArgs with | cons hRel0 hRelRest =>
        cases hRelRest
        rw [hfnEq] at evOpt ⊢
        have hQNeOut : qualified spec.dOut.enumName ≠ qualified d.enumName ∧
            qualified spec.dOut.enumName ≠ Blake3Spec.byteStreamEnum := by
          have hneQ : spec.dOut.enumName ≠ qualified d.enumName := by
            intro h; have hcol := congrArg (fun s => hasDoubleColon s.toList) h
            have hQCol : hasDoubleColon (qualified d.enumName).toList = true := by
              simp [qualified, moduleName, String.toList_append, hasDoubleColon]
            rw [hNoColOut, hQCol] at hcol; cases hcol
          have h := qualifyName_ne_of_safe_ab hOutNeD hneQ hOutNoDol
          simpa [qualifyName_eq_qualified_of_noColon_ab hNoColOut] using h
        have hPackNoD : ∀ dP v h r h',
            EvalFnN wOpt dP "Blake3::pack_digest" [v] h r h' → ValNoStreamOrD d h' r := by
          intro dP v h r h' evP
          have hRet := evalFnN_ret_shape_unfusedWorldExcept (skip := skip) hCertChk dP evP
          unfold retCertUncondSafe at hPackSafe
          cases hlu : cert.lookup "Blake3::pack_digest" with
          | none => rw [hlu] at hPackSafe; cases hPackSafe
          | some rs =>
            rw [hlu] at hPackSafe
            cases rs with
            | none | cond => cases hPackSafe
            | uncond sh => exact (hRet.1 sh (Or.inl hlu)).toNoStreamOrD hPackSafe
            | both sh => exact (hRet.1 sh (Or.inr hlu)).toNoStreamOrD hPackSafe
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hRelR, hTyR, hsh', evOrig⟩ :=
          bound_call_blake3_hash_words hNeCtor hNoColOut hQNeOut.1 hQNeOut.2 hResNoD hwfOpt
            (fun v => by
              rw [hsp]
              exact virtualOrigWorldAB_prepare_f13 wOpt lpOrig d boundNames spec stageBSpecs hneTS v)
            (fun v => virtualOrigWorldAB_prepare_toStream64 wOpt lpOrig d boundNames f13Spec? stageBSpecs v)
            (blake3LibraryWorld_unfusedWorldExcept hlib hb3S)
            hU8Orig hAgree (Or.inl (by decide)) (Or.inl (by decide)) hPackNoD hRel0 hTy0 hsh evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hRelR, hTyR, hsh'⟩
    · by_cases hIsSB : ∃ sp ∈ stageBSpecs, f.name = sp.fnName
      · obtain ⟨sp, hspMem, hfnEq⟩ := hIsSB
        have hSpChk := List.all_eq_true.mp hSBChk sp hspMem
        have hSpParts := hSpChk
        unfold checkStageBSpec at hSpParts
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSpParts
        obtain ⟨⟨⟨⟨⟨_, hneTS⟩, hNoVCSp⟩, hneF13⟩, _⟩, _⟩ := hSpParts
        have hneF13' : ∀ f13, f13Spec? = some f13 → sp.fnName ≠ f13.fnName := by
          intro f13 hf13; rw [hf13] at hneF13; exact bne_iff_ne.mp hneF13
        have hSkipSB : checkSkipNoStageBLib skip = true := by
          cases hEmp : stageBSpecs.isEmpty with
          | true =>
            have : stageBSpecs = [] := List.isEmpty_iff.mp hEmp
            subst this; cases hspMem
          | false => rw [hEmp] at hSkipSBChk; simpa using hSkipSBChk
        have hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsBytesPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hBytesWChk; simp only [↓reduceIte] at hBytesWChk
          exact bytesPrimContracts_unfusedWorldExcept hlib
            (BytesPrimSpec.BytesPrimContracts.ofCheck fc hBytesWChk)
        have hCodecChk : sp.kind.needsCodecPrim = true → CodecPrimSpec.checkCodecPrimWorld s = true := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsCodecPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hCodecWChk; simpa using hCodecWChk
        exact bound_call_stageB_spec fc hNdOrig hNeCtor hEnAnyD hTypedOrig hHasRun
          (fun args hlen => virtualOrigWorldAB_prepare_stageB wOpt lpOrig d boundNames f13Spec?
            stageBSpecs hNdSB hspMem hneTS hNoVCSp hneF13' hlen)
          hU8Orig hVCOrig hBytesC
          (fun hN => codecPrimWorld_unfusedWorldExcept hlib (CodecPrimSpec.codecPrimWorld_of_check (hCodecChk hN)))
          (fun hN => codecPrimContracts_unfusedWorldExcept fc hlib (hCodecChk hN))
          (fun hN => codecHelperHeapFree_wOpt_wOrigAB hSkipSB (hCodecChk hN))
          hSpChk hf hfnEq hRelArgs hTyArgs hsh evOpt
      · have hCond := List.all_eq_true.mp hNonSpec f hf
        have hBCont : boundNames.contains f.name = true := List.contains_iff_mem.mpr hBound
        have hNotSB : stageBSpecs.any (·.fnName == f.name) = false := by
          cases ha : stageBSpecs.any (·.fnName == f.name) with
          | false => rfl
          | true =>
            obtain ⟨sp, hsp, heq⟩ := List.any_eq_true.mp ha
            exact False.elim (hIsSB ⟨sp, hsp, (beq_iff_eq.mp heq).symm⟩)
        have hCondParts :
            absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) = true ∧
            absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) = true ∧
            subNames.contains (qualified f.name) = true ∧
            retCertGuaranteesNoD cert (qualified f.name) = true := by
          cases hsp : f13Spec? with
          | none =>
            rw [hsp] at hCond
            simp only [hBCont, hNotSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
          | some spec =>
            rw [hsp] at hCond
            have hne : f.name ≠ spec.fnName := fun heq => hIsF13 ⟨spec, hsp, heq⟩
            simp only [hBCont, beq_eq_false_iff_ne.mpr hne, hNotSB, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        obtain ⟨hParamsNoD, hResNoD, hSubF, hCertF⟩ := hCondParts
        have hArgsNoD : ∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a := by
          have aux : ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
              absTyNoDClosedList d closed ts = true →
              List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) ts vs →
              ∀ v ∈ vs, ValNoStreamOrD d hOpt v := by
            intro ts vs hts hfl
            induction hfl with
            | nil => intro _ hm; cases hm
            | cons hd _ ih =>
              simp only [absTyNoDClosedList, Bool.and_eq_true] at hts
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hd.valNoStreamOrD_of_absTyNoD hClosed hts.1
              · exact ih hts.2 v hv'
          exact aux hParamsNoD hTyArgs
        have hHVRArgs : List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig := by
          clear evOpt hTyArgs
          induction hRelArgs with
          | nil => exact .nil
          | cons hd _ ih =>
            exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hArgsNoD _ List.mem_cons_self))
              (ih fun a ha => hArgsNoD a (List.mem_cons_of_mem _ ha))
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
          evalFnN_rel_shadow hAgree d' (Or.inr hSubF) hHVRArgs hsh evOpt
        have hResNoDVal : ValNoStreamOrD d hOpt' rOpt :=
          evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hArgsNoD hCertF evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig,
          HeapValRel.toStreamValRel_of_noStreamOrD hvrR hResNoDVal,
          .noD hResNoD hResNoDVal, hsh'⟩
  · intro t c _ hfo hty
    refine ⟨hty, ?_, ?_⟩
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact .noD (absTyNoDClosed_of_coreTyFieldOnly hfo)
        (ValNoStreamOrD.of_constantSafe (constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)))
  · intro d' fnName argsOpt argsOrig hOpt hOpt' hOrig rOpt _ _ hNotProg hNmExt hNoDArgs hHVRArgs hsh evOpt
    have hnp : InlineFuseProof.isProgQName fnName = false :=
      isProgQName_false_of_not_isProgQualified_ab hNotProg
    obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
      evalFnN_rel_shadow hAgree d' (Or.inl hnp) hHVRArgs hsh evOpt
    have hCertExt : retCertGuaranteesNoD cert fnName = true :=
      List.all_eq_true.mp hExtSafeB fnName hNmExt
    have hNoDRes : ValNoStreamOrD d hOpt' rOpt :=
      evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hNoDArgs hCertExt evOpt
    exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hNoDRes, hvrR, hsh'⟩

end StageBForwardBridge


end IxCC.AiurBackend.StreamElimStageBBridge

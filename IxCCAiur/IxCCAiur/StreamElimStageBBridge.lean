import IxCCAiur.StreamElimStageBFwdBridge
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

open private evalExprN_var_eq_ab evalExprN_let_inv_ab evalExprN_construct_inv_ab evalExprN_array8_vars_inv_ab from IxCCAiur.StreamElimStageBFwdBridge

/-! ## Section 5: Zero-Adapter Backward `BigBoundSoundRelativeBelow` for All 9 Stage B Ops on `virtualOrigWorldAB` -/

section StageBBackwardBound

open IxCC.AiurBackend.TypedRep (dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep DigestWordsLayout)
open Aiur.Library

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 5.1 Shared Backward Helpers (`stageBUnpackDigestF`, `stageBTagContF`, `stageBWrapWords8F`, `virtualOrigWorldAB` World Bundle) -/

/-- Exact depth-preserving `EvalExprN` inversion of `stageBUnpackDigestF` on a `TVR`-related
`DigestWordsInLayout` argument (both boxed and unboxed). -/
private theorem evalExprN_stageBUnpackDigest_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {dIn idx b d' : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    {dw : BytesPrimLink.DigestWordsDesc} {dNm : String}
    {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    {locD : Environment F Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hlook : locD.find? (·.1 == dNm) = some (dNm, wIn))
    (htvr : TVR P cert (scanFeatures P) hD (.data dIn) fv wIn)
    (ev : EvalExprN wD d' [] locD (stageBUnpackDigestF dw "d" (.var dNm) k) hD r hD') :
    ∃ (c' : CtorInfo) (ns : List Nat),
      c'.key = cIn.key ∧ ns.length = 8 ∧
      (∀ x ∈ ns, x < min b natLimit) ∧
      fv = firDigestWordsNat c' ns ∧
      let bNames := (List.range 8).map fun i => s!"_bp_d_{i}"
      EvalExprN wD d' []
        (bNames.zip (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ locD)
        (k (.array (bNames.map .var))) hD r hD' := by
  unfold stageBUnpackDigestF at ev
  obtain ⟨vScr, h1, binds, armBody, evScr, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  have hNode : h1 = hD ∧ TVRDataNode P cert (scanFeatures P) hD dIn fv vScr := by
    cases hptr : dataIsPtr P cert (scanFeatures P) dIn with
    | false =>
      rw [hboxIn, hptr] at evScr
      simp only [Bool.false_eq_true, ↓reduceIte] at evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlook evScr
      exact ⟨rfl, TVR_data_noPtr_inv hptr htvr⟩
    | true =>
      rw [hboxIn, hptr] at evScr
      simp only [↓reduceIte] at evScr
      cases evScr with
      | load evP hget =>
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlook evP
        obtain ⟨addr, node, rfl, hheap, hnd⟩ := TVR_data_ptr_inv hptr htvr
        have hty : node.type = .enum (dataQName dIn) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hnd
          simp
        simp [loadValue, hheap, hty, bind, Except.bind, pure, Except.pure] at hget
        subst hget
        exact ⟨rfl, hnd⟩
  obtain ⟨rfl, hnd⟩ := hNode
  obtain ⟨c', idx', ns, hk', hlen8, hlt, rfl, rfl⟩ := TVR_digestWords_node_inv hlay hnd
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hnil⟩
  · have hctor : constructorName [] (.named (qualified dw.enumName) []) = dataQName dIn := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol, hqIn]
    simp only [World.matchPattern, matchPatternWith, hctor] at hm
    split at hm
    · simp [pure, Except.pure] at hm
    · have hB8 : ((List.range 8).map fun i => s!"_bp_{"d"}_{i}") =
          ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
      have hB8' : ((List.range 8).map fun i => s!"_bp_d_{i}") =
          ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
      rw [hB8] at hm evArm
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen8; done)
      simp only [List.map] at hm
      simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      subst hm
      refine ⟨c', [n0, n1, n2, n3, n4, n5, n6, n7], hk', rfl, hlt, rfl, ?_⟩
      rw [hB8']; simpa using evArm
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-- Canonical `Fir.Val` for a `ParseTagNLayout` result built directly on an arbitrary untouched
`vRest : IxCC.Fir.Val` (zero `StreamOutBridge` traversal). -/
def stageBTagFirVal {P : Program} {cert : ShapeCert}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : TypedRep.Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (ok : Bool) (flag v : Nat) (vRest : IxCC.Fir.Val) : IxCC.Fir.Val :=
  let (lo, hi) := if ok then tagLimbs splitTagToU32 v else (0, 0)
  if hasFlag then
    .ctor cOut [L.okL.firBool ok, .lit (.nat (if ok then flag else 0)),
      .lit (.nat lo), .lit (.nat hi), vRest]
  else
    .ctor cOut [L.okL.firBool ok, .lit (.nat lo), .lit (.nat hi), vRest]

/-- Exact backward `TVR` inversion of `stageBTagContF` (all combinations of `hasFlag`,
`fromFlagVar`, and `splitTagToU32 = true/false`, zero traversal of untouched `vRest`). -/
private theorem evalExprN_stageBTagCont_bwd_tvr (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {wD wOpt : World F}
    {dOut idx bNum dByte d' : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {rOk : TypedRep.Rep} {td : StageBTagDesc} {fromFlagVar : Bool}
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hHFBwd : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    {locD : Environment F Nat} {ok : Bool} {flag v : Nat} {vRest : Val} {wRest r : SourceValue F}
    {hD hD' : Heap F}
    (hFlLt : ok = true → flag < U32.base)
    (hVLt : ok = true → v < CodecPrimSpec.u64Limit)
    (hFlagZero : fromFlagVar = false → ok = true → flag = 0)
    (hFlagImp : fromFlagVar = true → td.hasFlag = true ∧
      locD.find? (·.1 == "_c_flag") = some ("_c_flag", .field (if ok then (flag : F) else 0)))
    (hLkOk : locD.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)))
    (hLkLo : locD.find? (·.1 == "_c_lo") =
      some ("_c_lo", .field (if ok then ((CodecPrimSpec.split56 v).1 : F) else 0)))
    (hLkHi : locD.find? (·.1 == "_c_hi") =
      some ("_c_hi", .field (if ok then ((CodecPrimSpec.split56 v).2 : F) else 0)))
    (hLkRest : locD.find? (·.1 == "_c_rest") = some ("_c_rest", wRest))
    (hRestTVR : TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest)
    (ev : EvalExprN wD d' [] locD (stageBTagContF td fromFlagVar) hD r hD') :
    hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dOut) (stageBTagFirVal L ok flag v vRest) r := by
  have mkOutStep : ∀ {loVar hiVar : String} {lD : Environment F Nat} {loN hiN : Nat},
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      loN = (if ok then tagLimbs td.splitTagToU32 v else (0, 0)).1 →
      hiN = (if ok then tagLimbs td.splitTagToU32 v else (0, 0)).2 →
      loN < min bNum natLimit →
      hiN < min bNum natLimit →
      lD.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)) →
      lD.find? (·.1 == "_c_rest") = some ("_c_rest", wRest) →
      lD.find? (·.1 == loVar) = some (loVar, .field (loN : F)) →
      lD.find? (·.1 == hiVar) = some (hiVar, .field (hiN : F)) →
      (fromFlagVar = true → td.hasFlag = true ∧
        lD.find? (·.1 == "_c_flag") = some ("_c_flag", .field (if ok then (flag : F) else 0))) →
      EvalExprN wD d' [] lD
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
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hD r hD' →
      hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dOut) (stageBTagFirVal L ok flag v vRest) r := by
    intro loVar hiVar lD loN hiN hlo1 hlo2 hlo3 hhi1 hhi2 hhi3 hLoEq hHiEq hLoLt hHiLt
      hOkL hReL hLoL hHiL hFlL evM
    obtain ⟨vOkB, h1, evOkB, evM1⟩ := Backward.evalExprN_let_bind_inv evM
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, hOk1, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hOkL evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vReW, h2, evReW, evM2⟩ := Backward.evalExprN_let_bind_inv evM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hReL]; rfl) evReW
    have hLo2 : (("_c_rest_w", wRest) :: ("_c_ok_b", vOkB) :: lD).find? (·.1 == loVar) =
        some (loVar, .field (loN : F)) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoL]
    have hHi2 : (("_c_rest_w", wRest) :: ("_c_ok_b", vOkB) :: lD).find? (·.1 == hiVar) =
        some (hiVar, .field (hiN : F)) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiL]
    have hFlSmall : (if ok then flag else 0) < min bNum natLimit := by
      have h32 : U32.base < natLimit := by decide
      have hb32 : U32.base ≤ bNum := by
        have hb := L.hbNum
        cases hsp : td.splitTagToU32 <;> simp only [hsp, ↓reduceIte, Bool.false_eq_true] at hb <;> omega
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true => have := hFlLt hok; simp only [↓reduceIte]; omega
    cases fromFlagVar with
    | true =>
      obtain ⟨hHasFl, hFlLk⟩ := hFlL rfl
      simp only [↓reduceIte] at evM2
      obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
      rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩; cases hnil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hFlLk]; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2 e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2 e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
      have hFR := L.hFieldReps
      simp only [hHasFl, ↓reduceIte] at hFR
      obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, hrOk, hrFl, hrLo, hrHi, hrRest⟩ := hFR
      refine ⟨rfl, ?_⟩
      simp only [stageBTagFirVal, hHasFl, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq]
      have hflCast : (if ok then (flag : F) else 0) = (((if ok then flag else 0 : Nat) : F)) := by
        cases ok <;> simp
      rw [hflCast]
      exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
        (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
        .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
        .consInline (by rw [hrFl]; rfl) (by rw [hrFl]; exact .nat hFlSmall) <|
        .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
        .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
        .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evM2
      have hFlEq0 : (if ok then flag else 0) = 0 := by
        cases hok : ok with | false => rfl | true => simp [hFlagZero rfl hok]
      rcases Bool.eq_false_or_eq_true td.hasFlag with hHasFl | hHasFl
      · rw [hHasFl] at evM2; simp only [↓reduceIte] at evM2
        obtain ⟨vFl0, _, eFl0, evM3⟩ := Backward.evalExprN_let_bind_inv evM2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eFl0
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM3
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2]; rfl) e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2]; rfl) e3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
        have hFR := L.hFieldReps
        simp only [hHasFl, ↓reduceIte] at hFR
        obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, hrOk, hrFl, hrLo, hrHi, hrRest⟩ := hFR
        refine ⟨rfl, ?_⟩
        simp only [stageBTagFirVal, hHasFl, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq, hFlEq0]
        exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
          (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
          .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
          .consInline (by rw [hrFl]; rfl) (by
            rw [hrFl]
            rw [← Nat.cast_zero (R := F)]
            exact .nat (hFlEq0 ▸ hFlSmall)) <|
          .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
          .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
          .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
      · rw [hHasFl] at evM2; simp only [Bool.false_eq_true, ↓reduceIte] at evM2
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, hnil⟩⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2 e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2 e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
        have hFR := L.hFieldReps
        simp only [hHasFl, Bool.false_eq_true, ↓reduceIte] at hFR
        obtain ⟨sOk, sLo, sHi, sRest, hflEq, hrOk, hrLo, hrHi, hrRest⟩ := hFR
        refine ⟨rfl, ?_⟩
        simp only [stageBTagFirVal, hHasFl, Bool.false_eq_true, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq]
        exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
          (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
          .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
          .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
          .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
          .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
  unfold stageBTagContF at ev
  rcases Bool.eq_false_or_eq_true td.splitTagToU32 with hSplit | hSplit
  · rw [hSplit] at ev; simp only [↓reduceIte] at ev
    have hb32 : U32.base ≤ bNum := by have hb := L.hbNum; simp [hSplit] at hb; exact hb
    have h32Lt : U32.base < natLimit := by decide
    obtain ⟨vSp, _, bindsSp, evSp, hmSp, evRest⟩ := evalExprN_let_inv_ab ev
    obtain ⟨_, vLo', vHi', _, _, _, eLo, eHi, calSp⟩ := KernelPrimSpec.evalExprN_call2_inv evSp
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkLo eLo
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkHi eHi
    obtain ⟨rfl, calSpOpt⟩ := hHFBwd.split56 (h2 := []) calSp
    obtain ⟨_, lo56, hi8, hlo56Lt, hhi8Lt, hEqLo, hEqHi, rfl⟩ :=
      hCodecOpt.split_56_8_to_32_32 _ _ _ _ _ calSpOpt.toEvalFn
    have hNL : natLimit = 2 ^ 56 := rfl
    have hU64 : CodecPrimSpec.u64Limit = 2 ^ 64 := rfl
    have hSumEq : lo56 + natLimit * hi8 = if ok then v else 0 := by
      cases hok : ok with
      | false =>
        rw [hok] at hEqLo hEqHi
        simp only [Bool.false_eq_true, ↓reduceIte] at hEqLo hEqHi ⊢
        have h1 : lo56 = 0 := fc.natCast_inj56 hlo56Lt (by omega)
          (by simpa [Nat.cast_zero] using (Value.field.inj hEqLo).symm)
        have h2 : hi8 = 0 := fc.natCast_inj56 (by omega) (by omega)
          (by simpa [Nat.cast_zero] using (Value.field.inj hEqHi).symm)
        rw [h1, h2]; simp
      | true =>
        rw [hok] at hEqLo hEqHi
        simp only [↓reduceIte] at hEqLo hEqHi ⊢
        have hv := hVLt hok
        have h1 : lo56 = (CodecPrimSpec.split56 v).1 :=
          fc.natCast_inj56 hlo56Lt (Nat.mod_lt _ (by omega)) (Value.field.inj hEqLo).symm
        have h2 : hi8 = (CodecPrimSpec.split56 v).2 :=
          fc.natCast_inj56 (by omega)
            (by unfold CodecPrimSpec.split56; dsimp only; rw [hNL] at *; omega)
            (Value.field.inj hEqHi).symm
        rw [h1, h2]; unfold CodecPrimSpec.split56; dsimp only; rw [hNL] at *; omega
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSp
    subst hmSp
    simp only [List.cons_append, List.nil_append, hSumEq] at evRest
    have hLoLt : (if ok then v else 0) % 4294967296 < min bNum natLimit := by
      have := Nat.mod_lt (if ok then v else 0) (by omega : 0 < 4294967296)
      have : U32.base = 4294967296 := rfl
      omega
    have hHiLt : (if ok then v else 0) / 4294967296 < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; have : U32.base = 4294967296 := rfl; omega
      | true =>
        have hv := hVLt hok
        simp only [↓reduceIte]; have : U32.base = 4294967296 := rfl; omega
    exact mkOutStep (loN := (if ok then v else 0) % 4294967296)
      (hiN := (if ok then v else 0) / 4294967296)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases ok <;> simp [tagLimbs, hSplit]) (by cases ok <;> simp [tagLimbs, hSplit])
      hLoLt hHiLt (by simp [hLkOk]) (by simp [hLkRest]) (by simp) (by simp)
      (fun hfr => let ⟨h1, h2⟩ := hFlagImp hfr; ⟨h1, by simp [h2]⟩) evRest
  · rw [hSplit] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
    have hbN : natLimit ≤ bNum := by have hb := L.hbNum; simp [hSplit] at hb; exact hb
    have hNL : natLimit = 2 ^ 56 := rfl
    have hU64 : CodecPrimSpec.u64Limit = 2 ^ 64 := rfl
    have hLoLt : (if ok then (CodecPrimSpec.split56 v).1 else 0) < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [↓reduceIte, CodecPrimSpec.split56]
        have := Nat.mod_lt v (by omega : 0 < natLimit)
        omega
    have hHiLt : (if ok then (CodecPrimSpec.split56 v).2 else 0) < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        have hv := hVLt hok
        simp only [↓reduceIte, CodecPrimSpec.split56]
        rw [hNL] at hbN ⊢; rw [hU64] at hv; omega
    exact mkOutStep (loN := if ok then (CodecPrimSpec.split56 v).1 else 0)
      (hiN := if ok then (CodecPrimSpec.split56 v).2 else 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases ok <;> simp [tagLimbs, hSplit]) (by cases ok <;> simp [tagLimbs, hSplit])
      hLoLt hHiLt hLkOk hLkRest
      (by cases ok <;> simpa using hLkLo) (by cases ok <;> simpa using hLkHi) hFlagImp ev

private theorem evalExprN_index_var_eq_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    (hlk : loc.find? (·.1 == nm) = some (nm, .tuple vs))
    (hget : vs[i]? = some v)
    (ev : EvalExprN w d [] loc (.index (.var nm) i) h r h') :
    h' = h ∧ r = v := by
  cases ev with
  | index evArr hproj =>
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk evArr
    simp [projectValue, hget, pure, Except.pure] at hproj
    exact ⟨rfl, hproj.symm⟩

/-- Exact backward `TVR` inversion of `stageBWrapWords8F (.digestStruct dd) "_c_ws"` on
`DigestWordsLayout`. -/
private theorem evalExprN_stageBWrapWords8_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {dWords idxW bW d' : Nat} {cWords : CtorInfo} {eW : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dWords cWords idxW eW bW)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dWords = false)
    {dd : CodecPrimLink.DigestWordsDesc}
    (hqW : qualified dd.enumName = dataQName dWords)
    (hctW : dd.mkCtor = ctorNameOf idxW cWords.key)
    {locD : Environment F Nat} {ns : List Nat} {r : SourceValue F} {hD hD' : Heap F}
    (hlen : ns.length = 8) (hlt : ∀ x ∈ ns, x < U32.base)
    (hLk : locD.find? (·.1 == "_c_ws") =
      some ("_c_ws", .tuple (ns.map fun n => (Value.field (n : F) : SourceValue F))))
    (ev : EvalExprN wD d' [] locD (stageBWrapWords8F (.digestStruct dd) "_c_ws") hD r hD') :
    hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dWords) (firDigestWordsNat cWords ns) r := by
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  unfold stageBWrapWords8F at ev
  obtain ⟨v0, _, ei0, ev1⟩ := Backward.evalExprN_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab hLk (by simp; rfl) ei0
  obtain ⟨v1, _, ei1, ev2⟩ := Backward.evalExprN_let_bind_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei1
  obtain ⟨v2, _, ei2, ev3⟩ := Backward.evalExprN_let_bind_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei2
  obtain ⟨v3, _, ei3, ev4⟩ := Backward.evalExprN_let_bind_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei3
  obtain ⟨v4, _, ei4, ev5⟩ := Backward.evalExprN_let_bind_inv ev4
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei4
  obtain ⟨v5, _, ei5, ev6⟩ := Backward.evalExprN_let_bind_inv ev5
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei5
  obtain ⟨v6, _, ei6, ev7⟩ := Backward.evalExprN_let_bind_inv ev6
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei6
  obtain ⟨v7, _, ei7, evC⟩ := Backward.evalExprN_let_bind_inv ev7
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei7
  obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evC
  rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
  cases hnil
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e7
  refine ⟨rfl, ?_⟩
  rw [hqW, hctW]
  simpa using TVR_firDigestWordsNat_unboxed hlay hnoPtr _ (ns := [n0, n1, n2, n3, n4, n5, n6, n7]) rfl hlt

/-- **World-Facts Bundle for `virtualOrigWorldAB`:** unpacks `checkStreamElimStageABBridge = true`
ONCE into every world hypothesis needed by all 9 Stage B `BigBoundSoundRelativeBelow` theorems. -/
structure StageABVirtualWorldFacts (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : Prop where
  u8Orig : U8FromFieldSpec (virtualOrigWorldAB
    (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
    lpOrig d boundNames f13Spec? stageBSpecs)
  vcOrig : VCodecWorld (virtualOrigWorldAB
    (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
    lpOrig d boundNames f13Spec? stageBSpecs) d
  hasStageB : ∀ sp ∈ stageBSpecs,
    WorldHasFn (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs)
      (qualified sp.fnName) sp.params (sp.virtualOrigBodyF d)
  codecBaseOrig : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimBaseContracts (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs)
  codecContractsOpt : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimContracts (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
  hfBwdOpt : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecHelperHeapFree
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
  codecWorldAdd : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimWorld
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
  hfBwdAdd : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecHelperHeapFree
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
  prepAdd : PrepReadTagU64Add
    (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))

theorem stageABVirtualWorldFacts_of_check (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? stageBSpecs = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world) :
    StageABVirtualWorldFacts s skip lpOrig fnsRun d boundNames f13Spec? stageBSpecs := by
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hNdSB⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hSubClosed⟩, _⟩,
    hF13Chk⟩, hSBChk⟩, hU8Map⟩, hSkipU8⟩, _⟩, hCodecWChk⟩, hSkipSBChk⟩ := hStageAB
  have hF13NoVC : ∀ spec, f13Spec? = some spec → (vCodecLocalNames d).contains spec.fnName = false := by
    intro spec hsp; rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF13Chk; exact hF13Chk.2
  have hSkipOfAny : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
      checkSkipNoStageBLib skip = true := by
    intro hAny
    obtain ⟨sp, hsp, _⟩ := List.any_eq_true.mp hAny
    cases hEmp : stageBSpecs.isEmpty with
    | true => have := List.isEmpty_iff.mp hEmp; subst this; cases hsp
    | false => rw [hEmp] at hSkipSBChk; simpa using hSkipSBChk
  have hCodecOfAny : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
      CodecPrimSpec.checkCodecPrimWorld s = true := by
    intro hAny; rw [hAny] at hCodecWChk; simpa using hCodecWChk
  refine
    { u8Orig := u8FromFieldSpec_virtualOrigWorldAB hSkipU8 hU8Map hlib hSubClosed hb3S
      vcOrig := vCodecWorld_virtualOrigWorldAB _ _ _ _ _ _ hF13NoVC
      hasStageB := fun sp hsp => by
        have hSp := List.all_eq_true.mp hSBChk sp hsp
        unfold checkStageBSpec at hSp
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSp
        obtain ⟨⟨⟨⟨⟨_, hneTS⟩, hNoVCSp⟩, hneF13⟩, _⟩, _⟩ := hSp
        exact virtualOrigWorldAB_hasFn_stageB _ _ _ _ _ _ hNdSB hsp hneTS hNoVCSp
          (fun f13 hf13 => by rw [hf13] at hneF13; exact bne_iff_ne.mp hneF13)
      codecBaseOrig := fun hAny =>
        codecPrimBaseContracts_virtualOrigWorldAB hlib hSubClosed (hCodecOfAny hAny)
      codecContractsOpt := fun hAny =>
        codecPrimContracts_unfusedWorldExcept fc hlib (hCodecOfAny hAny)
      hfBwdOpt := fun hAny =>
        codecHelperHeapFree_wOrigAB_wOpt (hSkipOfAny hAny) (hCodecOfAny hAny)
      codecWorldAdd := fun hAny =>
        codecPrimWorld_withReadTagU64Add_unfusedWorldExcept hlib (hSkipOfAny hAny) (hCodecOfAny hAny)
      hfBwdAdd := fun hAny =>
        codecHelperHeapFree_wOrigAB_withReadTagU64Add (hSkipOfAny hAny) (hCodecOfAny hAny)
      prepAdd := prepReadTagU64Add_withReadTagU64Add _ }

/-! ### 5.2 Zero-Adapter `BigBoundSoundRelativeBelow` Theorems for All 9 Stage B Ops -/

private theorem evalFnN_worldHasFn_noControl_inv_ab {wD : World F} {d' : Nat} {nm : String}
    {ps : List String} {body : Aiur.Generic.Expr F} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn wD nm ps body) (hnc : Blake3Spec.hasNoControl body = true)
    (evN : EvalFnN wD d' nm ws h r h') :
    EvalExprN wD d' [] (ps.zip ws) body h r h' := by
  cases evN with
  | intro hprep evBody =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hwf _ _ _ _ hprep
    exact evBody
  | returned hprep exBody =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hwf _ _ _ _ hprep
    exact False.elim (Blake3Spec.no_evalExit_of_noControl hnc exBody.toEvalExit)

omit [DecidableEq F] in
private theorem hasNoControl_vPrependWord4F (d : DataByteListDesc) (pfx : String)
    {wE tE : Aiur.Generic.Expr F}
    (hw : Blake3Spec.hasNoControl wE = true) (ht : Blake3Spec.hasNoControl tE = true) :
    Blake3Spec.hasNoControl (vPrependWord4F d pfx wE tE) = true := by
  simp [vPrependWord4F, consDVarsF, pack4FF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hw, ht]

omit [DecidableEq F] in
private theorem hasNoControl_vPrependDigest8F (d : DataByteListDesc)
    {aE tE : Aiur.Generic.Expr F}
    (ha : Blake3Spec.hasNoControl aE = true) (ht : Blake3Spec.hasNoControl tE = true) :
    Blake3Spec.hasNoControl (vPrependDigest8F d aE tE) = true := by
  simp only [vPrependDigest8F, Blake3Spec.hasNoControl, Bool.and_eq_true]
  exact ⟨ha, hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl ht⟩

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_stageBUnpackDigestF (dw : BytesPrimLink.DigestWordsDesc) (pfx : String)
    {scrE : Aiur.Generic.Expr F} {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    (hs : Blake3Spec.hasNoControl scrE = true)
    (hk : Blake3Spec.hasNoControl (k (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var))) = true) :
    Blake3Spec.hasNoControl (stageBUnpackDigestF dw pfx scrE k) = true := by
  unfold stageBUnpackDigestF
  dsimp only
  cases hbox : dw.boxed <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlArms,
      hs, hk, Bool.and_self]

omit [DecidableEq F] in
private theorem hasNoControl_stageBWrapBoolF (bk : CodecPrimLink.BoolRepKind) {e : Aiur.Generic.Expr F}
    (he : Blake3Spec.hasNoControl e = true) :
    Blake3Spec.hasNoControl (stageBWrapBoolF bk e) = true := by
  cases bk <;> simp [stageBWrapBoolF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
    Blake3Spec.hasNoControlArms, he]

omit [DecidableEq F] in
private theorem hasNoControl_stageBTagContF (td : StageBTagDesc) (fromFlagVar : Bool) :
    Blake3Spec.hasNoControl (stageBTagContF (F := F) td fromFlagVar) = true := by
  unfold stageBTagContF
  have hbo := hasNoControl_stageBWrapBoolF (F := F) td.okKind (e := .var "_c_ok") rfl
  cases td.splitTagToU32 <;> cases fromFlagVar <;> cases td.hasFlag <;>
    simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hbo]

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_stageBWrapWords8F (wk : CodecPrimLink.Words8RepKind) (varNm : String) :
    Blake3Spec.hasNoControl (stageBWrapWords8F (F := F) wk varNm) = true := by
  cases wk <;> simp [stageBWrapWords8F, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList]

/-- **1/9. `ixvm.bytes.digest_to_stream` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero adapters). -/
theorem stageB_digest_to_stream_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {dw : BytesPrimLink.DigestWordsDesc} {g : FunId} {dNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hwf : WorldHasFn wD (qualified (funName g)) [dNm]
      (stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (dataNilF d)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil []))) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧ vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        v = firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil []))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨c', ws, hk, hvs, hv⟩ => by
      rw [hvs, hv]; obtain ⟨k, hkl, hrun⟩ := hBody c' ws hk
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t1 =>
  cases t1
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_stageBUnpackDigestF dw "d" rfl (hasNoControl_vPrependDigest8F d
      (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, List.range_succ, List.range_zero])
      (by simp [dataNilF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList]))) evN
  obtain ⟨c', ns, hk', hlen8, hlt, rfl, evPre⟩ :=
    evalExprN_stageBUnpackDigest_bwd_tvr hIn hqIn hboxIn (by simp) htvr0 evBody
  have hArrLen : ∀ v h1, EvalExprN wD d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip
        (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ [(dNm, w0)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)) h v h1 →
      ∃ xs, v = .tuple xs ∧ xs.length = 8 := by
    intro v h1 evA
    cases evA with
    | array ha =>
      rcases ha with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩⟩⟩⟩
      cases hnil
      exact ⟨_, rfl, rfl⟩
  obtain ⟨wVec, hArr, hTail, vTailD, locTail, evArr, _, evNil, _, _, hTVRPre⟩ :=
    evalExprN_vPrependDigest8F_bwd hu8 hArrLen evPre
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen8; done)
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
  obtain ⟨rfl, hArrEq⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  have hNsEq : [n0, n1, n2, n3, n4, n5, n6, n7] = wVec.toList.map UInt32.toNat :=
    natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _))
      (by simpa using hArrEq.symm)
  obtain ⟨vsN, haN, rfl⟩ := evalExprN_construct_inv_ab evNil
  cases haN
  have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  have hNilTVR : TVR P cert (scanFeatures P) hArr (.data dByte) (.ctor cNil [])
      (.construct (instanceName [] (qualified d.enumName) (some [])) d.nilCtor []) := by
    rw [hinstD, hqD, hnilD]; exact TVR_dataByteList_nil hByte hArr
  rw [hRet]
  exact ⟨_, ⟨c', wVec, hk', by rw [hNsEq], rfl⟩, hTVRPre hByte hqD hconsD hNilTVR⟩

/-- **2/9. `ixvm.bytes.prepend_digest` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_prepend_digest_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {dw : BytesPrimLink.DigestWordsDesc} {g : FunId} {dNm tNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeDT : dNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hNotBpT : strHasPrefix "_bp_" tNm = false)
    (hwf : WorldHasFn wD (qualified (funName g)) [dNm, tNm]
      (stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (.var tNm)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : Val) (nsTail : List Nat),
      c'.key = cIn.key → FirNatListVal cNil.key cCons.key nsTail vTail →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList vTail)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : Val) (nsTail : List Nat),
        c'.key = cIn.key ∧ FirNatListVal cNil.key cCons.key nsTail vTail ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] ∧
        v = firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList vTail)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨c', ws, vT, nsT, hk, hNL, hvs, hv⟩ => by
      rw [hvs, hv]; obtain ⟨k, hkl, hrun⟩ := hBody c' ws vT nsT hk hNL
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t1 =>
  cases t1 with | @cons _ _ vTail _ wT _ htvrT t2 =>
  cases t2
  obtain ⟨nsTail, hTailNL⟩ := TVR_dataByteList_exists_natList hByte htvrT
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
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_stageBUnpackDigestF dw "d" rfl (hasNoControl_vPrependDigest8F d
      (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, List.range_succ, List.range_zero])
      rfl)) evN
  obtain ⟨c', ns, hk', hlen8, hlt, rfl, evPre⟩ :=
    evalExprN_stageBUnpackDigest_bwd_tvr hIn hqIn hboxIn (by simp) htvr0 evBody
  have hArrLen : ∀ v h1, EvalExprN wD d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip
        (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ [(dNm, w0), (tNm, wT)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)) h v h1 →
      ∃ xs, v = .tuple xs ∧ xs.length = 8 := by
    intro v h1 evA
    cases evA with
    | array ha =>
      rcases ha with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩⟩⟩⟩
      cases hnil
      exact ⟨_, rfl, rfl⟩
  obtain ⟨wVec, hArr, hTail, vTailD, locTail, evArr, hPres, evTl, _, _, hTVRPre⟩ :=
    evalExprN_vPrependDigest8F_bwd hu8 hArrLen evPre
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen8; done)
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
  obtain ⟨rfl, hArrEq⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  have hNsEq : [n0, n1, n2, n3, n4, n5, n6, n7] = wVec.toList.map UInt32.toNat :=
    natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _))
      (by simpa using hArrEq.symm)
  have hLkT : locTail.find? (·.1 == tNm) = some (tNm, wT) := by
    rw [hPres tNm (by simp [hNotSbT])]
    have hB8 : ((List.range 8).map fun i => s!"_bp_d_{i}") =
        ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
    rw [hB8]
    simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkT evTl
  rw [hRet]
  exact ⟨_, ⟨c', wVec, vTail, nsTail, hk', hTailNL, by rw [hNsEq], rfl⟩, hTVRPre hByte hqD hconsD htvrT⟩

/-- **3/9. `ixvm.codec.write_u32_le` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_write_u32_le_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {g : FunId} {wNm tNm : String}
    {slope slack maxDepth bW dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeWT : wNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hwf : WorldHasFn wD (qualified (funName g)) [wNm, tNm]
      (vPrependWord4F d "_sb_u32" (.var wNm) (.var tNm)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (n : Nat) (vTail : Val) (nsTail : List Nat),
      n < 4294967296 → FirNatListVal cNil.key cCons.key nsTail vTail →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] =
          .ok (firPrependBytes cCons (CodecPrimSpec.encodeU32LE n) vTail)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (n : Nat) (vTail : Val) (nsTail : List Nat),
        n < 4294967296 ∧ FirNatListVal cNil.key cCons.key nsTail vTail ∧
        vs = [.lit (.nat n), vTail] ∧
        v = firPrependBytes cCons (CodecPrimSpec.encodeU32LE n) vTail)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨n, vT, nsT, hn, hNL, hvs, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hkl, hrun⟩ := hBody n vT nsT hn hNL
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vW _ _ _ htvrW t1 =>
  cases t1 with | @cons _ _ vTail _ _ _ htvrT t2 =>
  cases t2
  obtain ⟨nW, _, hnWLt, rfl, rfl⟩ := TVR_nat_inv htvrW
  obtain ⟨nsTail, hTailNL⟩ := TVR_dataByteList_exists_natList hByte htvrT
  have hTNeSb : ∀ sfx : String, tNm ≠ "_sb_u32" ++ sfx := by
    intro sfx heq; subst heq
    have : strHasPrefix "_sb_" ("_sb_u32" ++ sfx) = true := by unfold strHasPrefix; simp [String.toList_append]
    rw [this] at hNotSbT; cases hNotSbT
  have h0 : "_sb_u32_0" ≠ tNm := Ne.symm (hTNeSb "_0")
  have h1 : "_sb_u32_1" ≠ tNm := Ne.symm (hTNeSb "_1")
  have h2 : "_sb_u32_2" ≠ tNm := Ne.symm (hTNeSb "_2")
  have h3 : "_sb_u32_3" ≠ tNm := Ne.symm (hTNeSb "_3")
  have hw : "_sb_u32_w" ≠ tNm := Ne.symm (hTNeSb "_w")
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_vPrependWord4F d "_sb_u32" rfl rfl) evN
  obtain ⟨n, hW, hTail, vTailD, hnLt, evW, evTl, _, _, hTVRPre⟩ :=
    evalExprN_vPrependWord4F_bwd hu8 evBody
  obtain ⟨rfl, hWEq⟩ := evalExprN_var_eq_ab (by simp; rfl) evW
  have hnEq : n = nW :=
    fc.natCast_inj56 (by unfold natLimit; omega) hnWLt (Value.field.inj hWEq).symm
  subst hnEq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [h0, h1, h2, h3, hw, hNeWT]; rfl) evTl
  rw [hRet]
  exact ⟨_, ⟨n, vTail, nsTail, hnLt, hTailNL, rfl, rfl⟩, hTVRPre hByte hqD hconsD htvrT⟩

omit [DecidableEq F] in
/-- A list decoder may reuse input constructor metadata when returning the
untouched tail. The representation relation observes keys and fields only. -/
theorem TVR_dataByteList_representative {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {h : Heap F} {v v' : Val} {w : SourceValue F} {ns : List Nat}
    (hv : FirNatListVal cNil.key cCons.key ns v)
    (hv' : FirNatListVal cNil.key cCons.key ns v')
    (ht : TVR P cert (scanFeatures P) h (.data dByte) v w) :
    TVR P cert (scanFeatures P) h (.data dByte) v' w := by
  induction hv generalizing v' w with
  | @nil c hk =>
    cases hv' with
    | @nil c' hk' =>
      cases ht with
      | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
      | dataVal hn hd hc atIdx he ha hl hfs =>
        rw [hk, ← hk']
        exact .dataVal hn hd (by rwa [hk', ← hk]) atIdx (by rwa [hk', ← hk]) ha hl hfs
  | @cons c hk n ns tl _ ih =>
    cases hv' with
    | @cons c' hk' _ _ tl' ht' =>
      cases ht with
      | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
      | @dataVal _ D _ fl _ _ _ _ hn hd hc atIdx he ha hl hfs =>
        rw [L.hdata, Option.some.injEq] at hd
        subst D
        rcases L.hTwoCtors _ _ hc with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact False.elim (L.hKeyNe (h.symm.trans hk))
        rw [hk, ← hk']
        refine .dataVal hn L.hdata (by rwa [hk', ← hk]) atIdx (by rwa [hk', ← hk]) ha hl ?_
        cases hfs with
        | consPtr hp _ _ _ =>
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hp; cases hp
          · rw [hNat] at hp; cases hp
        | consInline hnp hhd htl =>
          refine .consInline hnp hhd ?_
          cases htl with
          | consInline hp _ _ => rw [L.hTailRep, L.hTailPtr] at hp; cases hp
          | consPtr hp haddr htail hnil =>
            rw [L.hTailRep] at htail
            exact .consPtr hp haddr (by rw [L.hTailRep]; exact ih ht' htail) hnil

/-- **4/9. `ixvm.codec.read_tag0` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag0_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag0") (some []) [.var sNm]) (stageBTagContF td false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      TagN0Bounds ns →
      match decodeTagN0Nat ns with
      | some (v, restNs) =>
        ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true 0 v vRest)
      | none =>
        ∃ rest, FirNatListVal cNil.key cCons.key ns rest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 rest)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨hBounds, rfl, hDec⟩ := vCodec_read_tag0_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  have run := hBody vIn ns hNL hBounds
  cases hD : decodeTagN0Nat ns with
  | none =>
    rw [hD] at hDec run; subst hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hNL hrest htvrIn
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun _ _ => rfl)
      (fun h => by cases h) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨val, restNs⟩; rw [hD] at hDec run
    obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hRNL hrest hRTVR
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := 0) (v := val) (fun _ => by decide) (fun _ => hvLt) (fun _ _ => rfl)
      (fun h => by cases h) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩

/-- **5/9. `ixvm.codec.read_tag2` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag2_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag2") (some []) [.var sNm]) (stageBTagContF td true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      TagN2Bounds ns →
      match decodeTagN2Nat ns with
      | some (flag, v, restNs) =>
        ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true flag v vRest)
      | none =>
        ∃ rest, FirNatListVal cNil.key cCons.key ns rest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 rest)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨hBounds, rfl, hDec⟩ := vCodec_read_tag2_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  have run := hBody vIn ns hNL hBounds
  cases hD : decodeTagN2Nat ns with
  | none =>
    rw [hD] at hDec run; subst hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hNL hrest htvrIn
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨fl, val, restNs⟩; rw [hD] at hDec run
    obtain ⟨hflLt, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hRNL hrest hRTVR
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := fl) (v := val)
      (fun _ => by have : U32.base = 4294967296 := rfl; omega) (fun _ => hvLt) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩

/-- **6/9. `ixvm.codec.read_tag4` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag4_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag4") (some []) [.var sNm]) (stageBTagContF td true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      TagN4Bounds ns →
      match decodeTagN4Nat ns with
      | some (flag, v, restNs) =>
        ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true flag v vRest)
      | none =>
        ∃ rest, FirNatListVal cNil.key cCons.key ns rest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 rest)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨hBounds, rfl, hDec⟩ := vCodec_read_tag4_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  have run := hBody vIn ns hNL hBounds
  cases hD : decodeTagN4Nat ns with
  | none =>
    rw [hD] at hDec run; subst hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hNL hrest htvrIn
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨fl, val, restNs⟩; rw [hD] at hDec run
    obtain ⟨hflLt, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hRNL hrest hRTVR
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := fl) (v := val)
      (fun _ => by have : U32.base = 4294967296 := rfl; omega) (fun _ => hvLt) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) ht evCont
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩, htvrOut⟩

/-- **7/9. `ixvm.codec.read_addr32` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_addr32_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {ad : StageBAddrDesc} {dd : CodecPrimLink.DigestWordsDesc}
    {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx dWords idxW bW : Nat}
    {cNil cCons cOut cWords : CtorInfo} {eNil eCons entry eW : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW (.data dByte))
    (hWordsK : ad.wordsKind = .digestStruct dd)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified ad.enumName = dataQName dOut)
    (hctOut : ad.mkCtor = ctorNameOf idx cOut.key)
    (hqW : qualified dd.enumName = dataQName dWords)
    (hctW : dd.mkCtor = ctorNameOf idxW cWords.key)
    (hOkWrap : stageBWrapBoolF (F := F) ad.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call (vCodecQual d "read_addr32") (some []) [.var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified ad.enumName) (some []) ad.mkCtor
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      match decodeAddr32Nat ns with
      | some (aws, restNs) =>
        ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
            .ok (.ctor cOut [L.okL.firBool true, firDigestWordsNat cWords aws, vRest])
      | none =>
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
          .ok (.ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) ad.okKind (e := .var "_c_ok") rfl,
      hasNoControl_stageBWrapWords8F]) evN
  obtain ⟨vA, h1, bindsA, evCall, hmA, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨rfl, hDec⟩ := vCodec_read_addr32_bwd_tvr fc hByte hqD hnilD hconsD hu8 hVC hNL htvrIn calA
  have hBuild : ∀ (ok : Bool) (aws : List Nat) (vRest : Val) (wRest : SourceValue F),
      aws.length = 8 → (∀ x ∈ aws, x < U32.base) →
      vA = .tuple [.field (if ok then (1 : F) else 0), .tuple (aws.map fun x => .field (x : F)), wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRest wRest →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, firDigestWordsNat cWords aws, vRest]) r := by
    intro ok aws vRest wRest hlen hlt hvA hRTVR
    subst hvA
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmA
    subst hmA; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vWsW, _, evWsW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    rw [hWordsK] at evWsW
    obtain ⟨rfl, htvrWs⟩ := evalExprN_stageBWrapWords8_bwd_tvr L.wordsL L.hWordsNoPtr hqW hctW
      hlen hlt (by simp) evWsW
    obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
    rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hWordsRep]; exact L.hWordsFieldNoPtr) (by rw [L.hWordsRep]; exact htvrWs) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  have run := hBody vIn ns hNL
  cases hD : decodeAddr32Nat ns with
  | none =>
    rw [hD] at hDec run
    obtain ⟨k, hk, hr⟩ := run
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩,
      hBuild false (List.replicate 8 0) vIn _ rfl (fun x hx => by simp at hx; subst hx; decide)
        (by simpa [List.replicate] using hDec) htvrIn⟩
  | some p =>
    rcases p with ⟨aws, restNs⟩; rw [hD] at hDec run
    obtain ⟨hlen, hlt, vRest, wRest, hRNL, hRTVR, hvA⟩ := hDec
    obtain ⟨rest, hrest, k, hk, hr⟩ := run
    have ht := TVR_dataByteList_representative hByte hRNL hrest hRTVR
    exact ⟨_, ⟨k, hk.trans (Nat.le_add_left _ _), hr⟩,
      hBuild true aws rest wRest hlen hlt hvA ht⟩

/-- **8/9. `ixvm.codec.skip_bytes_n` on `virtualOrigWorldAB`** (depth-indexed, exposing
`Nat.min n ns.length ≤ 8 * (d' + 1)` directly inside `hBody`, zero untouched-tail traversal!). -/
theorem stageB_skip_bytes_n_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {sd : StageBSkipDesc} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : SkipResLayout P cert dOut cOut idx entry rOk (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified sd.enumName = dataQName dOut)
    (hctOut : sd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) sd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified sd.enumName) (some []) sd.mkCtor [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∃ vRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vIn _ _ _ htvrIn t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) sd.okKind (e := .var "_c_ok") rfl]) evN
  obtain ⟨vSk, h1, bindsSk, evCall, hmSk, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vN', vS', _, _, hltSub, evN', evS, calSk⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
  obtain ⟨rfl, hMinSub, hDec⟩ := vCodec_skip_bytes_n_bwd_tvr fc hByte hqD hnilD hconsD hVC dSub hnLt hNL htvrIn calSk
  have hMinBound : Nat.min n ns.length ≤ 8 * (d' + 1) := Nat.le_trans hMinSub (by omega)
  have hBuild : ∀ (ok : Bool) (vRest : Val) (wRest : SourceValue F),
      vSk = .tuple [.field (if ok then (1 : F) else 0), wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRest wRest →
      TVR P cert (scanFeatures P) h' (.data dOut) (.ctor cOut [L.okL.firBool ok, vRest]) r := by
    intro ok vRest wRest hvSk hRTVR
    subst hvSk
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSk
    subst hmSk; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vRW, _, evRW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC2
    rcases haOut with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  have run := hBody d' n vIn ns hnLt hNL hMinBound
  by_cases hle : n ≤ ns.length
  · simp only [hle, ↓reduceIte] at hDec run
    obtain ⟨vRest, wRest, hRNL, hRTVR, hvSk⟩ := hDec
    obtain ⟨rest, hrest, hr⟩ := run
    exact ⟨_, hr, hBuild true rest wRest hvSk
      (TVR_dataByteList_representative hByte hRNL hrest hRTVR)⟩
  · simp only [hle, ↓reduceIte] at hDec run
    exact ⟨_, run,
      hBuild false vIn _ hDec htvrIn⟩

/-- **9/9. `ixvm.codec.read_bytes_slice` on `virtualOrigWorldAB`** (depth-indexed, exposing
`Nat.min n ns.length ≤ 8 * (d' + 1)` directly inside `hBody`, zero untouched-tail traversal!). -/
theorem stageB_read_bytes_slice_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {bd : StageBBytesDesc} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk (.data dByte) (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified bd.enumName = dataQName dOut)
    (hctOut : bd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) bd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified bd.enumName) (some []) bd.mkCtor
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∃ vSl vRest,
          FirNatListVal cNil.key cCons.key (ns.take n) vSl ∧
          FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vSl, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, .ctor cNil [], vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d vs v =>
      ∃ k, k ≤ (slope + 1) * (d + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ h => h)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vIn _ _ _ htvrIn t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) bd.okKind (e := .var "_c_ok") rfl]) evN
  obtain ⟨vSl, h1, bindsSl, evCall, hmSl, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vN', vS', _, _, hltSub, evN', evS, calSl⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
  obtain ⟨ext1, hMinSub, hDec⟩ := vCodec_read_bytes_slice_bwd_tvr fc hByte hqD hnilD hconsD hVC dSub hnLt hNL htvrIn calSl
  have hMinBound : Nat.min n ns.length ≤ 8 * (d' + 1) := Nat.le_trans hMinSub (by omega)
  have hBuild : ∀ (ok : Bool) (vSlF vRestF : Val) (wSl wRest : SourceValue F),
      vSl = .tuple [.field (if ok then (1 : F) else 0), wSl, wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vSlF wSl →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRestF wRest →
      TVR P cert (scanFeatures P) h' (.data dOut) (.ctor cOut [L.okL.firBool ok, vSlF, vRestF]) r := by
    intro ok vSlF vRestF wSl wRest hvSl hSlTVR hRTVR
    subst hvSl
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSl
    subst hmSl; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vSlW, _, evSlW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evSlW
    obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
    rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr) (by rw [L.hSliceRep]; exact hSlTVR) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  have run := hBody d' n vIn ns hnLt hNL hMinBound
  by_cases hle : n ≤ ns.length
  · simp only [hle, ↓reduceIte] at hDec run
    obtain ⟨vSlF, wSl, vRestF, wRest, hSlNL, hSlTVR, hRNL, hRTVR, hvSl⟩ := hDec
    obtain ⟨sl, rest, hsl, hrest, hr⟩ := run
    exact ⟨_, hr, hBuild true sl rest wSl wRest hvSl
      (TVR_dataByteList_representative hByte hSlNL hsl hSlTVR)
      (TVR_dataByteList_representative hByte hRNL hrest hRTVR)⟩
  · simp only [hle, ↓reduceIte] at hDec run
    obtain ⟨wNil, hNilTVR, hvSl⟩ := hDec
    exact ⟨_, run,
      hBuild false (.ctor cNil []) vIn wNil _ hvSl hNilTVR (htvrIn.extend ext1)⟩

/-! ### 5.3 Master 31-Binding Stage A × Stage B `BigBoundHookBelow` Assembly -/

/-- **Stage A × Stage B Master `BigBoundHookBelow` on `virtualOrigWorldAB`
(`bigBoundHookBelow_virtualOrigWorldAB`):**
strictly generalizes `StreamElimBridge.bigBoundHookBelow_virtualOrigWorld` to all **31**
certified bindings (`21 D-free kp/bp + 1 optional f13 + 9 Stage B stream-typed ops`):
- every non-special bound function transfers directly to `hBoundOpt` (on `wOpt`) via
  `evalFnN_virtualOrigWorldAB_to_wOpt` (ZERO new `hBody` proofs!),
- optional `f13` (`blake3.hash_words`) discharges via `hBoundF13`, and
- every `sp ∈ stageBSpecs` discharges via `hBoundStageB` (populated by the 9 zero-adapter
  theorems above!). -/
theorem bigBoundHookBelow_virtualOrigWorldAB {skip : List String} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundFids : List FunId} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d (boundFids.map funName) f13Spec? stageBSpecs subNames = true)
    (hBoundOpt : ∀ g ∈ boundFids,
      (∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName) →
      (∀ sp ∈ stageBSpecs, funName g ≠ sp.fnName) →
      subNames.contains (qualified (funName g)) = true ∧
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r)
    (hBoundF13 : ∀ spec, f13Spec? = some spec → ∀ g ∈ boundFids, funName g = spec.fnName →
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (virtualOrigWorldAB
            (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r)
    (hBoundStageB : ∀ sp ∈ stageBSpecs, ∀ g ∈ boundFids, funName g = sp.fnName →
      BigBoundSoundRelativeBelow P cert plan
        (virtualOrigWorldAB
          (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
          lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
        g (qualified (funName g)) slope slack maxDepth) :
    CodecBytesBoundSound.BigBoundHookBelow P cert plan
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
      boundFids (some (slope, slack)) maxDepth := by
  intro g hg fd hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ funName g = spec.fnName
  · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
    exact hBoundF13 spec hsp g hg hfnEq hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  · by_cases hIsSB : ∃ sp ∈ stageBSpecs, funName g = sp.fnName
    · obtain ⟨sp, hsp, hfnEq⟩ := hIsSB
      obtain ⟨_, hchip, hbody, hred⟩ := hBoundStageB sp hsp g hg hfnEq
      obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk
        (hred d' hdLt ws h r h' evOrig)
      obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
      exact ⟨k, v, hk, hrun, hbtvr⟩
    · have hNotF13 : ∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName :=
        fun spec hsp heq => hIsF13 ⟨spec, hsp, heq⟩
      have hNotSB : ∀ sp ∈ stageBSpecs, funName g ≠ sp.fnName :=
        fun sp hsp heq => hIsSB ⟨sp, hsp, heq⟩
      obtain ⟨hSubG, hOptG⟩ := hBoundOpt g hg hNotF13 hNotSB
      have evOpt := evalFnN_virtualOrigWorldAB_to_wOpt hlib hSubClosed (Or.inr hSubG) evOrig
      exact hOptG hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOpt

end StageBBackwardBound

/-! ## Section 6: Axiom Fences (Strictly `[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bigLoweredWorld_virtualOrigWorldAB_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_virtualOrigWorldAB_of_check

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bound_call_stageB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_call_stageB_spec

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.streamWorldBridgeN_of_virtualOrigWorldAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamWorldBridgeN_of_virtualOrigWorldAB

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageABVirtualWorldFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageABVirtualWorldFacts_of_check

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_digest_to_stream_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_digest_to_stream_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_prepend_digest_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_prepend_digest_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_write_u32_le_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_write_u32_le_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag0_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag0_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag2_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag2_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag4_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag4_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_addr32_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_addr32_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_skip_bytes_n_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_skip_bytes_n_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_bytes_slice_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_bytes_slice_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bigBoundHookBelow_virtualOrigWorldAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookBelow_virtualOrigWorldAB

end AxiomFences

end IxCC.AiurBackend.StreamElimStageBBridge

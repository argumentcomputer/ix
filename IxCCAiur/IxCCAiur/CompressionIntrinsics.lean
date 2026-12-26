import IxCCAiur.CompressionIntrinsicsDefs
import IxCCAiur.CompiledCert
import Batteries.Tactic.OpenPrivate

/-! # Plainness Preservation, Alias Soundness & AliasedTypedCert (`IxCCAiur.CompressionIntrinsics`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsics

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF isPlainExpr_map
   vE litE letE seqE matchE callE addE subE assertion entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv evalExpr_var_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_literal_inv evalExpr_let_wildcard_inv
   evalExpr_assertEq_inv evalExpr_tuple2_inv)
open IxCC.AiurBackend.World (checkFunction checkFunction_sound worldHasFn_of_check)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty TableTier)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.FieldLower (FieldOp fieldOpExpr fieldOpBody isPlainExpr_fieldOpExpr isPlainExpr_fieldOpBody)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.WitnessIO
  (byteStreamTy kzgInputTy DataByteListDesc DataByteListRel ByteStreamRel
   starkIOModule kzgIOModule ixvmIOModule
   checkStarkIOFunctions checkKzgIOFunctions checkIxvmIOFunctions)
open private fields32ToDataByteListExprOf dataByteListToStreamFnsOf streamToDataByteListFnsOf dataByteListToAddr32FnsOf byteListToStreamCall? byteListToStreamAdapters byteListToAddr32Call? byteListToAddr32Adapters streamToByteListCall? streamToByteListAdapters fields32ToByteListExpr? unwrapScalarParam unwrapScalarParams wrapScalarResult unwrapDigestWordsParam unwrapChannelWordsArgs finishStreamResult extArrayTy extTupleTy blake3DigestTy dedupFnsByName from IxCCAiur.CompressionIntrinsicsDefs

/-! ## Section 4: Plainness Preservation Theorems (`Lower.isPlainExpr = true`, Zero `sorry`) -/

private theorem isPlainList_vars (ns : List String) :
    isPlainList (ns.map vE) = true := by
  induction ns with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem isPlainList_paramVars (ps : List (String × Lower.Ty)) :
    isPlainList (ps.map fun p => vE p.1) = true := by
  induction ps with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

/-- Every expression produced by `compressionOpExpr` is plain (`isPlainExpr = true`)
whenever its operand expressions are plain. -/
theorem compressionOp_plain {op : CompressionOp} {xs : List Expr} {e : Expr}
    (h : compressionOpExpr op xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  cases op with
  | field fop =>
    exact isPlainExpr_fieldOpExpr h hxs
  | goldilocks gop =>
    simp only [compressionOpExpr] at h
    split at h
    · cases h
    · split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, hxs]
      · cases gop <;>
          rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩⟩⟩⟩ <;>
          simp only [Option.some.injEq, reduceCtorEq] at h
        all_goals subst h
        all_goals simp only [isPlainList, Bool.and_true, Bool.and_eq_true] at hxs
        all_goals simp [callE, isPlainExpr, isPlainList, hxs]
  | blake3 bop =>
    cases bop <;> simp only [compressionOpExpr] at h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
    · cases h
    · cases h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
    · cases h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
  | witness wop =>
    simp only [compressionOpExpr] at h
    split at h
    · cases h
    · split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, hxs]
      · cases h

private theorem isPlainExpr_fields32ToDataByteListExprOf
    (s : DataByteListSpec) (fsVar : String) :
    isPlainExpr (fields32ToDataByteListExprOf s fsVar) = true := by
  rcases s with ⟨d, hObj, tObj⟩
  cases tObj with
  | true =>
    simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToTailObjByteListExpr]
  | false =>
    cases hObj with
    | true =>
      simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToObjByteListExpr]
    | false =>
      simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToDataByteListExpr]

private theorem dataByteListToStreamFnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ dataByteListToStreamFnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [dataByteListToStreamFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact WitnessIO.isPlainExpr_objSpineToStreamBody d
    · exact WitnessIO.isPlainExpr_tailObjByteListToStreamBody d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_objByteListToStreamBody d
    | false =>
      simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_dataByteListToStreamBody d

private theorem streamToDataByteListFnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ streamToDataByteListFnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [streamToDataByteListFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact WitnessIO.isPlainExpr_streamToObjSpineBody d
    · exact WitnessIO.isPlainExpr_streamToTailObjByteListBody d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_streamToObjByteListBody d
    | false =>
      simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_streamToDataByteListBody d

private theorem dataByteListToAddr32FnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ dataByteListToAddr32FnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [dataByteListToAddr32FnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact WitnessIO.isPlainExpr_tailObjByteListToAddr32Body d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [dataByteListToAddr32FnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_objByteListToAddr32Body d
    | false =>
      simp only [dataByteListToAddr32FnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_dataByteListToAddr32Body d

private theorem byteListToStreamCall?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bs : String} {bsTy : Lower.Ty} {e : Expr}
    (h : byteListToStreamCall? enums objBL bs bsTy = some e) :
    isPlainExpr e = true := by
  unfold byteListToStreamCall? at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · injection h with h; subst h; rfl
    · split at h
      · cases objBL with
        | none => cases h
        | some dObj => simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl
      · cases h

private theorem byteListToAddr32Call?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {key : String} {keyTy : Lower.Ty} {e : Expr}
    (h : byteListToAddr32Call? enums objBL key keyTy = some e) :
    isPlainExpr e = true := by
  unfold byteListToAddr32Call? at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj => simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl
    · cases h

private theorem streamToByteListCall?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {resultTy : Lower.Ty} {raw e : Expr}
    (hraw : isPlainExpr raw = true)
    (h : streamToByteListCall? enums objBL resultTy raw = some e) :
    isPlainExpr e = true := by
  unfold streamToByteListCall? at h
  split at h
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj =>
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        simp [callE, isPlainExpr, isPlainList, hraw]
    · cases h

private theorem fields32ToByteListExpr?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {resultTy : Lower.Ty} {fsVar : String} {e : Expr}
    (h : fields32ToByteListExpr? enums objBL resultTy fsVar = some e) :
    isPlainExpr e = true := by
  unfold fields32ToByteListExpr? at h
  split at h
  · injection h with h; subst h; exact isPlainExpr_fields32ToDataByteListExprOf _ _
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj =>
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact WitnessIO.isPlainExpr_fields32ToObjSpineExpr dObj fsVar
    · cases h

private theorem byteListToStreamAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bsTy : Lower.Ty) :
    ∀ g ∈ byteListToStreamAdapters enums objBL bsTy, isPlainExpr g.body = true := by
  intro g hg
  unfold byteListToStreamAdapters at hg
  split at hg
  · exact dataByteListToStreamFnsOf_plain _ g hg
  · split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
      exact isPlainExpr_limbsByteListToStreamBody _
    · split at hg
      · cases objBL with
        | none => cases hg
        | some dObj =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
          exact WitnessIO.isPlainExpr_objSpineToStreamBody dObj
      · cases hg

private theorem byteListToAddr32Adapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (keyTy : Lower.Ty) :
    ∀ g ∈ byteListToAddr32Adapters enums objBL keyTy, isPlainExpr g.body = true := by
  intro g hg
  unfold byteListToAddr32Adapters at hg
  split at hg
  · exact dataByteListToAddr32FnsOf_plain _ g hg
  · split at hg
    · cases objBL with
      | none => cases hg
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact WitnessIO.isPlainExpr_objSpineToAddr32Body dObj
    · cases hg

private theorem streamToByteListAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (resultTy : Lower.Ty) :
    ∀ g ∈ streamToByteListAdapters enums objBL resultTy, isPlainExpr g.body = true := by
  intro g hg
  unfold streamToByteListAdapters at hg
  split at hg
  · exact streamToDataByteListFnsOf_plain _ g hg
  · split at hg
    · cases objBL with
      | none => cases hg
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact WitnessIO.isPlainExpr_streamToObjSpineBody dObj
    · cases hg

private theorem unwrapScalarParam_plain {p : String × Lower.Ty} {e : Expr} {w : Expr → Expr}
    (h : unwrapScalarParam p = some (e, w)) :
    isPlainExpr e = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true := by
  unfold unwrapScalarParam at h
  split at h
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, fun _ hb => hb⟩
  · split at h
    · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, fun body hb => by simp [isPlainExpr, vE, hb]⟩
    · cases h

private theorem unwrapScalarParams_plain :
    ∀ {ps : List (String × Lower.Ty)} {es : List Expr} {w : Expr → Expr},
      unwrapScalarParams ps = some (es, w) →
      isPlainList es = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true
  | [], _, _, h => by
    simp only [unwrapScalarParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hb => hb⟩
  | p :: ps, _, _, h => by
    unfold unwrapScalarParams at h
    cases h1 : unwrapScalarParam p with
    | none => rw [h1] at h; cases h
    | some ew1 =>
      rcases ew1 with ⟨e1, w1⟩
      rw [h1] at h
      cases h2 : unwrapScalarParams ps with
      | none => rw [h2] at h; cases h
      | some ew2 =>
        rcases ew2 with ⟨es2, w2⟩
        rw [h2] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨he1, hw1⟩ := unwrapScalarParam_plain h1
        obtain ⟨hes2, hw2⟩ := unwrapScalarParams_plain h2
        exact ⟨by simp [isPlainList, he1, hes2], fun body hb => hw1 _ (hw2 _ hb)⟩

private theorem wrapScalarResult_plain {resultTy : Lower.Ty} {e out : Expr}
    (h : wrapScalarResult resultTy e = some out) (he : isPlainExpr e = true) :
    isPlainExpr out = true := by
  unfold wrapScalarResult at h
  split at h
  · injection h with h; subst h; exact he
  · split at h
    · injection h with h; subst h; simp [Lower.natE, Lower.mk, isPlainExpr, isPlainList, he]
    · cases h

private theorem unwrapDigestWordsParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {wordEs : List Expr} {wrap : Expr → Expr}
    (h : unwrapDigestWordsParam enums p = some (wordEs, wrap)) :
    isPlainList wordEs = true ∧
      ∀ body, isPlainExpr body = true → isPlainExpr (wrap body) = true := by
  unfold unwrapDigestWordsParam at h
  cases hf : findDigestWordsSpec enums p.2 with
  | none => rw [hf] at h; cases h
  | some dw =>
    rcases dw with ⟨dKey, isObjs⟩
    rw [hf] at h
    injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨isPlainList_vars _, fun body hb => by simp [isPlainExpr, vE, hb]⟩

private theorem unwrapChannelWordsArgs_plain {enums : List Aiur.Generic.EnumDecl}
    {params : List (String × Lower.Ty)} {chE : Expr} {wordEs : List Expr} {wrap : Expr → Expr}
    (h : unwrapChannelWordsArgs enums params = some (chE, wordEs, wrap)) :
    isPlainExpr chE = true ∧ isPlainList wordEs = true ∧
      ∀ body, isPlainExpr body = true → isPlainExpr (wrap body) = true := by
  unfold unwrapChannelWordsArgs at h
  split at h
  · rename_i pCh pKey
    cases h1 : unwrapScalarParam pCh with
    | none => rw [h1] at h; cases h
    | some ew1 =>
      rcases ew1 with ⟨c1, w1⟩
      rw [h1] at h
      cases h2 : unwrapDigestWordsParam enums pKey with
      | none => rw [h2] at h; cases h
      | some ew2 =>
        rcases ew2 with ⟨ws2, w2⟩
        rw [h2] at h
        injection h with h
        obtain ⟨rfl, hrest⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
        obtain ⟨hc1, hw1⟩ := unwrapScalarParam_plain h1
        obtain ⟨hws2, hw2⟩ := unwrapDigestWordsParam_plain h2
        exact ⟨hc1, hws2, fun body hb => hw1 _ (hw2 _ hb)⟩
  · rename_i pCh p0 p1 p2 p3 p4 p5 p6 p7
    cases hu : unwrapScalarParams [pCh, p0, p1, p2, p3, p4, p5, p6, p7] with
    | none => rw [hu] at h; cases h
    | some ew =>
      rcases ew with ⟨es, w⟩
      rw [hu] at h
      cases es with
      | nil => cases h
      | cons c1 ws =>
        injection h with h
        obtain ⟨rfl, hrest⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
        obtain ⟨hes, hw⟩ := unwrapScalarParams_plain hu
        simp only [isPlainList, Bool.and_eq_true] at hes
        exact ⟨hes.1, hes.2, hw⟩
  · cases h

private theorem assertWordsEq8_plain (digVar : String) :
    ∀ (ws : List Expr) (i : Nat) (body : Expr),
      isPlainList ws = true → isPlainExpr body = true →
      isPlainExpr (assertWordsEq8 digVar ws i body) = true
  | [], _, _, _, hb => hb
  | w :: ws, i, body, hws, hb => by
    simp only [isPlainList, Bool.and_eq_true] at hws
    simp only [assertWordsEq8, Lower.seqE, isPlainExpr, isPlainList, vE,
      hws.1, Bool.and_true, Bool.true_and]
    exact assertWordsEq8_plain digVar ws (i + 1) body hws.2 hb

private theorem authStreamExpr_plain {streamExpr outOfStream : Expr} {expectedWords : List Expr}
    (hs : isPlainExpr streamExpr = true) (hw : isPlainList expectedWords = true)
    (ho : isPlainExpr outOfStream = true) :
    isPlainExpr (authStreamExpr streamExpr expectedWords outOfStream) = true := by
  simp only [authStreamExpr, letE, callE, vE, isPlainExpr, isPlainList,
    hs, Bool.true_and, Bool.and_true]
  exact assertWordsEq8_plain "_auth_dig" expectedWords 0 outOfStream hw ho

private theorem finishStreamResult_plain {enums : List Aiur.Generic.EnumDecl}
    {objByteList? : Option WitnessIO.DataByteListDesc}
    {resultTy : Lower.Ty} {raw out : Expr}
    (hraw : isPlainExpr raw = true)
    (h : finishStreamResult enums objByteList? resultTy raw = some out) :
    isPlainExpr out = true := by
  unfold finishStreamResult at h
  split at h
  · injection h with h; subst h; exact hraw
  · exact streamToByteListCall?_plain hraw h

private theorem isPlainExpr_wrapExtGlStructResult (s : ExtGlStructSpec) {raw : Expr}
    (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapExtGlStructResult s raw) = true := by
  unfold wrapExtGlStructResult
  rcases s with ⟨_, _, o0, o1, o2⟩
  cases o0 <;> cases o1 <;> cases o2 <;>
    simp [letE, Lower.natE, Lower.mk, vE, isPlainExpr, isPlainList, hraw]

private theorem isPlainList_map_u64Byte (isObjs : List Bool) :
    ∀ (is : List Nat),
      isPlainList (is.map fun i =>
        let b := callE "UInt8::to_field" [.index (vE "_cg_u64b") i]
        if isObjs.getD i false then Lower.natE b else b) = true
  | [] => rfl
  | i :: rest => by
    simp only [List.map_cons, isPlainList, Bool.and_eq_true]
    refine ⟨?_, isPlainList_map_u64Byte isObjs rest⟩
    cases isObjs.getD i false <;> rfl

private theorem isPlainExpr_wrapU64BytesResult (d : WitnessIO.DigestWordsDesc)
    (isObjs : List Bool) {raw : Expr} (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapU64BytesResult d isObjs raw) = true := by
  simp only [wrapU64BytesResult, letE, isPlainExpr, hraw, Bool.true_and]
  exact isPlainList_map_u64Byte isObjs (List.range 8)

private theorem isPlainExpr_wrapDigest32Result (s : U32StructSpec) {raw : Expr}
    (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapDigest32Result s raw) = true := by
  simp [wrapDigest32Result, letE, vE, isPlainExpr, isPlainList, hraw, List.range_succ]

private theorem isPlainExpr_blake3CompressStructBody (sCv sM sOut : U32StructSpec)
    (cv m ctrLo ctrHi blockLen flags : String) :
    isPlainExpr (blake3CompressStructBody sCv sM sOut cv m ctrLo ctrHi blockLen flags) = true := by
  unfold blake3CompressStructBody
  simp only [isPlainExpr, isPlainList, vE, letE, callE, Bool.and_true, Bool.true_and]
  exact isPlainExpr_wrapDigest32Result sOut (by
    simp [isPlainExpr, isPlainList, List.range_succ])

private theorem isPlainExpr_wrapFieldDigest32Result (d : WitnessIO.DigestWordsDesc)
    (isObjs : List Bool) {raw : Expr} (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapFieldDigest32Result d isObjs raw) = true := by
  simp only [wrapFieldDigest32Result, letE, callE, isPlainExpr, isPlainList, hraw,
    WitnessIO.isPlainExpr_fields8ToDigestWordsMixedExpr, Bool.and_true]

private theorem isPlainExpr_blake3CompressFieldStructBody (sCv sM : FieldWordsStructSpec)
    (dOut : WitnessIO.DigestWordsDesc) (outIsObjs : List Bool)
    (cv m ctrLo ctrHi blockLen flags : String)
    (loIsObj hiIsObj lenIsObj flIsObj : Bool) :
    isPlainExpr (blake3CompressFieldStructBody sCv sM dOut outIsObjs
      cv m ctrLo ctrHi blockLen flags loIsObj hiIsObj lenIsObj flIsObj) = true := by
  unfold blake3CompressFieldStructBody
  simp only [isPlainExpr, isPlainList, vE, letE, callE, Bool.and_true, Bool.true_and]
  exact isPlainExpr_wrapFieldDigest32Result dOut outIsObjs (by
    simp [isPlainExpr, isPlainList, List.range_succ])

private theorem isPlainExpr_wrapDigestBytesResult (s : DigestBytesStructSpec) (fsVar : String) :
    isPlainExpr (wrapDigestBytesResult s fsVar) = true := by
  have hInner : ∀ w : Nat, ∀ js : List Nat,
      isPlainList (js.map fun j =>
        let e : Expr := .index (vE fsVar) (8 * w + j)
        if s.u64IsObjs.getD j false then Lower.natE e else e) = true := by
    intro w js
    induction js with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      split <;> rfl
  have hOuter : ∀ ws : List Nat,
      isPlainList (ws.map fun w =>
        (Expr.construct s.u64Desc.enumName (some []) s.u64Desc.mkCtor
          ((List.range 8).map fun j =>
            let e : Expr := .index (vE fsVar) (8 * w + j)
            if s.u64IsObjs.getD j false then Lower.natE e else e))) = true := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.map_cons, isPlainList, isPlainExpr, hInner w (List.range 8), ih, Bool.and_self]
  simpa [wrapDigestBytesResult, isPlainExpr] using hOuter (List.range 4)

private theorem isPlainExpr_blake3MmcsCompressBody (sA sB sOut : DigestBytesStructSpec)
    (a b : String) :
    isPlainExpr (blake3MmcsCompressBody sA sB sOut a b) = true := by
  have hVars : ∀ (pfx : String) (is : List Nat),
      isPlainList (is.map fun i => vE (pfx ++ String.ofList (Lower.natDigits i))) = true := by
    intro pfx is
    induction is with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      rfl
  have hLits : ∀ ns : List Nat, isPlainList (ns.map litE) = true := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      rfl
  have hWords : ∀ arrVar : String, isPlainList (u32WordsFromAddrVar arrVar) = true := by
    intro arrVar
    simp [u32WordsFromAddrVar, callE, vE, isPlainExpr, isPlainList, List.range_succ]
  have hApp : ∀ xs ys : List Expr,
      isPlainList xs = true → isPlainList ys = true → isPlainList (xs ++ ys) = true := by
    intro xs ys hx hy
    induction xs with
    | nil => exact hy
    | cons x rest ih =>
      simp only [List.cons_append, isPlainList, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩
  have hv : ∀ x : String, isPlainExpr (vE x) = true := fun _ => rfl
  have hl : ∀ n : Nat, isPlainExpr (litE n) = true := fun _ => rfl
  unfold blake3MmcsCompressBody
  simp only [letE, callE, isPlainExpr, isPlainList, Bool.and_true,
    hVars, hLits, hWords, hApp, hv, hl, isPlainExpr_wrapDigestBytesResult, List.replicate]

private theorem isPlainExpr_extCallWrap (enums : List Aiur.Generic.EnumDecl)
    (qname : String) (resultTy : Lower.Ty)
    {args : List Expr} (hargs : isPlainList args = true) {e : Expr}
    (h : (if resultTy == extArrayTy then some (callE qname args)
          else if resultTy == extTupleTy then
            some (letE "_cg_ext" (callE qname args)
              (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
          else match findExtGlStructSpec enums resultTy with
            | some sRes => some (wrapExtGlStructResult sRes (callE qname args))
            | none => none) = some e) :
    isPlainExpr e = true := by
  split at h
  · injection h with h; subst h
    simp [callE, isPlainExpr, hargs]
  · split at h
    · injection h with h; subst h
      simp [letE, callE, vE, isPlainExpr, isPlainList, hargs]
    · cases hf : findExtGlStructSpec enums resultTy with
      | none => simp [hf] at h
      | some sRes =>
        simp only [hf, Option.some.injEq] at h; subst h
        exact isPlainExpr_wrapExtGlStructResult sRes (by simp [callE, isPlainExpr, hargs])

/-- Every function body produced by `compressionOpBody` is plain (`isPlainExpr = true`). -/
theorem compressionOpBody_plain {op : CompressionOp} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl}
    {objByteList? : Option WitnessIO.DataByteListDesc} {byteListAsStream : Bool} {e : Expr}
    (h : compressionOpBody op params resultTy enums objByteList? byteListAsStream = some e) :
    isPlainExpr e = true := by
  cases op with
  | field fop =>
    simp only [compressionOpBody] at h
    split at h
    · exact isPlainExpr_fieldOpBody h
    · cases h
  | goldilocks gop =>
    simp only [compressionOpBody] at h
    split at h
    · cases params with
      | nil => cases h
      | cons p rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          rcases p with ⟨v, vTy⟩
          cases hf : findDigestWordsSpec enums resultTy with
          | none => simp [hf] at h
          | some dw =>
            rcases dw with ⟨dOut, isObjs⟩
            simp only [hf] at h
            split at h
            · injection h with h; subst h
              exact isPlainExpr_wrapU64BytesResult dOut isObjs rfl
            · cases hu : unwrapScalarParam (v, vTy) with
              | none => simp [hu] at h
              | some vw =>
                rcases vw with ⟨vE', wrap⟩
                simp only [hu, Option.some.injEq] at h; subst h
                obtain ⟨hvE', hwrap⟩ := unwrapScalarParam_plain hu
                exact hwrap _ (isPlainExpr_wrapU64BytesResult dOut isObjs
                  (by simp [callE, isPlainExpr, isPlainList, hvE']))
    · split at h
      · split at h
        · injection h with h; subst h
          simp [callE, isPlainExpr, isPlainList_paramVars]
        · cases h
      · split at h
        · split at h
          · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · split at h
            · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
            · split at h
              · rename_i sa sb
                rw [Option.map_eq_some_iff] at h
                rcases h with ⟨inner, hopt, rfl⟩
                have hInner := isPlainExpr_extCallWrap enums _ _
                  (by simp [isPlainList, vE, isPlainExpr]) hopt
                simp [isPlainExpr, isPlainList, vE, hInner]
              · cases h
        · split at h
          · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · split at h
            · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
            · split at h
              · rename_i sa
                rw [Option.map_eq_some_iff] at h
                rcases h with ⟨inner, hopt, rfl⟩
                have hInner := isPlainExpr_extCallWrap enums _ _
                  (by simp [isPlainList, vE, isPlainExpr]) hopt
                simp [isPlainExpr, vE, hInner]
              · cases h
        · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · cases h
  | blake3 bop =>
    cases bop with
    | compress =>
      simp only [compressionOpBody] at h
      rcases params with _ | ⟨⟨cv, cvTy⟩, _ | ⟨⟨m, mTy⟩, _ | ⟨⟨ctrLo, tLo⟩, _ | ⟨⟨ctrHi, tHi⟩, _ | ⟨⟨blockLen, tLen⟩, _ | ⟨⟨flags, tFl⟩, _ | _⟩⟩⟩⟩⟩⟩
      all_goals try cases h
      dsimp only at h
      split at h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_blake3CompressStructBody _ _ _ _ _ _ _ _ _
        · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_blake3CompressFieldStructBody _ _ _ _ _ _ _ _ _ _ _ _ _ _
          · cases h
        · cases h
    | mmcsCompress =>
      simp only [compressionOpBody] at h
      rcases params with _ | ⟨⟨a, aTy⟩, _ | ⟨⟨b, bTy⟩, _ | _⟩⟩
      all_goals try cases h
      dsimp only at h
      split at h
      · injection h with h; subst h
        exact isPlainExpr_blake3MmcsCompressBody _ _ _ _ _
      · cases h
    | hash =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          have hDigestBranch : ∀ (bsStream? : Option Expr),
              (∀ x, bsStream? = some x → isPlainExpr x = true) →
              (let bsS? := if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?
               match bsS?, findU32StructSpec enums 8 resultTy with
               | some bsStream, some sOut =>
                 some (wrapDigest32Result sOut (callE "Blake3::hash" [bsStream]))
               | _, _ =>
                 match bsS?, findDigestWordsSpec enums resultTy with
                 | some bsStream, some (dOut, isObjs) =>
                   some (wrapFieldDigest32Result dOut isObjs (callE "Blake3::hash" [bsStream]))
                 | _, _ =>
                   if byteListAsStream && p1.2 == WitnessIO.byteStreamTy && resultTy == WitnessIO.byteStreamTy then
                     some (callE "IxVMIO::address_to_stream"
                       [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE p1.1]]])
                   else if p1.2 == WitnessIO.byteStreamTy && resultTy == blake3DigestTy then
                     some (callE "Blake3::hash" [vE p1.1])
                   else none) = some e → isPlainExpr e = true := by
            intro bsStream? hbsPlain0 hdb
            dsimp only at hdb
            have hbsPlain : ∀ bsStream,
                (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?) = some bsStream →
                isPlainExpr bsStream = true := by
              intro bsStream hbs
              split at hbs
              · injection hbs with hbs; subst hbs; rfl
              · exact hbsPlain0 _ hbs
            cases hs2 : (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?) with
            | some bsStream =>
              cases hd2 : findU32StructSpec enums 8 resultTy with
              | some sOut =>
                simp only [hs2, hd2, Option.some.injEq] at hdb; subst hdb
                exact isPlainExpr_wrapDigest32Result sOut
                  (by simp [callE, isPlainExpr, isPlainList, hbsPlain _ hs2])
              | none =>
                cases hd3 : findDigestWordsSpec enums resultTy with
                | some dw =>
                  rcases dw with ⟨dOut, isObjs⟩
                  simp only [hs2, hd2, hd3, Option.some.injEq] at hdb; subst hdb
                  exact isPlainExpr_wrapFieldDigest32Result dOut isObjs
                    (by simp [callE, isPlainExpr, isPlainList, hbsPlain _ hs2])
                | none =>
                  simp only [hs2, hd2, hd3] at hdb
                  split at hdb
                  · injection hdb with hdb; subst hdb; rfl
                  · split at hdb
                    · injection hdb with hdb; subst hdb; rfl
                    · cases hdb
            | none =>
              simp only [hs2] at hdb
              split at hdb
              · injection hdb with hdb; subst hdb; rfl
              · split at hdb
                · injection hdb with hdb; subst hdb; rfl
                · cases hdb
          cases hs : byteListToStreamCall? enums
              (objByteList?.orElse fun _ =>
                ((findDataByteListSpec enums resultTy).orElse fun _ =>
                  findDataByteListSpec enums p1.2).map (·.desc)) p1.1 p1.2 with
          | some bsStream =>
            cases ho : fields32ToByteListExpr? enums
                (objByteList?.orElse fun _ =>
                  ((findDataByteListSpec enums resultTy).orElse fun _ =>
                    findDataByteListSpec enums p1.2).map (·.desc)) resultTy "_b3_fs" with
            | some outExpr =>
              simp only [hs, ho, Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList,
                byteListToStreamCall?_plain hs, fields32ToByteListExpr?_plain ho]
            | none =>
              simp only [hs, ho] at h
              exact hDigestBranch (some bsStream) (fun _ hx => by
                injection hx with hx; subst hx; exact byteListToStreamCall?_plain hs) h
          | none =>
            simp only [hs] at h
            exact hDigestBranch none (fun _ hx => by cases hx) h
        | cons _ _ => cases h
      | nil => cases h
    | hashWords =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          have hbsPlain : ∀ bsStream,
              (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1)
               else byteListToStreamCall? enums objByteList? p1.1 p1.2) = some bsStream →
              isPlainExpr bsStream = true := by
            intro bsStream hbs
            split at hbs
            · injection hbs with hbs; subst hbs; rfl
            · exact byteListToStreamCall?_plain hbs
          cases hs : (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1)
              else byteListToStreamCall? enums objByteList? p1.1 p1.2) with
          | some bsStream =>
            cases ho : findDigestWordsSpec enums resultTy with
            | some dw =>
              rcases dw with ⟨dOut, isObjs⟩
              simp only [hs, ho, Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList,
                hbsPlain _ hs, WitnessIO.isPlainExpr_fields8ToDigestWordsMixedExpr]
            | none =>
              simp only [hs, ho] at h
              split at h
              · injection h with h; subst h; rfl
              · cases h
          | none =>
            simp only [hs] at h
            split at h
            · injection h with h; subst h; rfl
            · cases h
        | cons _ _ => cases h
      | nil => cases h
    | compressInit | packDigest =>
      simp only [compressionOpBody] at h
      split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h
  | witness wop =>
    cases wop with
    | ixvmReadClaim =>
      simp only [compressionOpBody] at h
      split at h
      · cases hu : unwrapScalarParams params with
        | none => simp [hu] at h
        | some ew =>
          rcases ew with ⟨argEs, wrap⟩
          simp only [hu] at h
          obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
          split at h
          · injection h with h; subst h
            exact hwrap _ (by simp [callE, isPlainExpr, hargs])
          · cases hs : streamToByteListCall? enums objByteList? resultTy (callE "IxVMIO::read_claim" argEs) with
            | none => simp [hs] at h
            | some body' =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              exact hwrap _ (streamToByteListCall?_plain (by simp [callE, isPlainExpr, hargs]) hs)
      · cases h
    | ixvmReadChannel =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => cases h
          | nil =>
            dsimp only at h
            cases hu : unwrapScalarParam p1 with
            | none => simp [hu] at h
            | some ew =>
              rcases ew with ⟨chE, wrap⟩
              simp only [hu] at h
              obtain ⟨hch, hwrap⟩ := unwrapScalarParam_plain hu
              split at h
              · injection h with h; subst h
                exact hwrap _ (by simp [callE, isPlainExpr, isPlainList, hch, vE])
              · split at h
                · cases hf : finishStreamResult enums objByteList? resultTy
                      (callE "IxVMIO::read_info"
                        [chE, callE "IxVMIO::stream_to_addr32" [vE p2.1]]) with
                  | none => simp [hf] at h
                  | some body' =>
                    simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
                    exact hwrap _ (finishStreamResult_plain
                      (by simp [callE, isPlainExpr, isPlainList, hch, vE]) hf)
                · set objBL := objByteList?.orElse fun _ =>
                    ((findDataByteListSpec enums resultTy).orElse fun _ =>
                      findDataByteListSpec enums p2.2).map (·.desc)
                  cases hk : byteListToAddr32Call? enums objBL p2.1 p2.2 with
                  | none => simp [hk] at h
                  | some keyAddr32 =>
                    simp only [hk] at h
                    cases hs : streamToByteListCall? enums objBL resultTy
                        (callE "IxVMIO::read_info" [chE, keyAddr32]) with
                    | none => simp [hs] at h
                    | some body' =>
                      simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
                      exact hwrap _ (streamToByteListCall?_plain
                        (by simp [callE, isPlainExpr, isPlainList, hch, byteListToAddr32Call?_plain hk]) hs)
    | ixvmReadTag =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => cases h
          | nil =>
            dsimp only at h
            cases hu : unwrapScalarParam p1 with
            | none => simp [hu] at h
            | some ew =>
              rcases ew with ⟨chE, wrap⟩
              simp only [hu] at h
              obtain ⟨hch, hwrap⟩ := unwrapScalarParam_plain hu
              split at h
              · cases hw : wrapScalarResult resultTy (callE "IxVMIO::read_tag" [chE, vE p2.1]) with
                | none => simp [hw] at h
                | some out =>
                  simp only [hw, Option.map_some, Option.some.injEq] at h
                  subst h
                  exact hwrap _ (wrapScalarResult_plain hw (by simp [callE, isPlainExpr, isPlainList, hch, vE]))
              · split at h
                · cases hw : wrapScalarResult resultTy
                      (callE "IxVMIO::read_tag"
                        [chE, callE "IxVMIO::stream_to_addr32" [vE p2.1]]) with
                  | none => simp [hw] at h
                  | some out =>
                    simp only [hw, Option.map_some, Option.some.injEq] at h
                    subst h
                    exact hwrap _ (wrapScalarResult_plain hw
                      (by simp [callE, isPlainExpr, isPlainList, hch, vE]))
                · cases hk : byteListToAddr32Call? enums objByteList? p2.1 p2.2 with
                  | none => simp [hk] at h
                  | some keyAddr32 =>
                    simp only [hk] at h
                    cases hw : wrapScalarResult resultTy
                        (callE "IxVMIO::read_tag" [chE, keyAddr32]) with
                    | none => simp [hw] at h
                    | some out =>
                      simp only [hw, Option.map_some, Option.some.injEq] at h
                      subst h
                      exact hwrap _ (wrapScalarResult_plain hw
                        (by simp [callE, isPlainExpr, isPlainList, hch, byteListToAddr32Call?_plain hk]))
    | ixvmReadStream =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | nil => cases h
          | cons p3 rest3 =>
            cases rest3 with
            | cons _ _ => cases h
            | nil =>
              dsimp only at h
              cases hu : unwrapScalarParams [p1, p2, p3] with
              | none => simp [hu] at h
              | some ew =>
                rcases ew with ⟨argEs, wrap⟩
                simp only [hu] at h
                obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
                split at h
                · injection h with h; subst h
                  exact hwrap _ (by simp [callE, isPlainExpr, hargs])
                · cases hs : streamToByteListCall? enums objByteList? resultTy
                      (callE "IxVMIO::read_stream" argEs) with
                  | none => simp [hs] at h
                  | some body' =>
                    simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
                    exact hwrap _ (streamToByteListCall?_plain (by simp [callE, isPlainExpr, hargs]) hs)
    | ixvmReadChannelWords =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hf : finishStreamResult enums objByteList? resultTy
            (callE "IxVMIO::read_info_words" (chE :: wordEs)) with
        | none => rw [hf] at h; cases h
        | some body' =>
          rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (finishStreamResult_plain (by simp [callE, isPlainExpr, isPlainList, hch, hws]) hf)
    | ixvmReadTagWords =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hw : wrapScalarResult resultTy (callE "IxVMIO::read_tag_words" (chE :: wordEs)) with
        | none => rw [hw] at h; cases h
        | some out =>
          rw [hw] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (wrapScalarResult_plain hw (by simp [callE, isPlainExpr, isPlainList, hch, hws]))
    | ixvmReadAuthClaim =>
      simp only [compressionOpBody] at h
      split at h
      · cases hu : unwrapScalarParams params with
        | none => rw [hu] at h; cases h
        | some ew =>
          rcases ew with ⟨argEs, wrap⟩
          rw [hu] at h; dsimp only at h
          obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
          cases hf : finishStreamResult enums objByteList? resultTy (vE "_auth_s") with
          | none => rw [hf] at h; cases h
          | some out =>
            rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            exact hwrap _ (authStreamExpr_plain (by simp [callE, isPlainExpr, hargs]) hargs
              (finishStreamResult_plain (by simp [vE, isPlainExpr]) hf))
      · cases h
    | ixvmReadAuthChannel =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hf : finishStreamResult enums objByteList? resultTy (vE "_auth_s") with
        | none => rw [hf] at h; cases h
        | some out =>
          rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (authStreamExpr_plain (by simp [callE, isPlainExpr, isPlainList, hch, hws]) hws
            (finishStreamResult_plain (by simp [vE, isPlainExpr]) hf))
    | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel =>
      simp only [compressionOpBody] at h
      split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h

theorem isPlainExpr_lowerCompressionCall_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) {xs' : List Expr}
    (ambientModulus? : Option Nat)
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerCompressionCall bindings inlineOps nm targs xs xs' ambientModulus?) = true := by
  unfold lowerCompressionCall
  split
  · split
    · next b _ =>
      split
      · simp [isPlainExpr, hxs]
      · cases hop : b.op with
        | goldilocks gop =>
          dsimp only
          split
          · simp [isPlainExpr, hxs]
          · cases he : compressionOpExpr (.goldilocks gop) xs' with
            | none => simp [Option.getD, isPlainExpr, hxs]
            | some e => exact compressionOp_plain he hxs
        | field fop =>
          dsimp only
          split
          · cases he : compressionOpExpr (.field fop) xs' with
            | none => simp [Option.getD, isPlainExpr, hxs]
            | some e => exact compressionOp_plain he hxs
          · split
            · next _ _ hd' rest' =>
              simp only [isPlainList, Bool.and_eq_true] at hxs
              cases ambientModulus? with
              | none =>
                dsimp only
                cases he : compressionOpExpr (.field fop) rest' with
                | none => simp [Option.getD, isPlainExpr, isPlainList, hxs.1, hxs.2]
                | some e => exact compressionOp_plain he hxs.2
              | some p =>
                dsimp only
                split
                · cases he : compressionOpExpr (.field fop) rest' with
                  | none => simp [Option.getD, isPlainExpr, isPlainList, hxs.1, hxs.2]
                  | some e => exact compressionOp_plain he hxs.2
                · simp [isPlainExpr, isPlainList, hxs.1, hxs.2]
            · simp [isPlainExpr, hxs]
        | blake3 bop =>
          dsimp only
          cases he : compressionOpExpr (.blake3 bop) xs' with
          | none => simp [Option.getD, isPlainExpr, hxs]
          | some e => exact compressionOp_plain he hxs
        | witness wop =>
          dsimp only
          cases he : compressionOpExpr (.witness wop) xs' with
          | none => simp [Option.getD, isPlainExpr, hxs]
          | some e => exact compressionOp_plain he hxs
    · simp [isPlainExpr, hxs]
  · simp [isPlainExpr, hxs]

theorem isPlainExpr_lowerCompressionCall (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerCompressionCall bindings inlineOps nm targs xs xs') = true :=
  isPlainExpr_lowerCompressionCall_mod bindings inlineOps nm targs xs none hxs

mutual

theorem lowerCompressionExpr_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerCompressionExpr bindings inlineOps e ambientModulus?) = true
  | .call nm targs xs, h =>
    isPlainExpr_lowerCompressionCall_mod bindings inlineOps nm targs xs ambientModulus?
      (lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h.1,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? y h.2,
      Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? s h.1,
      lowerCompressionArms_plain_mod bindings inlineOps ambientModulus? arms h.2,
      Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerCompressionExprList_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerCompressionExprList bindings inlineOps xs ambientModulus?) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerCompressionExprList, isPlainList,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h.1,
      lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h.2,
      Bool.and_self]

theorem lowerCompressionArms_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerCompressionArms bindings inlineOps arms ambientModulus?) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerCompressionArms, isPlainArms,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? b h.1,
      lowerCompressionArms_plain_mod bindings inlineOps ambientModulus? rest h.2,
      Bool.and_self]

end

/-- `lowerCompressionExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem lowerCompressionExpr_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerCompressionExpr bindings inlineOps e) = true :=
  lowerCompressionExpr_plain_mod bindings inlineOps none

theorem lowerCompressionExprList_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerCompressionExprList bindings inlineOps xs) = true :=
  lowerCompressionExprList_plain_mod bindings inlineOps none

theorem lowerCompressionArms_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerCompressionArms bindings inlineOps arms) = true :=
  lowerCompressionArms_plain_mod bindings inlineOps none

private theorem mem_dedupFnsByName {seen : List String} :
    ∀ {xs : List Fn} {f : Fn}, f ∈ dedupFnsByName seen xs → f ∈ xs
  | [], _, h => by simp [dedupFnsByName] at h
  | g :: rest, f, h => by
    unfold dedupFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFnsByName h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupFnsByName hrest)

private theorem adaptersForFn_plain (enums : List Aiur.Generic.EnumDecl)
    (b : CompressionBinding) (f : Fn)
    (objByteList? : Option WitnessIO.DataByteListDesc := none) :
    ∀ g ∈ adaptersForFn enums b f objByteList?, isPlainExpr g.body = true := by
  intro g hg
  unfold adaptersForFn at hg
  dsimp only at hg
  generalize (if b.dropFirstParam then f.params.drop 1 else f.params) = ps at hg
  repeat any_goals split at hg
  all_goals first
    | cases hg
    | (exact byteListToStreamAdapters_plain _ _ _ g hg)
    | (exact streamToByteListAdapters_plain _ _ _ g hg)
    | (exact byteListToAddr32Adapters_plain _ _ _ g hg)
    | (rcases List.mem_append.mp hg with h1 | h2
       · exact byteListToAddr32Adapters_plain _ _ _ g h1
       · exact streamToByteListAdapters_plain _ _ _ g h2)

/-- `lowerCompressionFn` preserves `Lower.isPlainExpr = true` (including modulus-guarded mode). -/
theorem lowerCompressionFn_plain (bindings : List CompressionBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none)
    (hf : isPlainExpr f.body = true)
    (byteListAsStream : Bool := false)
    (ambientModulus? : Option Nat := none) :
    isPlainExpr (lowerCompressionFn bindings inlineOps f enums objByteList? byteListAsStream ambientModulus?).body = true := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? f.body hf
  | some b =>
    dsimp only
    cases htp : f.typeParams.isEmpty with
    | true =>
      simp only
      cases ambientModulus? with
      | none =>
        dsimp only
        cases hbody : compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
            f.result enums objByteList? byteListAsStream with
        | some body' => exact compressionOpBody_plain hbody
        | none => exact lowerCompressionExpr_plain_mod bindings inlineOps none f.body hf
      | some p =>
        simp only [↓reduceIte]
        cases b.dropFirstParam with
        | true =>
          simp only [↓reduceIte]
          exact lowerCompressionExpr_plain_mod bindings inlineOps (some p) f.body hf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbody : compressionOpBody b.op f.params f.result enums objByteList? byteListAsStream with
          | some body' => exact compressionOpBody_plain hbody
          | none => exact lowerCompressionExpr_plain_mod bindings inlineOps (some p) f.body hf
    | false =>
      exact lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? f.body hf

/-- `lowerCompressionOpsCoreWith` preserves `Lower.isPlainExpr = true` on every function body. -/
theorem lowerCompressionOpsCoreWith_plain (cfg : CompressionConfig) {fns : List Fn}
    (objBL : Option WitnessIO.DataByteListDesc) (byteListAsStream : Bool)
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerCompressionOpsCoreWith cfg fns objBL byteListAsStream, isPlainExpr f.body = true := by
  intro f hf
  unfold lowerCompressionOpsCoreWith at hf
  dsimp only at hf
  split at hf
  · exact hfns f hf
  · rcases List.mem_append.mp hf with hmap | hadapt
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
      exact lowerCompressionFn_plain _ _ _ _ (hfns g hg) byteListAsStream
    · have hraw := mem_dedupFnsByName hadapt
      obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
      cases hfind : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).find? (·.fnName == g.name) with
      | none => simp [hfind] at hmem
      | some b =>
        simp only [hfind] at hmem
        exact adaptersForFn_plain cfg.enums b g _ f hmem

/-- `lowerCompressionOps` (including optional `pruneUnreachable`) preserves
`Lower.isPlainExpr = true` on every surviving function body. -/
theorem lowerCompressionOps_plain (cfg : CompressionConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerCompressionOps cfg fns, isPlainExpr f.body = true := by
  have hcore : ∀ f ∈ lowerCompressionOpsCore cfg fns, isPlainExpr f.body = true := by
    intro f hf
    unfold lowerCompressionOpsCore at hf
    dsimp only at hf
    split at hf
    · exact hfns f hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerCompressionFn_plain _ _ _ _ (hfns g hg)
      · have hraw := mem_dedupFnsByName hadapt
        obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
        cases hfind : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).find? (·.fnName == g.name) with
        | none => simp [hfind] at hmem
        | some b =>
          simp only [hfind] at hmem
          exact adaptersForFn_plain cfg.enums b g _ f hmem
  unfold lowerCompressionOps
  split
  · intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1
  · exact hcore

private theorem findDataByteListSpec_nil (ty : Lower.Ty) :
    findDataByteListSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findDigestWordsSpec_nil (ty : Lower.Ty) :
    findDigestWordsSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findExtGlStructSpec_nil (ty : Lower.Ty) :
    findExtGlStructSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findU32StructSpec_nil (n : Nat) (ty : Lower.Ty) :
    findU32StructSpec [] n ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findFieldWordsStructSpec_nil (n : Nat) (ty : Lower.Ty) :
    findFieldWordsStructSpec [] n ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findDigestBytesStructSpec_nil (ty : Lower.Ty) :
    findDigestBytesStructSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

private theorem findLimbsByteListDesc_nil (ty : Lower.Ty) :
    findLimbsByteListDesc [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

private theorem none_orElse_none {α : Type} :
    (none : Option α).orElse (fun _ => none) = none := rfl

private theorem byteListToStreamCall?_nil (bs : String) (bsTy : Lower.Ty) :
    byteListToStreamCall? [] none bs bsTy = none := by
  unfold byteListToStreamCall?
  rw [findDataByteListSpec_nil, findLimbsByteListDesc_nil]
  dsimp only
  split <;> rfl

private theorem byteListToStreamAdapters_nil (ty : Lower.Ty) :
    byteListToStreamAdapters [] none ty = [] := by
  unfold byteListToStreamAdapters
  rw [findDataByteListSpec_nil, findLimbsByteListDesc_nil]
  dsimp only
  split <;> rfl

private theorem byteListToAddr32Adapters_nil (ty : Lower.Ty) :
    byteListToAddr32Adapters [] none ty = [] := by
  unfold byteListToAddr32Adapters
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem streamToByteListAdapters_nil (ty : Lower.Ty) :
    streamToByteListAdapters [] none ty = [] := by
  unfold streamToByteListAdapters
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem findSome?_eq_none_of {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = none) → xs.findSome? f = none
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.findSome?, h x List.mem_cons_self,
      findSome?_eq_none_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem flatMap_eq_nil_of {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = []) → xs.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq_nil_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- With no enum declarations (`enums = []`), no `ByteList` descriptor is inferred. -/
theorem inferObjByteListDesc?_nil (fns : List Fn) (bound : List (String × CompressionOp)) :
    inferObjByteListDesc? [] fns bound = none := by
  unfold inferObjByteListDesc?
  refine findSome?_eq_none_of ?_
  rintro ⟨nm, op⟩ _
  dsimp only
  cases fns.find? (·.name == nm) with
  | none => rfl
  | some fnDef =>
    dsimp only
    cases op with
    | field _ | goldilocks _ => rfl
    | blake3 bop =>
      cases bop with
      | compressInit | compress | mmcsCompress | packDigest => rfl
      | hash =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ _ => rfl
      | hashWords =>
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => simp [findDataByteListSpec_nil]
          | cons _ _ => rfl
    | witness wop =>
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => rfl
      | ixvmReadClaim | ixvmReadStream | ixvmReadChannelWords
      | ixvmReadAuthClaim | ixvmReadAuthChannel => simp [findDataByteListSpec_nil]
      | ixvmReadChannel =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => rfl
            | cons _ _ => rfl
      | ixvmReadTag =>
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => simp [findDataByteListSpec_nil]
            | cons _ _ => rfl

/-- With no enum declarations and no `ByteList` descriptor, `adaptersForFn` emits no adapters. -/
theorem adaptersForFn_nil (b : CompressionBinding) (f : Fn) :
    adaptersForFn [] b f none = [] := by
  unfold adaptersForFn
  split
  · rfl
  · cases b.op with
    | field _ | goldilocks _ => rfl
    | blake3 bop =>
      cases bop with
      | compressInit | compress | mmcsCompress | packDigest => rfl
      | hash =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | cons _ _ => rfl
          | nil =>
            simp only [findDataByteListSpec_nil, none_orElse_none, Option.map_none]
            split <;> simp [byteListToStreamAdapters_nil]
      | hashWords =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | cons _ _ => rfl
          | nil =>
            split <;> simp [byteListToStreamAdapters_nil]
    | witness wop =>
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => rfl
      | ixvmReadClaim | ixvmReadAuthClaim =>
        dsimp only; split <;> simp [streamToByteListAdapters_nil]
      | ixvmReadChannelWords | ixvmReadAuthChannel =>
        dsimp only; split <;> simp [streamToByteListAdapters_nil]
      | ixvmReadChannel =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | cons _ _ => rfl
            | nil =>
              split
              · split <;> simp [findDataByteListSpec_nil,
                  byteListToAddr32Adapters_nil, streamToByteListAdapters_nil]
              · rfl
      | ixvmReadTag =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | cons _ _ => rfl
            | nil => split <;> simp [byteListToAddr32Adapters_nil]
      | ixvmReadStream =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => rfl
            | cons _ ps3 =>
              cases ps3 with
              | cons _ _ => rfl
              | nil => split <;> simp [streamToByteListAdapters_nil]

/-- With no enum declarations and no `ByteList` descriptor, `demandedAdapterFns` is empty. -/
theorem demandedAdapterFns_nil (active : List CompressionBinding) (fns : List Fn) :
    demandedAdapterFns [] active fns none = [] := by
  unfold demandedAdapterFns
  dsimp only
  rw [flatMap_eq_nil_of (fun f _ => by split <;> first | exact adaptersForFn_nil _ _ | rfl)]
  rfl

private theorem mem_dedupFnsByName_inv :
    ∀ (seen : List String) (raw : List Fn) (a : Fn),
      a ∈ dedupFnsByName seen raw → a ∈ raw ∧ a.name ∉ seen
  | _, [], _, h => by simp [dedupFnsByName] at h
  | seen, f :: rest, a, h => by
    unfold dedupFnsByName at h
    cases hc : seen.contains f.name with
    | true =>
      simp only [hc, ↓reduceIte] at h
      obtain ⟨hm, hns⟩ := mem_dedupFnsByName_inv seen rest a h
      exact ⟨List.mem_cons_of_mem _ hm, hns⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp h with rfl | htl
      · refine ⟨List.mem_cons_self, fun hmem => ?_⟩
        have : seen.contains a.name = true := List.contains_iff_mem.mpr hmem
        rw [this] at hc; cases hc
      · obtain ⟨hm, hns⟩ := mem_dedupFnsByName_inv (f.name :: seen) rest a htl
        exact ⟨List.mem_cons_of_mem _ hm, fun hmem => hns (List.mem_cons_of_mem _ hmem)⟩

/-- Every adapter synthesized by `demandedAdapterFns` has a name disjoint from every function in `fns`. -/
theorem mem_demandedAdapterFns_not_mem_fns {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    ∀ f ∈ fns, a.name ≠ f.name := by
  unfold demandedAdapterFns at ha
  intro f hf heq
  have hns := (mem_dedupFnsByName_inv (fns.map (·.name)) _ a ha).2
  exact hns (heq ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem dataByteListToStreamFnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ dataByteListToStreamFnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold dataByteListToStreamFnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [WitnessIO.objSpineToStreamFn, WitnessIO.objSpineToStreamName]
    · cases s.headIsObj <;>
        simp [WitnessIO.tailObjByteListToStreamFn, WitnessIO.tailObjByteListToStreamName]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.objByteListToStreamFn, WitnessIO.objByteListToStreamName]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.dataByteListToStreamFn, WitnessIO.dataByteListToStreamName]

private theorem streamToDataByteListFnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ streamToDataByteListFnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold streamToDataByteListFnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [WitnessIO.streamToObjSpineFn, WitnessIO.streamToObjSpineName]
    · cases s.headIsObj <;>
        simp [WitnessIO.streamToTailObjByteListFn, WitnessIO.streamToTailObjByteListName]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.streamToObjByteListFn, WitnessIO.streamToObjByteListName]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.streamToDataByteListFn, WitnessIO.streamToDataByteListName]

private theorem dataByteListToAddr32FnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ dataByteListToAddr32FnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold dataByteListToAddr32FnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    cases s.headIsObj <;>
      simp [WitnessIO.tailObjByteListToAddr32Fn, WitnessIO.tailObjByteListToAddr32Name]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.objByteListToAddr32Fn, WitnessIO.objByteListToAddr32Name]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.dataByteListToAddr32Fn, WitnessIO.dataByteListToAddr32Name]

private theorem byteListToStreamAdapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ byteListToStreamAdapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold byteListToStreamAdapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact dataByteListToStreamFnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    cases hl : findLimbsByteListDesc enums ty with
    | some dLimbs =>
      rw [hl] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [limbsByteListToStreamFn, limbsByteListToStreamName]
    | none =>
      rw [hl] at ha; dsimp only at ha
      split at ha
      · cases objBL with
        | none => simp at ha
        | some dObj =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
          simp [WitnessIO.objSpineToStreamFn, WitnessIO.objSpineToStreamName]
      · simp at ha

private theorem byteListToAddr32Adapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ byteListToAddr32Adapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold byteListToAddr32Adapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact dataByteListToAddr32FnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    split at ha
    · cases objBL with
      | none => simp at ha
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
        simp [WitnessIO.objSpineToAddr32Fn, WitnessIO.objSpineToAddr32Name]
    · simp at ha

private theorem streamToByteListAdapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ streamToByteListAdapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold streamToByteListAdapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact streamToDataByteListFnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    split at ha
    · cases objBL with
      | none => simp at ha
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
        simp [WitnessIO.streamToObjSpineFn, WitnessIO.streamToObjSpineName]
    · simp at ha

private theorem adaptersForFn_prefix (enums : List Aiur.Generic.EnumDecl)
    (b : CompressionBinding) (f : Fn) (objBL : Option WitnessIO.DataByteListDesc) {a : Fn}
    (ha : a ∈ adaptersForFn enums b f objBL) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold adaptersForFn at ha
  split at ha
  · simp at ha
  · generalize (if b.dropFirstParam then f.params.drop 1 else f.params) = opParams at ha
    cases hop : b.op with
    | field _ | goldilocks _ => simp [hop] at ha
    | blake3 bop =>
      simp only [hop] at ha
      cases bop with
      | compressInit | compress | mmcsCompress | packDigest => simp at ha
      | hash =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToStreamAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | hashWords =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToStreamAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
    | witness wop =>
      simp only [hop] at ha
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => simp at ha
      | ixvmReadClaim | ixvmReadAuthClaim =>
        dsimp only at ha
        split at ha
        · exact streamToByteListAdapters_prefix _ _ _ ha
        · simp at ha
      | ixvmReadChannel =>
        dsimp only at ha
        split at ha
        · split at ha
          · split at ha
            · exact streamToByteListAdapters_prefix _ _ _ ha
            · split at ha
              · rcases List.mem_append.mp ha with h1 | h2
                · exact byteListToAddr32Adapters_prefix _ _ _ h1
                · exact streamToByteListAdapters_prefix _ _ _ h2
              · simp at ha
          · simp at ha
        · simp at ha
      | ixvmReadTag =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToAddr32Adapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | ixvmReadStream =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact streamToByteListAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | ixvmReadChannelWords | ixvmReadAuthChannel =>
        dsimp only at ha
        split at ha
        · exact streamToByteListAdapters_prefix _ _ _ ha
        · simp at ha

/-- Every adapter synthesized by `demandedAdapterFns` has name prefixed by `"_ixvm_"`. -/
theorem mem_demandedAdapterFns_prefix {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold demandedAdapterFns at ha
  have hraw := (mem_dedupFnsByName_inv (fns.map (·.name)) _ a ha).1
  obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp hraw
  cases hfind : active.find? (·.fnName == f.name) with
  | none => rw [hfind] at hf; simp at hf
  | some b => rw [hfind] at hf; exact adaptersForFn_prefix enums b f objBL hf

/-- No `Lower.entryName i` (`"main<i>"`) can ever collide with an adapter synthesized
by `demandedAdapterFns` (all adapters start with `"_ixvm_"`). -/
theorem entryName_ne_demandedAdapter {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} (i : Nat) {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    Lower.qualified a.name ≠ Lower.qualified (Lower.entryName i) := by
  intro heq
  have h1 := mem_demandedAdapterFns_prefix ha
  have hnm : a.name = Lower.entryName i := by
    have hchars := congrArg String.toList heq
    simp only [Lower.qualified, Lower.moduleName, String.toList_append] at hchars
    have htl := List.append_cancel_left hchars
    exact String.ext_iff.mpr htl
  rw [hnm] at h1
  unfold Lower.entryName at h1
  simp only [String.toList_ofList, List.take_succ_cons] at h1
  cases h1

/-- For non-enum-dependent compression ops (`.field`, `.goldilocks`, `.blake3` non-hash,
non-IxVM `.witness`), `compressionOpBody` is completely independent of `enums`, `objBL`,
and `byteListAsStream`. -/
theorem compressionOpBody_field_indep (fop : FieldOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.field fop) params resultTy enums objBL bAsS =
      compressionOpBody (.field fop) params resultTy [] none false := rfl

theorem compressionOpBody_goldilocks_base_indep {gop : GoldilocksOp} (hbase : gop.isExt = false)
    (hnotU64 : gop ≠ .toU64Bytes)
    (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.goldilocks gop) params resultTy enums objBL bAsS =
      compressionOpBody (.goldilocks gop) params resultTy [] none false := by
  have hne : (gop == .toU64Bytes) = false := by
    cases gop with
    | toU64Bytes => exact absurd rfl hnotU64
    | _ => rfl
  simp [compressionOpBody, hne, hbase]

theorem compressionOpBody_goldilocks_toU64Bytes_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.goldilocks .toU64Bytes) params resultTy [] none false = none := by
  have hbeq : (GoldilocksOp.toU64Bytes == .toU64Bytes) = true := rfl
  rcases params with _ | ⟨⟨_, _⟩, _ | _⟩ <;> simp [compressionOpBody, hbeq, findDigestWordsSpec_nil]

theorem compressionOpBody_blake3_nonHash_indep {bop : Blake3Op}
    (hneH : bop ≠ .hash) (hneHW : bop ≠ .hashWords) (hneC : bop ≠ .compress)
    (hneM : bop ≠ .mmcsCompress)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.blake3 bop) params resultTy enums objBL bAsS =
      compressionOpBody (.blake3 bop) params resultTy [] none false := by
  cases bop with
  | hash => exact absurd rfl hneH
  | hashWords => exact absurd rfl hneHW
  | compress => exact absurd rfl hneC
  | mmcsCompress => exact absurd rfl hneM
  | compressInit | packDigest => rfl

theorem compressionOpBody_blake3_compress_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.blake3 .compress) params resultTy [] none false = none := by
  rcases params with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  simp only [compressionOpBody, findU32StructSpec_nil, findFieldWordsStructSpec_nil,
    findDigestWordsSpec_nil]
  split
  · rfl
  · split <;> rfl

theorem compressionOpBody_blake3_mmcsCompress_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.blake3 .mmcsCompress) params resultTy [] none false = none := by
  rcases params with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩
  all_goals try rfl
  simp only [compressionOpBody, findDigestBytesStructSpec_nil]

theorem compressionOpBody_witness_nonIxvm_indep {wop : WitnessOp} (hnotIx : wop.isIxvm = false)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.witness wop) params resultTy enums objBL bAsS =
      compressionOpBody (.witness wop) params resultTy [] none false := by
  cases wop <;> simp [WitnessOp.isIxvm] at hnotIx <;> rfl

/-- When `cfg.enums = []`, `lowerCompressionOpsCore` appends no adapter functions and
delegates directly to `lowerCompressionFn` with default arguments. -/
theorem lowerCompressionOpsCore_nil_enums {cfg : CompressionConfig} (h : cfg.enums = [])
    (fns : List Fn) :
    lowerCompressionOpsCore cfg fns =
      let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
      if active.isEmpty then fns
      else fns.map (fun f => lowerCompressionFn active cfg.inlineOps f) := by
  unfold lowerCompressionOpsCore
  simp only [h, inferObjByteListDesc?_nil, demandedAdapterFns_nil, List.append_nil]

/-- When `enums = []` and `objByteList? = none`, `compressionOpBody (.blake3 .hash)` lowers
only the exact `Bytes::Stream → [UInt32::U32; 8]` signature to `Blake3::hash`. -/
theorem compressionOpBody_blake3_hash_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) {body' : Expr}
    (h : compressionOpBody (.blake3 .hash) params resultTy = some body') :
    params.length = 1 ∧ body' = callE "Blake3::hash" (params.map fun p => vE p.1) := by
  cases params with
  | nil => simp [compressionOpBody] at h
  | cons p ps =>
    cases ps with
    | cons _ _ => simp [compressionOpBody] at h
    | nil =>
      rcases p with ⟨bs, bsTy⟩
      simp only [compressionOpBody, findDataByteListSpec_nil, findU32StructSpec_nil,
        findDigestWordsSpec_nil, none_orElse_none, Option.map_none, byteListToStreamCall?_nil,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : (bsTy == WitnessIO.byteStreamTy) <;>
        simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and] at h
      · cases h
      · split at h
        · injection h with he; exact ⟨rfl, he.symm⟩
        · cases h

private theorem firstNilArm_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {e : Expr},
      isPlainArms arms = true → firstNilArm d arms = some e → isPlainExpr e = true
  | [], _, _, h => by simp [firstNilArm] at h
  | (p, b) :: rest, e, hp, h => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    unfold firstNilArm at h
    split at h
    · injection h with h; subst h; exact hp.1
    · exact firstNilArm_plain hp.2 h

private theorem firstConsArm_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {e : Expr},
      isPlainArms arms = true → firstConsArm d arms = some (p0, p1, e) → isPlainExpr e = true
  | [], _, _, _, _, h => by simp [firstConsArm] at h
  | (p, b) :: rest, p0, p1, e, hp, h => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    unfold firstConsArm at h
    cases hm : matchConsArmPat d p with
    | some pp =>
      rw [hm] at h; rcases pp with ⟨q0, q1⟩
      injection h with h; injection h with _ h; injection h with _ h
      subst h; exact hp.1
    | none =>
      rw [hm] at h; exact firstConsArm_plain hp.2 h

theorem wrapConsPat_plain (p0 p1 : Pat) (useLM : Bool) (bNm rNm : String) {body' : Expr}
    (h : isPlainExpr body' = true) :
    isPlainExpr (wrapConsPat p0 p1 useLM bNm rNm body') = true := by
  unfold wrapConsPat
  cases p1 with
  | bind q1 =>
    cases useLM
    · cases p0 with
      | bind q0 => exact (Bool.and_eq_true _ _).mpr ⟨rfl, (Bool.and_eq_true _ _).mpr ⟨rfl, h⟩⟩
      | _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, h⟩
    · cases p0 with
      | bind q0 =>
        cases body' with
        | var x => by_cases hx : x = q0 <;> simp [letE, vE, isPlainExpr, hx]
        | _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, h⟩
      | _ => exact h
  | _ =>
    cases p0 with
    | bind q0 =>
      cases body' with
      | var x => by_cases hx : x = q0 <;> simp [letE, vE, isPlainExpr, hx]
      | _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, h⟩
    | _ => exact h

mutual

/-- `rewriteByteListExpr` preserves `Lower.isPlainExpr = true` and advances the counter monotonically. -/
theorem rewriteByteListExpr_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (rewriteByteListExpr d stepped loadMap c e).1 = true ∧
      c ≤ (rewriteByteListExpr d stepped loadMap c e).2
  | .literal n, _ => by simp [rewriteByteListExpr, isPlainExpr]
  | .var x, _ => by simp [rewriteByteListExpr, isPlainExpr]
  | .global _ _, h => by simp [isPlainExpr] at h
  | .control _ _, h => by simp [isPlainExpr] at h
  | .load e, h => by
    simp only [isPlainExpr] at h
    by_cases hV : ∃ x, e = .var x
    · obtain ⟨x, rfl⟩ := hV
      rw [rewriteByteListExpr]
      cases loadMap.lookup x <;> exact ⟨rfl, Nat.le_refl _⟩
    · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun x hx => hV ⟨x, hx⟩)]
      have ih := rewriteByteListExpr_plain d stepped loadMap c e h
      exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .construct nm targs ctor xs, h => by
    simp only [isPlainExpr] at h
    suffices ∀ res, res = rewriteByteListExpr d stepped loadMap c (.construct nm targs ctor xs) →
        isPlainExpr res.1 = true ∧ c ≤ res.2 from this _ rfl
    intro res hr
    rw [rewriteByteListExpr.eq_def] at hr; dsimp only at hr
    split at hr
    · split at hr
      · subst hr; exact ⟨rfl, Nat.le_refl _⟩
      · split at hr
        · split at hr
          · rename_i eB eT _
            subst hr
            simp only [isPlainList, isPlainExpr, Bool.and_true, Bool.and_eq_true] at h
            have ih1 := rewriteByteListExpr_plain d stepped loadMap c eB h.1
            have ih2 := rewriteByteListExpr_plain d stepped loadMap
              (rewriteByteListExpr d stepped loadMap c eB).2 eT h.2
            exact ⟨by simp [callE, isPlainExpr, isPlainList, ih1.1, ih2.1],
              Nat.le_trans ih1.2 ih2.2⟩
          · rename_i eB eTailPtr _ _
            subst hr
            simp only [isPlainList, Bool.and_true, Bool.and_eq_true] at h
            have ih1 := rewriteByteListExpr_plain d stepped loadMap c eB h.1
            have ih2 := rewriteByteListExpr_plain d stepped loadMap
              (rewriteByteListExpr d stepped loadMap c eB).2 eTailPtr h.2
            exact ⟨by simp [callE, isPlainExpr, isPlainList, ih1.1, ih2.1],
              Nat.le_trans ih1.2 ih2.2⟩
          · subst hr
            have ih := rewriteByteListExprList_plain d stepped loadMap c _ h
            exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
        · subst hr
          have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
          exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
    · subst hr
      have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
      exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .matchValue scrut arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    cases hBL : armsMatchByteList d arms with
    | false =>
      rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBL]
      have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
      have ihA := rewriteByteListArms_plain d stepped loadMap
        (rewriteByteListExpr d stepped loadMap c scrut).2 arms h.2
      exact ⟨by simp [isPlainExpr, ihS.1, ihA.1], Nat.le_trans ihS.2 ihA.2⟩
    | true =>
      cases hNil : firstNilArm d arms with
      | some eNil =>
        cases hCons : firstConsArm d arms with
        | some pCons =>
          rcases pCons with ⟨p0, p1, eCons⟩
          rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihN := rewriteByteListExpr_plain d stepped loadMap
            ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil
            (firstNilArm_plain h.2 hNil)
          have ihC := fun s l => rewriteByteListExpr_plain d s l
            (rewriteByteListExpr d stepped loadMap
              ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil).2 eCons
            (firstConsArm_plain h.2 hCons)
          refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans ihN.2 (ihC _ _).2))⟩
          simp only [isPlainExpr, callE, isPlainList, Lower.matchE, vE, isPlainArms,
            Bool.and_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨ihS.1, ihN.1, wrapConsPat_plain _ _ _ _ _ (ihC _ _).1⟩
        | none =>
          rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihN := rewriteByteListExpr_plain d stepped loadMap
            ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil
            (firstNilArm_plain h.2 hNil)
          refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) ihN.2)⟩
          simp only [isPlainExpr, callE, isPlainList, Lower.seqE, vE, litE,
            Bool.and_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨ihS.1, ihN.1⟩
      | none =>
        cases hCons : firstConsArm d arms with
        | some pCons =>
          rcases pCons with ⟨p0, p1, eCons⟩
          rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBL hNil hCons]
          cases lookupSteppedScrut stepped scrut with
          | some pair =>
            rcases pair with ⟨bNm, rNm⟩
            have ihC := fun s l => rewriteByteListExpr_plain d s l c eCons (firstConsArm_plain h.2 hCons)
            exact ⟨wrapConsPat_plain _ _ _ _ _ (ihC _ _).1, (ihC _ _).2⟩
          | none =>
            have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
            have ihC := fun s l => rewriteByteListExpr_plain d s l
              ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eCons
              (firstConsArm_plain h.2 hCons)
            refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) (ihC _ _).2)⟩
            simp only [isPlainExpr, callE, isPlainList, Lower.seqE, vE, litE,
              Bool.and_true, Bool.true_and, Bool.and_eq_true]
            exact ⟨ihS.1, wrapConsPat_plain _ _ _ _ _ (ihC _ _).1⟩
        | none =>
          rw [rewriteByteListExpr_matchValue_none_none d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihA := rewriteByteListArms_plain d stepped loadMap
            (rewriteByteListExpr d stepped loadMap c scrut).2 arms h.2
          exact ⟨by simp [isPlainExpr, ihS.1, ihA.1], Nat.le_trans ihS.2 ihA.2⟩
  | .letValue p val body, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    rw [rewriteByteListExpr]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c val h.1
    have ih2 := rewriteByteListExpr_plain d (dropBoundStepped p.bindingNames stepped)
      (dropBoundLoadMap p.bindingNames loadMap)
      (rewriteByteListExpr d stepped loadMap c val).2 body h.2
    exact ⟨by simp [isPlainExpr, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
  | .tuple xs, h | .array xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h => by
    simp only [isPlainExpr] at h
    rw [rewriteByteListExpr]
    have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
    exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .hint _ x _, h | .neg x, h => by
    simp only [isPlainExpr] at h
    rw [rewriteByteListExpr]
    have ih := rewriteByteListExpr_plain d stepped loadMap c x h
    exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .binary _ l r, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    rw [rewriteByteListExpr]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c l h.1
    have ih2 := rewriteByteListExpr_plain d stepped loadMap
      (rewriteByteListExpr d stepped loadMap c l).2 r h.2
    exact ⟨by simp [isPlainExpr, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by e _ => sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_firstNilArm_lt ‹firstNilArm _ _ = some _›; omega)
    | (have := sizeOf_firstConsArm_lt ‹firstConsArm _ _ = some _›; omega)

theorem rewriteByteListExprList_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (rewriteByteListExprList d stepped loadMap c xs).1 = true ∧
      c ≤ (rewriteByteListExprList d stepped loadMap c xs).2
  | [], _ => by simp [rewriteByteListExprList, isPlainList]
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    rw [rewriteByteListExprList]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c x h.1
    have ih2 := rewriteByteListExprList_plain d stepped loadMap
      (rewriteByteListExpr d stepped loadMap c x).2 xs h.2
    exact ⟨by simp [isPlainList, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by xs _ => sizeOf xs

theorem rewriteByteListArms_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (rewriteByteListArms d stepped loadMap c arms).1 = true ∧
      c ≤ (rewriteByteListArms d stepped loadMap c arms).2
  | [], _ => by simp [rewriteByteListArms, isPlainArms]
  | (p, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    rw [rewriteByteListArms]
    have ih1 := rewriteByteListExpr_plain d (dropBoundStepped p.bindingNames stepped)
      (dropBoundLoadMap p.bindingNames loadMap) c b h.1
    have ih2 := rewriteByteListArms_plain d stepped loadMap
      (rewriteByteListExpr d (dropBoundStepped p.bindingNames stepped)
        (dropBoundLoadMap p.bindingNames loadMap) c b).2 rest h.2
    exact ⟨by simp [isPlainArms, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by arms _ => sizeOf arms

end

/-- `rewriteByteListProgram` preserves `Lower.isPlainExpr = true` on every function body. -/
theorem rewriteByteListProgram_plain (d : WitnessIO.DataByteListDesc)
    {prog : Aiur.Generic.Program Nat}
    (hfns : ∀ f ∈ prog.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (rewriteByteListProgram d prog).functions, isPlainExpr f.body = true := by
  intro f hf
  simp only [rewriteByteListProgram, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact (rewriteByteListExpr_plain d [] [] 0 g.body (hfns g hg)).1


/-! ### Certified Backward & Forward Soundness of `aliasEntry` (Zero `sorry`) -/

section AliasSoundness

variable {F : Type} [Field F] [DecidableEq F]

private theorem find_zip_of_nodup {α β : Type} [DecidableEq α]
    {ks : List α} {vs : List β} (hnodup : ks.Nodup) (hlen : ks.length = vs.length)
    {k : α} {v : β} (hmem : (k, v) ∈ ks.zip vs) :
    (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · injection hhead with hka hvb
        subst hka; subst hvb
        simp
      · have hkMem : k ∈ ks := (List.of_mem_zip htail).1
        have hne : a ≠ k := fun heq => hnodup.1 (heq ▸ hkMem)
        have hbeq : (a == k) = false := beq_false_of_ne hne
        simp only [List.zip_cons_cons, List.find?_cons, hbeq]
        exact ih hnodup.2 hlen htail

private theorem evalArgs_vars_of_zip_suffix
    {world : World F} {locals : Environment F Nat}
    {ks : List String} {vs : List (SourceValue F)}
    (hlookup : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) {h : Heap F} :
    ∀ {vals : List (SourceValue F)} {h' : Heap F},
      EvalArgs world [] locals (ks.map fun n => (Expr.var n : Aiur.Generic.Expr F)) h vals h' →
      vals = vs ∧ h' = h := by
  induction ks generalizing vs h with
  | nil =>
    cases vs with
    | nil =>
      intro vals h' ev
      cases ev
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      intro vals h' ev
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases ev with
      | cons evHead evTail =>
        obtain ⟨hlk, rfl⟩ := evalExpr_var_inv evHead
        have hkv : locals.find? (·.1 == k) = some (k, v) :=
          hlookup k v (by simp [List.zip_cons_cons])
        rw [hkv] at hlk
        injection hlk with hpair
        injection hpair with _ hvEq
        subst hvEq
        have hlookupTail : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
          fun k' v' hmem => hlookup k' v' (by simp [List.zip_cons_cons, hmem])
        obtain ⟨rfl, rfl⟩ := ih hlookupTail hlen evTail
        exact ⟨rfl, rfl⟩

private theorem evalArgs_vars_of_zip_fwd
    {world : World F} {locals : Environment F Nat}
    {ks : List String} {vs : List (SourceValue F)}
    (hlookup : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) (h : Heap F) :
    EvalArgs world [] locals (ks.map fun n => (Expr.var n : Aiur.Generic.Expr F)) h vs h := by
  induction ks generalizing vs with
  | nil =>
    cases vs with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hkv : locals.find? (·.1 == k) = some (k, v) :=
        hlookup k v (by simp [List.zip_cons_cons])
      have hlookupTail : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
        fun k' v' hmem => hlookup k' v' (by simp [List.zip_cons_cons, hmem])
      exact .cons (.var hkv) (ih hlookupTail hlen)

omit [DecidableEq F] in
private theorem map_vE_cast (paramNames : List String) :
    (paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      paramNames.map (fun n => (Aiur.Generic.Expr.var n : Aiur.Generic.Expr F)) := by
  induction paramNames with
  | nil => rfl
  | cons _ rest ih => simp [vE, Aiur.Generic.Expr.map, ih]

/-- **Backward soundness of passthrough `aliasEntry` (`assertOk = false`)**:
when `paramNames.Nodup`, any derivation of the aliased entry on `vs` gives a derivation
of `Prog::main<i>` on the exact same `vs`, with `vs.length = paramNames.length`. -/
theorem aliasEntry_passthrough_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (evAlias : EvalFn world aliasQName vs h r h') :
    vs.length = paramNames.length ∧ EvalFn world targetQName vs h r h' := by
  have hPlain : isPlainExpr ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)) = true := by
    rw [isPlainExpr_map]; exact isPlainExpr_aliasEntryBody targetQName paramNames false
  obtain ⟨hlen, evBody⟩ := evalFn_plain_inv hFn hPlain evAlias
  simp only [aliasEntryBody, Bool.false_eq_true, ↓reduceIte, callE, Aiur.Generic.Expr.map] at evBody
  cases evBody with
  | call evArgs evCallee =>
    rw [map_vE_cast] at evArgs
    have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
      fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_of_zip_suffix hlookup hlen.symm evArgs
    have hInst : instanceName [] targetQName (some []) = targetQName := by
      simp [instanceName, Instance.symbol]
    rw [hInst] at evCallee
    exact ⟨hlen, evCallee⟩

/-- **Forward completeness of passthrough `aliasEntry` (`assertOk = false`)**. -/
theorem aliasEntry_passthrough_complete
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F))))
    {h h' : Heap F} {r : SourceValue F}
    (evTarget : EvalFn world targetQName vs h r h') :
    EvalFn world aliasQName vs h r h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
  have evArgs : EvalArgs world [] (paramNames.zip vs)
      ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]
    exact evalArgs_vars_of_zip_fwd hlookup hlen.symm h
  have hInst : instanceName [] targetQName (some []) = targetQName := by
    simp [instanceName, Instance.symbol]
  have evBody : EvalExpr world [] (paramNames.zip vs)
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)) h r h' := by
    simp only [aliasEntryBody, Bool.false_eq_true, ↓reduceIte, callE, Aiur.Generic.Expr.map]
    exact .call evArgs (by rwa [hInst])
  exact .intro hPrep evBody

/-- **Backward soundness of `--assert-ok` `aliasEntry` (`assertOk = true`)**:
any derivation of the asserting wrapper entry on `vs` produces `r = .tuple []` (unit)
and implies a derivation of `Prog::main<i>` returning `.field 1` with final heap `h'`. -/
theorem aliasEntry_assertOk_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (evAlias : EvalFn world aliasQName vs h r h') :
    vs.length = paramNames.length ∧ r = .tuple [] ∧ EvalFn world targetQName vs h (.field 1) h' := by
  have hPlain : isPlainExpr ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)) = true := by
    rw [isPlainExpr_map]; exact isPlainExpr_aliasEntryBody targetQName paramNames true
  obtain ⟨hlen, evBody⟩ := evalFn_plain_inv hFn hPlain evAlias
  simp only [aliasEntryBody, ↓reduceIte, callE, litE, Aiur.Generic.Expr.map, List.map, Nat.cast_one] at evBody
  cases evBody with
  | builtin evItems hApp =>
    cases evItems with
    | cons evCall evRest =>
      cases evRest with
      | cons evOne evNil =>
        cases evNil
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evOne
        simp only [Builtin.apply] at hApp
        obtain ⟨_, rfl, rfl⟩ := evalAssertEq_ok.mp hApp
        cases evCall with
        | call evArgs evCallee =>
          rw [map_vE_cast] at evArgs
          have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
            fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
          obtain ⟨rfl, rfl⟩ := evalArgs_vars_of_zip_suffix hlookup hlen.symm evArgs
          have hInst : instanceName [] targetQName (some []) = targetQName := by
            simp [instanceName, Instance.symbol]
          rw [hInst] at evCallee
          exact ⟨hlen, rfl, evCallee⟩

/-- **Forward completeness of `--assert-ok` `aliasEntry` (`assertOk = true`)**. -/
theorem aliasEntry_assertOk_complete
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F))))
    {h h' : Heap F}
    (evTarget : EvalFn world targetQName vs h (.field 1) h') :
    EvalFn world aliasQName vs h (.tuple []) h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
  have evArgs : EvalArgs world [] (paramNames.zip vs)
      ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]
    exact evalArgs_vars_of_zip_fwd hlookup hlen.symm h
  have hInst : instanceName [] targetQName (some []) = targetQName := by
    simp [instanceName, Instance.symbol]
  have evCall : EvalExpr world [] (paramNames.zip vs)
      (.call targetQName (some []) ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))))
      h (.field 1) h' :=
    .call evArgs (by rwa [hInst])
  have evOne : EvalExpr world [] (paramNames.zip vs) (.literal (1 : F)) h' (.field (1 : F)) h' :=
    .literal
  have hApp : (Builtin.assertEq assertOkAssertion).apply [(.field (1 : F)), (.field (1 : F))] =
      .ok (.tuple []) := by
    simp [Builtin.apply, evalAssertEq, Value.pointerFree]
  have evBody : EvalExpr world [] (paramNames.zip vs)
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)) h (.tuple []) h' := by
    simp only [aliasEntryBody, ↓reduceIte, callE, litE, Aiur.Generic.Expr.map, List.map, Nat.cast_one]
    exact .builtin (.cons evCall (.cons evOne .nil)) hApp
  exact .intro hPrep evBody

/-- **Certified backward soundness of custom entry-point aliasing (`aliasEntry_sound`)**:
for any aliased entry (passthrough or `--assert-ok`), any successful derivation of
the custom entry implies a matching derivation of `Prog::main<i>` on the exact same
arguments (and with result `.field 1` and unit return `.tuple []` when `assertOk = true`). -/
theorem aliasEntry_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {assertOk : Bool}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames assertOk).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world aliasQName vs h r h') :
    if assertOk then
      r = .tuple [] ∧ EvalFn world targetQName vs h (.field 1) h'
    else
      EvalFn world targetQName vs h r h' := by
  cases assertOk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (aliasEntry_passthrough_sound hDistinct hFn ev).2
  · simp only [↓reduceIte]
    exact (aliasEntry_assertOk_sound hDistinct hFn ev).2

/-- Executable-check bridge: if `checkAliasEntry s spec = true` on a prepared
`Generic.Source F` (for a wrapped `spec`), then `aliasEntry_sound` holds directly
on `s.world`. -/
theorem aliasEntry_sound_of_check
    {s : Aiur.Generic.Source F} {spec : AliasSpec}
    (hWrap : spec.hasWrapper = true)
    (hChk : checkAliasEntry s spec = true)
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world spec.entry vs h r h') :
    if spec.assertOk then
      r = .tuple [] ∧ EvalFn s.world spec.targetEntry vs h (.field 1) h'
    else
      EvalFn s.world spec.targetEntry vs h r h' := by
  unfold checkAliasEntry at hChk
  simp only [hWrap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hChk
  obtain ⟨⟨hNoDollar, hDistB⟩, hFind⟩ := hChk
  have hDistinct : spec.paramNames.Nodup := (allDistinct_iff_nodup spec.paramNames).mp hDistB
  have hFn : WorldHasFn s.world spec.entry spec.paramNames
      ((aliasEntryBody spec.targetEntry spec.paramNames spec.assertOk).map (Nat.cast : Nat → F)) :=
    World.worldHasFn_of_check s hNoDollar hFind
  exact aliasEntry_sound hDistinct hFn ev

end AliasSoundness


/-- Compile-time Goldilocks smoke check verifying that `lowerCompressionProgram` eliminates
pure `ByteList` (`D5`) directly to `Bytes::Stream` (zero `_ixvm_*` copy adapters), elaborates
cleanly through `Aiur.Modules.prepare`, and passes both `World.checkFunctions` and
`WitnessIO.checkIxvmIOFunctions`. -/
def smokeCheckZeroCopyByteList : String :=
  let d5Ty : Lower.Ty := .named "D5" []
  let p8Ty : Lower.Ty := .named "ParseU8" []
  let dwTy : Lower.Ty := .named "DW" []
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "D5"
        constructors :=
          [ { name := "Nil", fields := [] }
          , { name := "Cons", fields := [.field, .ptr d5Ty] } ] }
    , { name := "ParseU8"
        constructors := [{ name := "mk", fields := [.field, .field, d5Ty] }] }
    , { name := "DW"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] } ]
  let chParams : List (String × Lower.Ty) :=
    [("ch", .field), ("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field),
     ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field)]
  let fns : List Fn :=
    [ { name := "io_auth_ch", params := chParams, result := d5Ty, isInline := false
        body := .construct "D5" (some []) "Nil" [] }
    , { name := "b3_words", params := [("bs", d5Ty)], result := dwTy, isInline := false
        body := .construct "DW" (some []) "mk" (List.replicate 8 (litE 0)) }
    , { name := "b3_hash", params := [("bs", d5Ty)], result := d5Ty, isInline := false
        body := vE "bs" }
    , { name := "parse_u8", params := [("s", d5Ty)], result := p8Ty, isInline := false
        body := Lower.matchE (vE "s")
          [ (.construct (.named "D5" []) "Nil" [],
             .construct "ParseU8" (some []) "mk" [litE 0, litE 0, .construct "D5" (some []) "Nil" []])
          , (.construct (.named "D5" []) "Cons" [.wildcard, .wildcard],
             letE "b" (Lower.matchE (vE "s")
               [(.construct (.named "D5" []) "Cons" [.bind "q0", .wildcard], vE "q0")]) <|
             letE "r" (Lower.matchE (vE "s")
               [(.construct (.named "D5" []) "Cons" [.wildcard, .bind "q1"], .load (vE "q1"))]) <|
             .construct "ParseU8" (some []) "mk" [litE 1, vE "b", vE "r"]) ] }
    , { name := "guess_dw", params := [("x", .field)], result := dwTy, isInline := false
        body := .hint dwTy (vE "x") "ixcc.guess.dw" }
    , { name := "main0", params := chParams, result := .field, isInline := false
        body :=
          letE "s0" (callE "io_auth_ch" (chParams.map fun p => vE p.1)) <|
          letE "s1" (.construct "D5" (some []) "Cons" [litE 7, .store (vE "s0")]) <|
          letE "p" (callE "parse_u8" [vE "s1"]) <|
          letE "h1" (callE "b3_hash" [vE "s0"]) <|
          letE "dw" (callE "b3_words" [vE "h1"]) <|
          letE "gw" (callE "guess_dw" [litE 0]) <|
          Lower.matchE (vE "p")
            [(.construct (.named "ParseU8" []) "mk" [.bind "ok", .bind "b", .wildcard],
              Lower.matchE (vE "dw")
                [(.construct (.named "DW" []) "mk" [.bind "d0", .wildcard, .wildcard, .wildcard,
                    .wildcard, .wildcard, .wildcard, .wildcard],
                  Lower.matchE (vE "gw")
                    [(.construct (.named "DW" []) "mk" [.bind "g0", .wildcard, .wildcard, .wildcard,
                        .wildcard, .wildcard, .wildcard, .wildcard],
                      Lower.addE (vE "ok") (Lower.addE (vE "b") (Lower.addE (vE "d0") (vE "g0"))))])])] } ]
  let lp0 : LoweredProgram :=
    { program := { functions := fns, enums := enums }
      tier := .u64
      exportReps := [.nat Lower.natLimit]
      demand := {}
      cert := default }
  let cfg : CompressionConfig :=
    { bindings :=
        [ { fnName := "io_auth_ch", op := .witness .ixvmReadAuthChannel, canInline := false }
        , { fnName := "b3_words", op := .blake3 .hashWords, canInline := false }
        , { fnName := "b3_hash", op := .blake3 .hash, canInline := false } ]
      enums := enums
      enableBlake3 := true
      enableWitnessIO := true }
  let lp1 := lowerCompressionProgram cfg lp0
  if !lp1.program.enums.all (·.name != "D5") then "fail: D5_not_eliminated"
  else if !lp1.program.functions.all (fun f => !f.name.startsWith "_ixvm_") then "fail: copy_adapter_emitted"
  else
    let progMod : Aiur.Modules.Program Nat :=
      { modules := [{ name := moduleName, body := .definitions { program := lp1.program } }] }
    let modProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
      ((((((((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
          Aiur.Library.U64.declarations).append
          Aiur.Library.List.declarations).append
          Aiur.Library.Field.declarations).append
          Aiur.Library.Bytes.declarations).append
          Aiur.Library.Blake3.declarations).append
          WitnessIO.ixvmIOModule).append progMod).toField _
    match Aiur.Modules.prepare modProg ["Prog::main0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      if !World.checkFunctions s lp1.program then
        s!"fail: checkFunctions {reprStr (World.failing s lp1.program)}"
      else if !WitnessIO.checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
      else "ok"


/-! ### Soundness Regression & Negative-Control `#guard` Checks (`S5-06`, `S5-14`) -/

-- 1. Guarded `dropFirstParam` rejects non-matching/dynamic moduli at call sites & bodies.

-- 2. Bare `Blake3::hash` return-type check: rejects `Bytes::Stream → Bytes::Stream` when
-- `byteListAsStream = false`, accepts `Bytes::Stream → [UInt32::U32; 8]`, and wraps with
-- `IxVMIO::address_to_stream(Blake3::digest_bytes(Blake3::hash(_)))` when `byteListAsStream = true`.

-- 3. Transitive `isHintSafeTy` / `isHintSafeTyTransitive`: rejects enums directly,
-- transitively, or cyclically wrapping `DataByteListDesc`, while accepting flat enums.
private def testHintEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "D5", constructors :=
        [{ name := "Nil", fields := [] }, { name := "Cons", fields := [.field, .ptr (.named "D5" [])] }] }
  , { name := "Wrap", constructors := [{ name := "mk", fields := [.named "D5" []] }] }
  , { name := "Outer", constructors := [{ name := "mk", fields := [.tuple [.field, .named "Wrap" []]] }] }
  , { name := "Loop", constructors := [{ name := "mk", fields := [.named "Loop" []] }] }
  , { name := "FlatDW", constructors := [{ name := "mk", fields := List.replicate 8 .field }] } ]

private def testHintDesc : WitnessIO.DataByteListDesc :=
  { enumName := "D5", nilCtor := "Nil", consCtor := "Cons" }


/-- Compile-time Goldilocks smoke check verifying `StarkWire`-style nominal struct lowering:
`ExtGl` (`goldilocks.ext_{add,sub,mul,inv}`), `Digest32`/`Block16` (`blake3.compress` via
`Blake3::iv` + `Blake3::compress`), and `ByteList → Digest32` (`blake3.hash` via `Blake3::hash`),
elaborating cleanly through `Aiur.Modules.prepare` and passing `World.checkFunctions`,
`Blake3Spec.checkBlake3World`, and `WitnessIO.checkIxvmIOFunctions`. -/
def smokeCheckStarkWireIntrinsics : String :=
  let extTy : Lower.Ty := .named "ExtGl" []
  let u64bTy : Lower.Ty := .named "U64Bytes" []
  let digbTy : Lower.Ty := .named "DigestBytes" []
  let digTy : Lower.Ty := .named "Digest32" []
  let blkTy : Lower.Ty := .named "Block16" []
  let digFTy : Lower.Ty := .named "Digest32F" []
  let blkFTy : Lower.Ty := .named "Block16F" []
  let blTy : Lower.Ty := .named "ByteList" []
  let u32Ty : Lower.Ty := TypedRep.u32Ty
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "ExtGl"
        constructors := [{ name := "mk", fields := [.field, .field, .field] }] }
    , { name := "U64Bytes"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] }
    , { name := "DigestBytes"
        constructors := [{ name := "mk", fields := List.replicate 4 u64bTy }] }
    , { name := "Digest32"
        constructors := [{ name := "mk", fields := List.replicate 8 u32Ty }] }
    , { name := "Block16"
        constructors := [{ name := "mk", fields := List.replicate 16 u32Ty }] }
    , { name := "Digest32F"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] }
    , { name := "Block16F"
        constructors := [{ name := "mk", fields := List.replicate 16 .field }] }
    , { name := "ByteList"
        constructors :=
          [ { name := "Nil", fields := [] }
          , { name := "Cons", fields := [.field, .ptr blTy] } ] } ]
  let dummyExt : Expr := .construct "ExtGl" (some []) "mk" [litE 0, litE 0, litE 0]
  let dummyU64b : Expr := .construct "U64Bytes" (some []) "mk" (List.replicate 8 (litE 0))
  let dummyDigb : Expr := .construct "DigestBytes" (some []) "mk" (List.replicate 4 dummyU64b)
  let dummyDig : Expr := .construct "Digest32" (some []) "mk"
    (List.replicate 8 (callE "UInt32::from_field" [litE 0]))
  let dummyBlk : Expr := .construct "Block16" (some []) "mk"
    (List.replicate 16 (callE "UInt32::from_field" [litE 0]))
  let dummyDigF : Expr := .construct "Digest32F" (some []) "mk" (List.replicate 8 (litE 0))
  let dummyBlkF : Expr := .construct "Block16F" (some []) "mk" (List.replicate 16 (litE 0))
  let fns : List Fn :=
    [ { name := "ext_add", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_sub", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_mul", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_inv", params := [("a", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "to_u64_bytes", params := [("v", .field)], result := u64bTy,
        isInline := false, body := dummyU64b }
    , { name := "b3_compress"
        params := [("cv", digTy), ("m", blkTy), ("lo", u32Ty), ("hi", u32Ty),
                   ("len", u32Ty), ("fl", u32Ty)]
        result := digTy, isInline := false, body := dummyDig }
    , { name := "b3_hash", params := [("bs", blTy)], result := digTy,
        isInline := false, body := dummyDig }
    , { name := "b3_compress_f"
        params := [("cv", digFTy), ("m", blkFTy), ("lo", .field), ("hi", .field),
                   ("len", .field), ("fl", .field)]
        result := digFTy, isInline := false, body := dummyDigF }
    , { name := "b3_mmcs"
        params := [("a", digbTy), ("b", digbTy)]
        result := digbTy, isInline := false, body := dummyDigb }
    , { name := "b3_hash_f", params := [("bs", blTy)], result := digFTy,
        isInline := false, body := dummyDigF }
    , { name := "f0", params := [("x", .field)], result := .field, isInline := false
        body :=
          letE "bs" (.construct "ByteList" (some []) "Nil" []) <|
          letE "e0" (.construct "ExtGl" (some []) "mk" [vE "x", litE 1, litE 2]) <|
          letE "e1" (callE "ext_add" [vE "e0", vE "e0"]) <|
          letE "e2" (callE "ext_sub" [vE "e1", vE "e0"]) <|
          letE "e3" (callE "ext_mul" [vE "e2", vE "e1"]) <|
          letE "e4" (callE "ext_inv" [vE "e3"]) <|
          letE "ub" (callE "to_u64_bytes" [vE "x"]) <|
          letE "d0" (callE "b3_hash" [vE "bs"]) <|
          letE "u0" (callE "UInt32::from_field" [litE 0]) <|
          letE "d1" (callE "b3_compress" [vE "d0", dummyBlk, vE "u0", vE "u0", vE "u0", vE "u0"]) <|
          letE "df0" (callE "b3_hash_f" [vE "bs"]) <|
          letE "df1" (callE "b3_compress_f" [vE "df0", dummyBlkF, litE 0, litE 0, litE 0, litE 0]) <|
          letE "dm" (callE "b3_mmcs" [dummyDigb, dummyDigb]) <|
          Lower.matchE (vE "e4")
            [(.construct (.named "ExtGl" []) "mk" [.bind "c0", .wildcard, .wildcard],
              Lower.matchE (vE "ub")
                [(.construct (.named "U64Bytes" []) "mk"
                    [.bind "b0", .wildcard, .wildcard, .wildcard,
                     .wildcard, .wildcard, .wildcard, .wildcard],
                  Lower.matchE (vE "d1")
                    [(.construct (.named "Digest32" []) "mk"
                        [.bind "w0", .wildcard, .wildcard, .wildcard,
                         .wildcard, .wildcard, .wildcard, .wildcard],
                      Lower.matchE (vE "df1")
                        [(.construct (.named "Digest32F" []) "mk"
                            [.bind "wf0", .wildcard, .wildcard, .wildcard,
                             .wildcard, .wildcard, .wildcard, .wildcard],
                          Lower.matchE (vE "dm")
                            [(.construct (.named "DigestBytes" []) "mk"
                                [.construct (.named "U64Bytes" []) "mk"
                                    [.bind "mb0", .wildcard, .wildcard, .wildcard,
                                     .wildcard, .wildcard, .wildcard, .wildcard],
                                 .wildcard, .wildcard, .wildcard],
                              Lower.addE (Lower.addE (Lower.addE (Lower.addE (vE "c0") (vE "b0")) (vE "wf0")) (vE "mb0"))
                                (callE "Blake3::pack_word" [vE "w0"]))])])])])] } ]
  let lp0 : LoweredProgram :=
    { program := { functions := fns, enums := enums }
      tier := .u64
      exportReps := [.nat Lower.natLimit]
      demand := {}
      cert := default }
  let cfg : CompressionConfig :=
    { bindings :=
        [ { fnName := "ext_add", op := .goldilocks .extAdd, canInline := true }
        , { fnName := "ext_sub", op := .goldilocks .extSub, canInline := true }
        , { fnName := "ext_mul", op := .goldilocks .extMul, canInline := true }
        , { fnName := "ext_inv", op := .goldilocks .extInv, canInline := true }
        , { fnName := "to_u64_bytes", op := .goldilocks .toU64Bytes, canInline := false }
        , { fnName := "b3_compress", op := .blake3 .compress, canInline := true }
        , { fnName := "b3_hash", op := .blake3 .hash, canInline := false }
        , { fnName := "b3_compress_f", op := .blake3 .compress, canInline := true }
        , { fnName := "b3_mmcs", op := .blake3 .mmcsCompress, canInline := true }
        , { fnName := "b3_hash_f", op := .blake3 .hash, canInline := false } ]
      enums := enums
      enableGoldilocks := true
      enableBlake3 := true
      enableWitnessIO := false }
  let lp1 := lowerCompressionProgram cfg lp0
  -- Structured root (`f0`, no `main*`): `ByteList` enum must remain intact for entry attachment.
  if !lp1.program.enums.any (·.name == "ByteList") then "fail: ByteList_eliminated_without_main"
  else if !usesGoldilocksLibrary lp1.program.functions then "fail: goldilocks_not_lowered"
  else if !usesBlake3Library lp1.program.functions then "fail: blake3_not_lowered"
  else
    let modProg := linkedProgramWith Aiur.Library.U32.Goldilocks.F
      { linkBlake3 := true, witnessIO := false } lp1
    match Aiur.Modules.prepare modProg ["Prog::f0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      if !World.checkFunctions s lp1.program then
        s!"fail: checkFunctions {reprStr (World.failing s lp1.program)}"
      else if !Blake3Spec.checkBlake3World s then "fail: checkBlake3World"
      else if !WitnessIO.checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
      else "ok"


end IxCC.AiurBackend.CompressionIntrinsics


namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim

/-! ## Aliased / Compression-Linked Typed Artifact Certificate (`AliasedTypedCert`) -/

/-- **Certificate of an aliased, compression-linked typed `IxCCAiur` artifact**
(e.g., `--entry-name IxVM::verify_claim --assert-ok --link-blake3 --witness-io`):
pins `TypedLower.lowerProgram`, `TypedBackward.natCoreProgram`, `TypedWorld.checkTypedWorld`,
the entry-alias specification (`spec`) together with `CompressionIntrinsics.checkCompressionWorld`
(covering `checkAliasEntry`, `Blake3`, `StarkIO`, `KzgIO`, and `IxVMIO` whenever referenced),
`checkDepthPlan`, the selected aliased entry `spec.entry`, and the pure-Lean BLAKE3 digest of
the serialized `.ixa` bytes. -/
structure AliasedTypedCert {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : TypedBackward.natCoreProgram P shapeCert = true
  worldOk : TypedWorld.checkTypedWorld prepared.environment.source lp = true
  spec : CompressionIntrinsics.AliasSpec
  hasWrapper : spec.hasWrapper = true
  targetEq : spec.targetEntry = qualified (entryName entryIdx)
  compressionWorldOk :
    CompressionIntrinsics.checkCompressionWorld prepared.environment.source lp (some spec) = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = spec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactBytesValid :
    ArtifactBytesValid compiled physical dcfg measures plan artifactKind artifactBytes
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `S8-05`: for any reusable `.program` `AliasedTypedCert`, `cert.artifactBytes` is literally
the output of `Aiur.Artifact.package` on the certificate's own checked plan, and
`cert.artifactDigest` is its exact pure-Lean BLAKE3 digest. -/
theorem AliasedTypedCert.artifactBytes_eq_package {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hkind : cert.artifactKind = .program) :
    encodeCheckedPlan cert.compiled cert.physical cert.dcfg cert.measures cert.plan =
      .ok cert.artifactBytes ∧
    (∃ (ex : Aiur.Execution.Export G) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok cert.artifactBytes) ∧
    cert.artifactDigest = Ixon.Address.blake3Pure cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ := encodeCheckedPlan_eq_package hv
  exact ⟨hv, ⟨{ raw with bytecode }, trace, hpkg⟩, cert.digestEq⟩

/-- `checkCompressionWorld` implies `checkAliasEntry` for the certificate's alias wrapper. -/
theorem AliasedTypedCert.checkAliasEntry_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i) :
    CompressionIntrinsics.checkAliasEntry prepared.environment.source cert.spec = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h.1

/-- `checkCompressionWorld` implies `WitnessIO.checkIxvmIOFunctions` whenever `IxVMIO` is referenced. -/
theorem AliasedTypedCert.checkIxvmIO_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hUse : CompressionIntrinsics.usesIxvmIOLibrary lp.program.functions = true) :
    WitnessIO.checkIxvmIOFunctions prepared.environment.source = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [hUse, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-- Rows accepted by an aliased certified plan's `checkMemo` yield a Formal Aiur
`EvalFn` derivation of `cert.spec.entry` on `prepared.environment.source.world`. -/
theorem AliasedTypedCert.evalFn_alias_of_checkMemo
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (Aiur.SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    ∃ (value : Aiur.SourceValue G) (heap : Aiur.Heap G),
      Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world
        cert.spec.entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom).decode
        cert.compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevalFn
  exact ⟨value, heap, hevalFn, hrep⟩

/-- **Certified aliased `--assert-ok` artifact claim (`IxVM::verify_claim(as) -> ()`),
read at the source (escape-free via `Progress.checkShape`)**: any accepted trace of
`cert.spec.entry` on Goldilocks field arguments `as` directly implies that the source
program evaluates on `as.map ZMod.val` to observable `Nat` `1`. -/
theorem AliasedTypedCert.accepted_assertOk_nat
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : AliasedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hAssert : cert.spec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {result : Aiur.Value G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨_, _, evAlias, _⟩ :=
    cert.evalFn_alias_of_checkMemo valid signed rooted outside bound checked arguments decoded
  have hal := CompressionIntrinsics.aliasEntry_sound_of_check
    cert.hasWrapper cert.checkAliasEntry_eq_true evAlias
  simp only [hAssert, ↓reduceIte, cert.targetEq] at hal
  obtain ⟨_, evTarget⟩ := hal
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    TypedClaim.typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered
      TypedGadgets.fieldCompatible64_goldilocks cert.worldOk hexp evTarget
      (fun ns hnsEq => by
        have hlen : ns.length = as.length := by
          have h := congrArg List.length hnsEq
          simp only [List.length_map] at h
          exact h.symm
        exact Progress.neverStuck_of_checkShape (ns := ns) (by rw [hlen]; exact hshape))
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : ((n : Nat) : G) = ((1 : Nat) : G) := by
    rw [Nat.cast_one]
    exact Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rwa [val_natCast_lt hn, val_natCast_lt (by decide)] at hv
  subst hn1
  obtain ⟨k, v, hk, hobs⟩ := hsrc hcov
  exact ⟨k, v, hk, Eq.trans hobs (obs_nat 1)⟩

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.evalFn_alias_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.evalFn_alias_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.accepted_assertOk_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.accepted_assertOk_nat

end IxCC.AiurBackend.CompiledCert

import IxCCAiur.WitnessIOProofs
import IxCCAiur.StreamElimPeel
import IxCCAiur.StreamElimRewrite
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

open private unfusedWorldExcept_prepare_nonProg_sub from IxCCAiur.StreamElimTransport
open private qualifyName_ne_of_safe_se qualifyName_eq_qualified_of_noColon_se find?_eq_some_of_mem_nodup_se from IxCCAiur.StreamElimRewrite

/-! ## Section 6: Existential `ParamsStreamRel` → `ParamsRel` Lifting -/

section ParamsStreamLift

open IxCCAiur.IxVM.Wire (DigestWords)

variable {F : Type} [Field F] [DecidableEq F]

/-- Lowered type helper matching `BoxedValRel boxed`: `.ptr t` if `boxed`, else `t`. -/
def boxedLowerTy (boxed : Bool) (t : Lower.Ty) : Lower.Ty :=
  if boxed then .ptr t else t

def bytesLowerTy (desc : ParamsDesc) : Lower.Ty :=
  .named (dataName desc.bytes.dataId) []

def digestLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.digest.isPtr (.named (dataName desc.digest.dataId) [])

def bytesPairLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.bytesPair.isPtr (.named (dataName desc.bytesPair.dataId) [])

def bytesListLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.bytesList.isPtr (.named (dataName desc.bytesList.dataId) [])

def tagsPairLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.tagsPair.isPtr (.named (dataName desc.tagsPair.dataId) [])

def tagsListLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.tagsList.isPtr (.named (dataName desc.tagsList.dataId) [])

def paramsLowerTy (desc : ParamsDesc) : Lower.Ty :=
  boxedLowerTy desc.params.isPtr (.named (dataName desc.params.dataId) [])

/-- Decidable check that `enums` declares `enumName` with constructor `ctorName` having exact
lowered field types `expectedFields`. -/
def checkEnumCtorFields (enums : List Aiur.Generic.EnumDecl) (enumName ctorName : String)
    (expectedFields : List Lower.Ty) : Bool :=
  match enums.find? (·.name == enumName) with
  | none => false
  | some ed =>
    match ed.constructors.find? (·.name == ctorName) with
    | none => false
    | some c => c.fields == expectedFields

/-- Decidable check that `enums` (from `lpOrig.program.enums`) matches all 7 `ParamsDesc` enum
declarations, with all 6 non-byteList enums distinct from `desc.byteListDesc.enumName`. -/
def checkParamsDescEnums (enums : List Aiur.Generic.EnumDecl) (desc : ParamsDesc) : Bool :=
  let bytesNm := dataName desc.bytes.dataId
  let digNm := dataName desc.digest.dataId
  let bpNm := dataName desc.bytesPair.dataId
  let blNm := dataName desc.bytesList.dataId
  let tpNm := dataName desc.tagsPair.dataId
  let tlNm := dataName desc.tagsList.dataId
  let pNm := dataName desc.params.dataId
  enums.any (·.name == bytesNm) &&
  (digNm != bytesNm) &&
  checkEnumCtorFields enums digNm desc.digest.mkCtor (List.replicate 8 .field) &&
  (bpNm != bytesNm) &&
  checkEnumCtorFields enums bpNm desc.bytesPair.mkCtor
    [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
     boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] &&
  (blNm != bytesNm) &&
  checkEnumCtorFields enums blNm desc.bytesList.nilCtor [] &&
  checkEnumCtorFields enums blNm desc.bytesList.consCtor
    [boxedLowerTy desc.bytesList.headNeedsPtr (bytesPairLowerTy desc),
     boxedLowerTy desc.bytesList.tailNeedsPtr (bytesListLowerTy desc)] &&
  (tpNm != bytesNm) &&
  checkEnumCtorFields enums tpNm desc.tagsPair.mkCtor
    [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
     boxedLowerTy desc.tagsPair.sndNeedsPtr .field] &&
  (tlNm != bytesNm) &&
  checkEnumCtorFields enums tlNm desc.tagsList.nilCtor [] &&
  checkEnumCtorFields enums tlNm desc.tagsList.consCtor
    [boxedLowerTy desc.tagsList.headNeedsPtr (tagsPairLowerTy desc),
     boxedLowerTy desc.tagsList.tailNeedsPtr (tagsListLowerTy desc)] &&
  (pNm != bytesNm) &&
  checkEnumCtorFields enums pNm desc.params.mkCtor
    [boxedLowerTy desc.params.claimNeedsPtr (bytesLowerTy desc),
     boxedLowerTy desc.params.constsNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.blobsNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.rolesNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.treesNeedsPtr (bytesListLowerTy desc),
     boxedLowerTy desc.params.hintsNeedsPtr (tagsListLowerTy desc),
     boxedLowerTy desc.params.adviceNeedsPtr (bytesListLowerTy desc)]

omit [Field F] [DecidableEq F] in
private theorem checkEnumCtorFields_sound {enums : List Aiur.Generic.EnumDecl}
    {enumName ctorName : String} {expectedFields : List Lower.Ty}
    (h : checkEnumCtorFields enums enumName ctorName expectedFields = true) :
    enums.any (·.name == enumName) = true ∧
    ∃ ed c, enums.find? (·.name == enumName) = some ed ∧
      ed.constructors.find? (·.name == ctorName) = some c ∧
      c.fields = expectedFields := by
  unfold checkEnumCtorFields at h
  cases hed : enums.find? (·.name == enumName) with
  | none => rw [hed] at h; cases h
  | some ed =>
    rw [hed] at h; dsimp only at h
    cases hc : ed.constructors.find? (·.name == ctorName) with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; simp only [beq_iff_eq] at h
      refine ⟨List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hed,
        by simpa using List.find?_some hed⟩, ed, c, rfl, hc, h⟩

omit [Field F] [DecidableEq F] in
private theorem absTyOfLower_boxed_se {enums : List Aiur.Generic.EnumDecl}
    (boxed : Bool) (t : Lower.Ty) :
    absTyOfLower enums (boxedLowerTy boxed t) =
      if boxed then .ptr (absTyOfLower enums t) else absTyOfLower enums t := by
  cases boxed <;> rfl

omit [Field F] [DecidableEq F] in
private theorem absTyOfLower_named_of_any_se {enums : List Aiur.Generic.EnumDecl} {nm : String}
    (hany : enums.any (·.name == nm) = true) :
    absTyOfLower enums (.named nm []) = .enum nm := by
  simp [absTyOfLower, hany]

omit [Field F] [DecidableEq F] in
private theorem qualified_dataName_ne_of_ne_se {id1 id2 : Nat}
    (hne : dataName id1 ≠ dataName id2) :
    dataQName id1 ≠ qualified (dataName id2) := by
  intro h
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [dataQName, qualified, moduleName, String.toList_append] at h1
  exact hne (String.ext h1)

omit [Field F] [DecidableEq F] in
private theorem qualified_dataName_ne_byteStream_se (id : Nat) :
    dataQName id ≠ Blake3Spec.byteStreamEnum := by
  intro h
  have h1 := congrArg (fun s => s.toList.head?) h
  have hL : (dataQName id).toList.head? = some 'P' := by
    simp [dataQName, qualified, moduleName, String.toList_append]
  have hR : Blake3Spec.byteStreamEnum.toList.head? = some '$' := by
    simp [Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol]
  rw [hL, hR] at h1
  cases h1

omit [DecidableEq F] in
/-- Lift any `ByteStreamRel hOpt bs vOpt` into a virtual `DataByteListRel` value on an
extended `hOrig1`, maintaining `ShadowHeap d hOpt hOrig1`. -/
theorem liftDataByteList_of_byteStreamRel {d : DataByteListDesc} {hOpt : Heap F} :
    ∀ {bs : List UInt8} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap d hOpt hOrig0 →
      ByteStreamRel hOpt bs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig1 bs vOrig ∧
        ShadowHeap d hOpt hOrig1
  | [], _, hOrig0, hsh0, _ =>
    ⟨hOrig0, .construct (qualified d.enumName) d.nilCtor [], Heap.Extends.refl _, .nil, hsh0⟩
  | b :: rest, _, hOrig0, hsh0, hbs => by
    cases hbs with | @cons _ _ aOpt _ vTailOpt hAt hHead hTail =>
    obtain ⟨hOrig1, vTailOrig, ext01, hdlTail, hsh1⟩ :=
      liftDataByteList_of_byteStreamRel hsh0 hTail
    have hTailPtr : ∃ aTail, vTailOpt = .ptr (.enum Blake3Spec.byteStreamEnum) aTail := by
      cases hTail with
      | nil _ => exact ⟨_, rfl⟩
      | cons _ _ _ => exact ⟨_, rfl⟩
    obtain ⟨aTail, rfl⟩ := hTailPtr
    let hOrig2 := hOrig1 ++ [vTailOrig]
    have ext12 : Heap.Extends hOrig1 hOrig2 := Heap.Extends.snoc _ _
    exact ⟨hOrig2,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig1.length],
      ext01.trans ext12,
      .cons (by simp [hOrig2]) (hdlTail.mono ext12),
      hsh1.snoc_orig_byteList hTail hdlTail⟩

omit [DecidableEq F] in
/-- Generic `BoxedValRel` lifting combinator handling all 15 boxed/unboxed fields across
`ParamsStreamRel` → `ParamsRel` uniformly while preserving `StreamValRel`, `ValHasAbsTy2`,
and `ShadowHeap`. -/
private theorem liftBoxedValRel_se {α : Type} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {boxed : Bool} {ROpt ROrig : Heap F → α → SourceValue F → Prop}
    {t : ByteListAbsTy} {a : α} {vOpt : SourceValue F} {hOrig0 : Heap F}
    (hneDB : qualified d.enumName ≠ Blake3Spec.byteStreamEnum)
    (hMono : ∀ {h1 h2 : Heap F} {x w}, Heap.Extends h1 h2 → ROrig h1 x w → ROrig h2 x w)
    (hLift : ∀ (hOrigA : Heap F) (wOpt : SourceValue F),
      ShadowHeap d hOpt hOrigA → ROpt hOpt a wOpt →
      ∃ hOrigB wOrig,
        Heap.Extends hOrigA hOrigB ∧
        ROrig hOrigB a wOrig ∧
        StreamValRel d hOpt hOrigB wOpt wOrig ∧
        ValHasAbsTy2 d enums closed hOpt t wOpt ∧
        ShadowHeap d hOpt hOrigB)
    (hsh0 : ShadowHeap d hOpt hOrig0)
    (hBox : BoxedValRel boxed ROpt hOpt a vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      BoxedValRel boxed ROrig hOrig1 a vOrig ∧
      StreamValRel d hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 d enums closed hOpt (if boxed then .ptr t else t) vOpt ∧
      ShadowHeap d hOpt hOrig1 := by
  cases boxed with
  | false =>
    simp only [BoxedValRel, Bool.false_eq_true, ↓reduceIte] at hBox ⊢
    exact hLift hOrig0 vOpt hsh0 hBox
  | true =>
    simp only [BoxedValRel, ↓reduceIte] at hBox ⊢
    obtain ⟨addrOpt, innerOpt, hAtOpt, rfl, hInOpt⟩ := hBox
    obtain ⟨hOrig1, innerOrig, ext01, hInOrig, hRelIn, hTyIn, hsh1⟩ :=
      hLift hOrig0 innerOpt hsh0 hInOpt
    let hOrig2 := hOrig1 ++ [innerOrig]
    have ext12 : Heap.Extends hOrig1 hOrig2 := Heap.Extends.snoc _ _
    have hnoB : coreTyNoByteStream innerOrig.type := hRelIn.orig_noByteStream hneDB
    have htyEq : innerOpt.type = rewriteCoreTy d innerOrig.type := hRelIn.type_eq
    have hRelIn2 : StreamValRel d hOpt hOrig2 innerOpt innerOrig :=
      hRelIn.mono (Heap.Extends.refl _) ext12
    have hRelPtr : StreamValRel d hOpt hOrig2
        (.ptr innerOpt.type addrOpt) (.ptr innerOrig.type hOrig1.length) :=
      .ptr hnoB htyEq hAtOpt (by simp [hOrig2]) rfl rfl hRelIn2
    have hTyPtr : ValHasAbsTy2 d enums closed hOpt (.ptr t) (.ptr innerOpt.type addrOpt) :=
      .ptr (htyEq ▸ rewriteCoreTy_ne_byteStreamEnum' d hnoB) hAtOpt rfl hTyIn
    have hsh2 : ShadowHeap d hOpt hOrig2 :=
      hsh1.snoc_orig_shadow hAtOpt (ShadowValRel.ofStreamValRel hRelIn)
    exact ⟨hOrig2, .ptr innerOrig.type hOrig1.length, ext01.trans ext12,
      ⟨hOrig1.length, innerOrig, by simp [hOrig2], rfl, hMono ext12 hInOrig⟩,
      hRelPtr, hTyPtr, hsh2⟩

omit [DecidableEq F] in
private theorem streamValRel_fieldList_se {d : DataByteListDesc} {hOpt hOrig : Heap F} :
    ∀ ns : List Nat,
      List.Forall₂ (StreamValRel d hOpt hOrig)
        (ns.map fun n => .field (n : F)) (ns.map fun n => .field (n : F))
  | [] => .nil
  | _ :: rest => .cons (.field _) (streamValRel_fieldList_se rest)

omit [DecidableEq F] in
private theorem liftDigestWordsRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F} {dig : DigestWords} {vOpt : SourceValue F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hDig : DigestWordsRel desc hOpt dig vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      DigestWordsRel desc hOrig1 dig vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (digestLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAny, ed, c, hed, hc, hcf⟩ := checkEnumCtorFields_sound hDigCtor
  rw [digestLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAny]
  refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
    (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hDig
  subst hw
  have hvsRel := streamValRel_fieldList_se (F := F) (d := desc.byteListDesc) (hOpt := hOpt)
    (hOrig := hOrigA) (digestToNats dig)
  have hvsTy : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums c.fields)
      ((digestToNats dig).map fun n => .field (n : F)) := by
    rw [hcf]
    rcases dig with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    simp only [digestToNats, List.replicate, absTyOfLowerList, absTyOfLower]
    exact .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) .nil
  exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
    .construct (qualified_dataName_ne_of_ne_se hneDig)
      (qualified_dataName_ne_byteStream_se desc.digest.dataId) hvsRel,
    .enum hneDig hed hc hvsTy, hshA⟩

omit [DecidableEq F] in
private theorem liftKeyedBytesPairRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F}
    {kb : DigestWords × List UInt8} {vOpt : SourceValue F}
    (hBytesAny : enums.any (·.name == dataName desc.bytes.dataId) = true)
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneBP : dataName desc.bytesPair.dataId ≠ desc.byteListDesc.enumName)
    (hBPCtor : checkEnumCtorFields enums (dataName desc.bytesPair.dataId) desc.bytesPair.mkCtor
      [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hBP : KeyedBytesPairStreamRel desc hOpt kb vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      KeyedBytesPairRel desc hOrig1 kb vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (bytesPairLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAnyBP, edBP, cBP, hedBP, hcBP, hcfBP⟩ := checkEnumCtorFields_sound hBPCtor
  rw [bytesPairLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBP]
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
    (fun ext ⟨wk, wbs, hw, hk, hbs⟩ => ⟨wk, wbs, hw,
      BoxedValRel.mono ext hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext hbs (fun e h' => DataByteListRel.mono e h')⟩)
    (fun hOrigA wOpt hshA ⟨wkOpt, wbsOpt, hwEq, hkOpt, hbsOpt⟩ => ?_) hsh0 hBP
  subst hwEq
  obtain ⟨hOrig1, wkOrig, extA1, hkOrig, hRelK, hTyK, hsh1⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DigestWordsRel desc) (t := absTyOfLower enums (digestLowerTy desc)) hneDB
      (fun e h' => DigestWordsRel.mono e h')
      (fun h0 w0 hs0 hd0 => liftDigestWordsRel_se (closed := closed) hneDig hDigCtor hs0 hd0)
      hshA hkOpt
  obtain ⟨hOrig2, wbsOrig, ext12, hbsOrig, hRelBS, hTyBS, hsh2⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
      (t := .enum desc.byteListDesc.enumName) hneDB
      (fun e h' => DataByteListRel.mono e h')
      (fun h0 w0 hs0 hbs0 => by
        obtain ⟨h1, v1, ext01, hdl1, hs1⟩ := liftDataByteList_of_byteStreamRel hs0 hbs0
        exact ⟨h1, v1, ext01, hdl1, .byteList hbs0 hdl1, .byteList hbs0, hs1⟩)
      hsh1 hbsOpt
  have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums cBP.fields) [wkOpt, wbsOpt] := by
    rw [hcfBP]
    simp only [absTyOfLowerList, absTyOfLower_boxed_se, bytesLowerTy,
      absTyOfLower_named_of_any_se hBytesAny]
    exact .cons hTyK (.cons hTyBS .nil)
  exact ⟨hOrig2,
    .construct (dataQName desc.bytesPair.dataId) desc.bytesPair.mkCtor [wkOrig, wbsOrig],
    extA1.trans ext12,
    ⟨wkOrig, wbsOrig, rfl,
      BoxedValRel.mono ext12 hkOrig (fun e h' => DigestWordsRel.mono e h'), hbsOrig⟩,
    .construct (qualified_dataName_ne_of_ne_se hneBP)
      (qualified_dataName_ne_byteStream_se desc.bytesPair.dataId)
      (.cons (hRelK.mono (Heap.Extends.refl _) ext12) (.cons hRelBS .nil)),
    .enum hneBP hedBP hcBP hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedBytesListRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F}
    (hBytesAny : enums.any (·.name == dataName desc.bytes.dataId) = true)
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneBP : dataName desc.bytesPair.dataId ≠ desc.byteListDesc.enumName)
    (hBPCtor : checkEnumCtorFields enums (dataName desc.bytesPair.dataId) desc.bytesPair.mkCtor
      [boxedLowerTy desc.bytesPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.bytesPair.sndNeedsPtr (bytesLowerTy desc)] = true)
    (hneBL : dataName desc.bytesList.dataId ≠ desc.byteListDesc.enumName)
    (hBLNil : checkEnumCtorFields enums (dataName desc.bytesList.dataId) desc.bytesList.nilCtor [] = true)
    (hBLCons : checkEnumCtorFields enums (dataName desc.bytesList.dataId) desc.bytesList.consCtor
      [boxedLowerTy desc.bytesList.headNeedsPtr (bytesPairLowerTy desc),
       boxedLowerTy desc.bytesList.tailNeedsPtr (bytesListLowerTy desc)] = true) :
    ∀ {xs : List (DigestWords × List UInt8)} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap desc.byteListDesc hOpt hOrig0 →
      KeyedBytesListStreamRel desc hOpt xs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        KeyedBytesListRel desc hOrig1 xs vOrig ∧
        StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
        ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (bytesListLowerTy desc)) vOpt ∧
        ShadowHeap desc.byteListDesc hOpt hOrig1
  | [], vOpt, hOrig0, hsh0, hNil => by
    obtain ⟨hAnyBL, edBL, cNil, hedBL, hcNil, hcfNil⟩ := checkEnumCtorFields_sound hBLNil
    rw [bytesListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBL]
    refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
      (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hNil
    subst hw
    exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
      .construct (qualified_dataName_ne_of_ne_se hneBL)
        (qualified_dataName_ne_byteStream_se desc.bytesList.dataId) .nil,
      .enum hneBL hedBL hcNil (by rw [hcfNil]; exact .nil), hshA⟩
  | kb :: rest, vOpt, hOrig0, hsh0, hCons => by
    obtain ⟨hAnyBL, edBL, cCons, hedBL, hcCons, hcfCons⟩ := checkEnumCtorFields_sound hBLCons
    have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
      qualified_dataName_ne_byteStream_se desc.bytes.dataId
    rw [bytesListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyBL]
    refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
      (fun ext ⟨whd, wtl, hw, hhd, htl⟩ => ⟨whd, wtl, hw,
        BoxedValRel.mono ext hhd (fun e h' => KeyedBytesPairRel.mono e h'),
        BoxedValRel.mono ext htl (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨whdOpt, wtlOpt, hwEq, hhdOpt, htlOpt⟩ => ?_) hsh0 hCons
    subst hwEq
    obtain ⟨hOrig1, whdOrig, extA1, hhdOrig, hRelHd, hTyHd, hsh1⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedBytesPairRel desc) (t := absTyOfLower enums (bytesPairLowerTy desc)) hneDB
        (fun e h' => KeyedBytesPairRel.mono e h')
        (fun h0 w0 hs0 hbp0 => liftKeyedBytesPairRel_se (closed := closed) hBytesAny hneDig hDigCtor hneBP hBPCtor hs0 hbp0)
        hshA hhdOpt
    obtain ⟨hOrig2, wtlOrig, ext12, htlOrig, hRelTl, hTyTl, hsh2⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
        (fun e h' => KeyedBytesListRel.mono e h')
        (fun h0 w0 hs0 hbl0 => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor hneBP hBPCtor
          hneBL hBLNil hBLCons hs0 hbl0)
        hsh1 htlOpt
    have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
        (absTyOfLowerList enums cCons.fields) [whdOpt, wtlOpt] := by
      rw [hcfCons]
      simp only [absTyOfLowerList, absTyOfLower_boxed_se]
      exact .cons hTyHd (.cons hTyTl .nil)
    exact ⟨hOrig2,
      .construct (dataQName desc.bytesList.dataId) desc.bytesList.consCtor [whdOrig, wtlOrig],
      extA1.trans ext12,
      ⟨whdOrig, wtlOrig, rfl,
        BoxedValRel.mono ext12 hhdOrig (fun e h' => KeyedBytesPairRel.mono e h'), htlOrig⟩,
      .construct (qualified_dataName_ne_of_ne_se hneBL)
        (qualified_dataName_ne_byteStream_se desc.bytesList.dataId)
        (.cons (hRelHd.mono (Heap.Extends.refl _) ext12) (.cons hRelTl .nil)),
      .enum hneBL hedBL hcCons hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedTagsPairRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt hOrig0 : Heap F}
    {kt : DigestWords × Nat} {vOpt : SourceValue F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneTP : dataName desc.tagsPair.dataId ≠ desc.byteListDesc.enumName)
    (hTPCtor : checkEnumCtorFields enums (dataName desc.tagsPair.dataId) desc.tagsPair.mkCtor
      [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.tagsPair.sndNeedsPtr .field] = true)
    (hsh0 : ShadowHeap desc.byteListDesc hOpt hOrig0)
    (hTP : KeyedTagsPairRel desc hOpt kt vOpt) :
    ∃ hOrig1 vOrig,
      Heap.Extends hOrig0 hOrig1 ∧
      KeyedTagsPairRel desc hOrig1 kt vOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (tagsPairLowerTy desc)) vOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig1 := by
  obtain ⟨hAnyTP, edTP, cTP, hedTP, hcTP, hcfTP⟩ := checkEnumCtorFields_sound hTPCtor
  rw [tagsPairLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTP]
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
    (fun ext ⟨wk, wtag, hw, hk, ht⟩ => ⟨wk, wtag, hw,
      BoxedValRel.mono ext hk (fun e h' => DigestWordsRel.mono e h'),
      BoxedValRel.mono ext ht (fun _ h' => h')⟩)
    (fun hOrigA wOpt hshA ⟨wkOpt, wtOpt, hwEq, hkOpt, htOpt⟩ => ?_) hsh0 hTP
  subst hwEq
  obtain ⟨hOrig1, wkOrig, extA1, hkOrig, hRelK, hTyK, hsh1⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := DigestWordsRel desc) (t := absTyOfLower enums (digestLowerTy desc)) hneDB
      (fun e h' => DigestWordsRel.mono e h')
      (fun h0 w0 hs0 hd0 => liftDigestWordsRel_se (closed := closed) hneDig hDigCtor hs0 hd0)
      hshA hkOpt
  obtain ⟨hOrig2, wtOrig, ext12, htOrig, hRelT, hTyT, hsh2⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (ROrig := fun _ n w => w = .field (n : F)) (t := .pf) hneDB
      (fun _ h' => h')
      (fun h0 w0 hs0 hw0 => by
        subst hw0
        exact ⟨h0, .field _, Heap.Extends.refl _, rfl, .field _, .noD rfl (.field _), hs0⟩)
      hsh1 htOpt
  have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
      (absTyOfLowerList enums cTP.fields) [wkOpt, wtOpt] := by
    rw [hcfTP]
    simp only [absTyOfLowerList, absTyOfLower_boxed_se, absTyOfLower]
    exact .cons hTyK (.cons hTyT .nil)
  exact ⟨hOrig2,
    .construct (dataQName desc.tagsPair.dataId) desc.tagsPair.mkCtor [wkOrig, wtOrig],
    extA1.trans ext12,
    ⟨wkOrig, wtOrig, rfl,
      BoxedValRel.mono ext12 hkOrig (fun e h' => DigestWordsRel.mono e h'), htOrig⟩,
    .construct (qualified_dataName_ne_of_ne_se hneTP)
      (qualified_dataName_ne_byteStream_se desc.tagsPair.dataId)
      (.cons (hRelK.mono (Heap.Extends.refl _) ext12) (.cons hRelT .nil)),
    .enum hneTP hedTP hcTP hTyFlds, hsh2⟩

omit [DecidableEq F] in
private theorem liftKeyedTagsListRel_se {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F}
    (hneDig : dataName desc.digest.dataId ≠ desc.byteListDesc.enumName)
    (hDigCtor : checkEnumCtorFields enums (dataName desc.digest.dataId) desc.digest.mkCtor
      (List.replicate 8 .field) = true)
    (hneTP : dataName desc.tagsPair.dataId ≠ desc.byteListDesc.enumName)
    (hTPCtor : checkEnumCtorFields enums (dataName desc.tagsPair.dataId) desc.tagsPair.mkCtor
      [boxedLowerTy desc.tagsPair.fstNeedsPtr (digestLowerTy desc),
       boxedLowerTy desc.tagsPair.sndNeedsPtr .field] = true)
    (hneTL : dataName desc.tagsList.dataId ≠ desc.byteListDesc.enumName)
    (hTLNil : checkEnumCtorFields enums (dataName desc.tagsList.dataId) desc.tagsList.nilCtor [] = true)
    (hTLCons : checkEnumCtorFields enums (dataName desc.tagsList.dataId) desc.tagsList.consCtor
      [boxedLowerTy desc.tagsList.headNeedsPtr (tagsPairLowerTy desc),
       boxedLowerTy desc.tagsList.tailNeedsPtr (tagsListLowerTy desc)] = true) :
    ∀ {xs : List (DigestWords × Nat)} {vOpt : SourceValue F} {hOrig0 : Heap F},
      ShadowHeap desc.byteListDesc hOpt hOrig0 →
      KeyedTagsListRel desc hOpt xs vOpt →
      ∃ hOrig1 vOrig,
        Heap.Extends hOrig0 hOrig1 ∧
        KeyedTagsListRel desc hOrig1 xs vOrig ∧
        StreamValRel desc.byteListDesc hOpt hOrig1 vOpt vOrig ∧
        ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (tagsListLowerTy desc)) vOpt ∧
        ShadowHeap desc.byteListDesc hOpt hOrig1
  | [], vOpt, hOrig0, hsh0, hNil => by
    obtain ⟨hAnyTL, edTL, cNil, hedTL, hcNil, hcfNil⟩ := checkEnumCtorFields_sound hTLNil
    rw [tagsListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTL]
    refine liftBoxedValRel_se (qualified_dataName_ne_byteStream_se desc.bytes.dataId)
      (fun _ h => h) (fun hOrigA wOpt hshA hw => ?_) hsh0 hNil
    subst hw
    exact ⟨hOrigA, _, Heap.Extends.refl _, rfl,
      .construct (qualified_dataName_ne_of_ne_se hneTL)
        (qualified_dataName_ne_byteStream_se desc.tagsList.dataId) .nil,
      .enum hneTL hedTL hcNil (by rw [hcfNil]; exact .nil), hshA⟩
  | kt :: rest, vOpt, hOrig0, hsh0, hCons => by
    obtain ⟨hAnyTL, edTL, cCons, hedTL, hcCons, hcfCons⟩ := checkEnumCtorFields_sound hTLCons
    have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
      qualified_dataName_ne_byteStream_se desc.bytes.dataId
    rw [tagsListLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyTL]
    refine liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed) hneDB
      (fun ext ⟨whd, wtl, hw, hhd, htl⟩ => ⟨whd, wtl, hw,
        BoxedValRel.mono ext hhd (fun e h' => KeyedTagsPairRel.mono e h'),
        BoxedValRel.mono ext htl (fun e h' => KeyedTagsListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨whdOpt, wtlOpt, hwEq, hhdOpt, htlOpt⟩ => ?_) hsh0 hCons
    subst hwEq
    obtain ⟨hOrig1, whdOrig, extA1, hhdOrig, hRelHd, hTyHd, hsh1⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedTagsPairRel desc) (t := absTyOfLower enums (tagsPairLowerTy desc)) hneDB
        (fun e h' => KeyedTagsPairRel.mono e h')
        (fun h0 w0 hs0 htp0 => liftKeyedTagsPairRel_se (closed := closed) hneDig hDigCtor hneTP hTPCtor hs0 htp0)
        hshA hhdOpt
    obtain ⟨hOrig2, wtlOrig, ext12, htlOrig, hRelTl, hTyTl, hsh2⟩ :=
      liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
        (ROrig := KeyedTagsListRel desc) (t := absTyOfLower enums (tagsListLowerTy desc)) hneDB
        (fun e h' => KeyedTagsListRel.mono e h')
        (fun h0 w0 hs0 htl0 => liftKeyedTagsListRel_se (closed := closed) hneDig hDigCtor hneTP hTPCtor
          hneTL hTLNil hTLCons hs0 htl0)
        hsh1 htlOpt
    have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
        (absTyOfLowerList enums cCons.fields) [whdOpt, wtlOpt] := by
      rw [hcfCons]
      simp only [absTyOfLowerList, absTyOfLower_boxed_se]
      exact .cons hTyHd (.cons hTyTl .nil)
    exact ⟨hOrig2,
      .construct (dataQName desc.tagsList.dataId) desc.tagsList.consCtor [whdOrig, wtlOrig],
      extA1.trans ext12,
      ⟨whdOrig, wtlOrig, rfl,
        BoxedValRel.mono ext12 hhdOrig (fun e h' => KeyedTagsPairRel.mono e h'), htlOrig⟩,
      .construct (qualified_dataName_ne_of_ne_se hneTL)
        (qualified_dataName_ne_byteStream_se desc.tagsList.dataId)
        (.cons (hRelHd.mono (Heap.Extends.refl _) ext12) (.cons hRelTl .nil)),
      .enum hneTL hedTL hcCons hTyFlds, hsh2⟩

omit [DecidableEq F] in
/-- **Existential `ParamsStreamRel` → `ParamsRel` Lifting (`exists_paramsRel_streamValRel_of_paramsStreamRel`):**
given any `ParamsStreamRel desc hOpt p vpOpt` produced by `readParamsStreamFn`, constructs a
virtual heap `hOrig` and value `vpOrig` satisfying:
- `ParamsRel desc hOrig p vpOrig`,
- `StreamValRel desc.byteListDesc hOpt hOrig vpOpt vpOrig`,
- `ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (paramsLowerTy desc)) vpOpt`,
- `ShadowHeap desc.byteListDesc hOpt hOrig` (for `+0` ROM constructor-depth bounding!). -/
theorem exists_paramsRel_streamValRel_of_paramsStreamRel
    {desc : ParamsDesc} {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {hOpt : Heap F} {p : VerifyParams} {vpOpt : SourceValue F}
    (hEnums : checkParamsDescEnums enums desc = true)
    (hStream : ParamsStreamRel desc hOpt p vpOpt) :
    ∃ hOrig vpOrig,
      ParamsRel desc hOrig p vpOrig ∧
      StreamValRel desc.byteListDesc hOpt hOrig vpOpt vpOrig ∧
      ValHasAbsTy2 desc.byteListDesc enums closed hOpt (absTyOfLower enums (paramsLowerTy desc)) vpOpt ∧
      ShadowHeap desc.byteListDesc hOpt hOrig := by
  unfold checkParamsDescEnums at hEnums
  dsimp only at hEnums
  simp only [Bool.and_eq_true, bne_iff_ne] at hEnums
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBytesAny, hneDig⟩, hDigCtor⟩, hneBP⟩, hBPCtor⟩, hneBL⟩, hBLNil⟩, hBLCons⟩,
    hneTP⟩, hTPCtor⟩, hneTL⟩, hTLNil⟩, hTLCons⟩, hneP⟩, hPCtor⟩ := hEnums
  obtain ⟨hAnyP, edP, cP, hedP, hcP, hcfP⟩ := checkEnumCtorFields_sound hPCtor
  have hneDB : qualified desc.byteListDesc.enumName ≠ Blake3Spec.byteStreamEnum :=
    qualified_dataName_ne_byteStream_se desc.bytes.dataId
  have hshEmpty : ShadowHeap desc.byteListDesc hOpt ([] : Heap F) :=
    fun _ _ hget => by simp at hget
  rw [paramsLowerTy, absTyOfLower_boxed_se, absTyOfLower_named_of_any_se hAnyP]
  obtain ⟨hOrig, vpOrig, _, hPRel, hSRel, hTy, hsh⟩ :=
    liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
      (hOrig0 := []) (t := .enum (dataName desc.params.dataId))
      (ROrig := fun h p' v' => ∃ w0 w1 w2 w3 w4 w5 w6,
        v' = .construct (dataQName desc.params.dataId) desc.params.mkCtor [w0, w1, w2, w3, w4, w5, w6] ∧
        BoxedValRel desc.params.claimNeedsPtr
          (DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor) h p'.claim w0 ∧
        BoxedValRel desc.params.constsNeedsPtr (KeyedBytesListRel desc) h p'.consts w1 ∧
        BoxedValRel desc.params.blobsNeedsPtr (KeyedBytesListRel desc) h p'.blobs w2 ∧
        BoxedValRel desc.params.rolesNeedsPtr (KeyedBytesListRel desc) h p'.roles w3 ∧
        BoxedValRel desc.params.treesNeedsPtr (KeyedBytesListRel desc) h p'.trees w4 ∧
        BoxedValRel desc.params.hintsNeedsPtr (KeyedTagsListRel desc) h p'.hints w5 ∧
        BoxedValRel desc.params.adviceNeedsPtr (KeyedBytesListRel desc) h p'.advice w6)
      hneDB
      (fun ext ⟨w0, w1, w2, w3, w4, w5, w6, hw, h0, h1, h2, h3, h4, h5, h6⟩ =>
        ⟨w0, w1, w2, w3, w4, w5, w6, hw,
          BoxedValRel.mono ext h0 (fun e h' => DataByteListRel.mono e h'),
          BoxedValRel.mono ext h1 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h2 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h3 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h4 (fun e h' => KeyedBytesListRel.mono e h'),
          BoxedValRel.mono ext h5 (fun e h' => KeyedTagsListRel.mono e h'),
          BoxedValRel.mono ext h6 (fun e h' => KeyedBytesListRel.mono e h')⟩)
      (fun hOrigA wOpt hshA ⟨w0Opt, w1Opt, w2Opt, w3Opt, w4Opt, w5Opt, w6Opt,
          hwEq, h0Opt, h1Opt, h2Opt, h3Opt, h4Opt, h5Opt, h6Opt⟩ => by
        subst hwEq
        obtain ⟨h1, w0Orig, e01, h0Orig, r0, t0, s1⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (t := .enum desc.byteListDesc.enumName)
            (ROrig := DataByteListRel (dataQName desc.bytes.dataId) desc.bytes.nilCtor desc.bytes.consCtor)
            hneDB (fun e h' => DataByteListRel.mono e h')
            (fun hA wA hsA hbsA => by
              obtain ⟨hB, vB, extAB, hdlB, hsB⟩ := liftDataByteList_of_byteStreamRel hsA hbsA
              exact ⟨hB, vB, extAB, hdlB, .byteList hbsA hdlB, .byteList hbsA, hsB⟩)
            hshA h0Opt
        obtain ⟨h2, w1Orig, e12, h1Orig, r1, t1, s2⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s1 h1Opt
        obtain ⟨h3, w2Orig, e23, h2Orig, r2, t2, s3⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s2 h2Opt
        obtain ⟨h4, w3Orig, e34, h3Orig, r3, t3, s4⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s3 h3Opt
        obtain ⟨h5, w4Orig, e45, h4Orig, r4, t4, s5⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s4 h4Opt
        obtain ⟨h6, w5Orig, e56, h5Orig, r5, t5, s6⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedTagsListRel desc) (t := absTyOfLower enums (tagsListLowerTy desc)) hneDB
            (fun e h' => KeyedTagsListRel.mono e h')
            (fun hA wA hsA htlA => liftKeyedTagsListRel_se (closed := closed) hneDig hDigCtor
              hneTP hTPCtor hneTL hTLNil hTLCons hsA htlA)
            s5 h5Opt
        obtain ⟨h7, w6Orig, e67, h6Orig, r6, t6, s7⟩ :=
          liftBoxedValRel_se (d := desc.byteListDesc) (enums := enums) (closed := closed)
            (ROrig := KeyedBytesListRel desc) (t := absTyOfLower enums (bytesListLowerTy desc)) hneDB
            (fun e h' => KeyedBytesListRel.mono e h')
            (fun hA wA hsA hblA => liftKeyedBytesListRel_se (closed := closed) hBytesAny hneDig hDigCtor
              hneBP hBPCtor hneBL hBLNil hBLCons hsA hblA)
            s6 h6Opt
        have e57 : Heap.Extends h5 h7 := e56.trans e67
        have e47 : Heap.Extends h4 h7 := e45.trans e57
        have e37 : Heap.Extends h3 h7 := e34.trans e47
        have e27 : Heap.Extends h2 h7 := e23.trans e37
        have e17 : Heap.Extends h1 h7 := e12.trans e27
        have hTyFlds : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc enums closed hOpt)
            (absTyOfLowerList enums cP.fields)
            [w0Opt, w1Opt, w2Opt, w3Opt, w4Opt, w5Opt, w6Opt] := by
          rw [hcfP]
          simp only [absTyOfLowerList, absTyOfLower_boxed_se, bytesLowerTy,
            absTyOfLower_named_of_any_se hBytesAny]
          exact .cons t0 <| .cons t1 <| .cons t2 <| .cons t3 <| .cons t4 <| .cons t5 <| .cons t6 .nil
        exact ⟨h7,
          .construct (dataQName desc.params.dataId) desc.params.mkCtor
            [w0Orig, w1Orig, w2Orig, w3Orig, w4Orig, w5Orig, w6Orig],
          e01.trans e17,
          ⟨w0Orig, w1Orig, w2Orig, w3Orig, w4Orig, w5Orig, w6Orig, rfl,
            BoxedValRel.mono e17 h0Orig (fun e h' => DataByteListRel.mono e h'),
            BoxedValRel.mono e27 h1Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e37 h2Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e47 h3Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e57 h4Orig (fun e h' => KeyedBytesListRel.mono e h'),
            BoxedValRel.mono e67 h5Orig (fun e h' => KeyedTagsListRel.mono e h'),
            h6Orig⟩,
          .construct (qualified_dataName_ne_of_ne_se hneP)
            (qualified_dataName_ne_byteStream_se desc.params.dataId)
            (.cons (r0.mono (Heap.Extends.refl _) e17) <|
             .cons (r1.mono (Heap.Extends.refl _) e27) <|
             .cons (r2.mono (Heap.Extends.refl _) e37) <|
             .cons (r3.mono (Heap.Extends.refl _) e47) <|
             .cons (r4.mono (Heap.Extends.refl _) e57) <|
             .cons (r5.mono (Heap.Extends.refl _) e67) <|
             .cons r6 .nil),
          .enum hneP hedP hcP hTyFlds, s7⟩)
      hshEmpty hStream
  exact ⟨hOrig, vpOrig, hPRel, hSRel, hTy, hsh⟩

end ParamsStreamLift

/-! ## Section 7: Concrete `virtualOrigWorld`, World Transports, & Stage-A Bridge Assembly -/

section VirtualOrigWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- Specification for the single Stage-A `blake3.hash_words` (`f13`) binding in `virtualOrigWorld`:
`(fnName, argNm, dOut)`. -/
structure F13StageASpec where
  fnName : String
  argNm : String
  dOut : WitnessIO.DigestWordsDesc
  deriving BEq, DecidableEq, Repr

/-- Proof-only virtual body for `f13` (`blake3.hash_words`) taking `DataByteList` via
`Prog::_virtual_toStream64_<D>` (identical to `blake3_hash_words_certified_bigBoundSoundRelativeBelow_world`
with `StreamInBridge.ofToStream64`). -/
def virtualF13Body (F : Type) [Field F] (d : DataByteListDesc) (spec : F13StageASpec) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "_b3_ws")
    (.call "Blake3::pack_digest" (some [])
      [.call "Blake3::hash" (some [])
        [.call (qualified (virtualToStream64Name d)) (some []) [.var spec.argNm]]])
    (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))

/-- Decidable predicate identifying the `"Prog::*"` symbols overridden by `virtualOrigWorld`:
`Prog::_virtual_toStream64_<D>`, optional `Prog::<f13>`, and all unbound functions of `lpOrig`. -/
def isExcludedVirtualProgName (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec) (nm : String) : Bool :=
  (nm == qualified (virtualToStream64Name d)) ||
  (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) ||
  lpOrig.program.functions.any (fun f => !boundNames.contains f.name && (nm == qualified f.name))

/-- Proof-only virtual original-`DataByteList` execution world layered over
`wOpt := unfusedWorldExcept skip sPruned.world lpRun.program.functions`:
- binds `Prog::_virtual_toStream64_<D>` to the 64-byte unrolled `peelStep 64` body,
- binds `Prog::<f13>` (when present) to `virtualF13Body`,
- binds every unbound `f ∈ lpOrig.program.functions` to its original un-rewritten `qualifyExprF F f.body`,
- falls through verbatim to `wOpt.prepare` on ALL non-`Prog` library functions, ALL 21 non-`f13`
  bound functions, and ALL `_ixvm_*` linker helpers in `lpRun.program.functions`! -/
def virtualOrigWorld (wOpt : World F) (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec) : World F where
  prepare nm args :=
    if nm == qualified (virtualToStream64Name d) then
      match args with
      | [v] => .ok ([], [("xs", v)], virtualToStream64Body d)
      | _ => .error (.unboundVariable nm)
    else if (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) then
      match f13Spec?, args with
      | some spec, [v] => .ok ([], [(spec.argNm, v)], virtualF13Body F d spec)
      | _, _ => .error (.unboundVariable nm)
    else
      match lpOrig.program.functions.find?
          (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
      | some f =>
        if args.length == f.params.length then
          .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
        else .error (.unboundVariable nm)
      | none => wOpt.prepare nm args
  typed := wOpt.typed
  constant := wOpt.constant
  constDepth := wOpt.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_virtualOrigWorld (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec) :
    InlineFuseProof.SameAuxWorld (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?) wOpt :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_toStream64 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (v : SourceValue F) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare
      (qualified (virtualToStream64Name d)) [v] =
    .ok ([], [("xs", v)], virtualToStream64Body d) := by
  simp [virtualOrigWorld]

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) (v : SourceValue F) :
    (virtualOrigWorld wOpt lpOrig d boundNames (some spec)).prepare
      (qualified spec.fnName) [v] =
    .ok ([], [(spec.argNm, v)], virtualF13Body F d spec) := by
  have hneQ : qualified spec.fnName ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hneTS (String.ext h1)
  simp [virtualOrigWorld, hneQ]

omit [DecidableEq F] in
theorem virtualOrigWorld_hasFn_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) :
    WorldHasFn (virtualOrigWorld wOpt lpOrig d boundNames (some spec))
      (qualified spec.fnName) [spec.argNm] (virtualF13Body F d spec) := by
  have hneQ : qualified spec.fnName ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hneTS (String.ext h1)
  intro args types locals expr hprep
  simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneQ, beq_self_eq_true, ↓reduceIte] at hprep
  cases args with
  | nil => cases hprep
  | cons v rest =>
    cases rest with
    | cons _ _ => cases hprep
    | nil =>
      injection hprep with hEq
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_other (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hNotExcl : isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm = false)
    (args : List (SourceValue F)) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare nm args =
    wOpt.prepare nm args := by
  unfold isExcludedVirtualProgName at hNotExcl
  simp only [Bool.or_eq_false_iff] at hNotExcl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hNotExcl
  have hfind : lpOrig.program.functions.find?
      (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = none := by
    cases hf : lpOrig.program.functions.find?
        (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
    | none => rfl
    | some f =>
      have hfs := List.find?_some hf
      have hany : lpOrig.program.functions.any
          (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = true :=
        List.any_eq_true.mpr ⟨f, List.mem_of_find?_eq_some hf, hfs⟩
      rw [hany] at h3; cases h3
  simp only [virtualOrigWorld, h1, h2, hfind, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem isExcludedVirtualProgName_nonProg (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hnp : InlineFuseProof.isProgQName nm = false) :
    isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm = false := by
  have hneQ : ∀ s : String, (nm == qualified s) = false := by
    intro s
    refine beq_eq_false_iff_ne.mpr fun heq => ?_
    subst heq
    rw [InlineFuseProof.isProgQName_qualified] at hnp
    cases hnp
  unfold isExcludedVirtualProgName
  have h1 : (nm == qualified (virtualToStream64Name d)) = false := hneQ _
  have h2 : (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) = false := by
    cases f13Spec? with | none => rfl | some spec => exact hneQ spec.fnName
  have h3 : lpOrig.program.functions.any
      (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = false := by
    cases ha : lpOrig.program.functions.any
        (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
    | false => rfl
    | true =>
      obtain ⟨f, _, hcond⟩ := List.any_eq_true.mp ha
      simp only [hneQ f.name, Bool.and_false] at hcond
      cases hcond
  simp only [h1, h2, h3, Bool.or_false]

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_nonProg (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    {nm : String} (hnp : InlineFuseProof.isProgQName nm = false)
    (args : List (SourceValue F)) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare nm args =
    wOpt.prepare nm args :=
  virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec?
    (isExcludedVirtualProgName_nonProg lpOrig d boundNames f13Spec? hnp) args

omit [Field F] [DecidableEq F] in
private theorem find?_unbound_eq_some_se {fns : List Fn} {boundNames : List String} {f : Fn}
    (hnd : (fns.map (·.name)).Nodup) (hf : f ∈ fns) (hUnb : f.name ∉ boundNames) :
    fns.find? (fun g => !boundNames.contains g.name && (qualified f.name == qualified g.name)) =
    some f := by
  induction fns with
  | nil => cases hf
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | hrest
    · have hnot : boundNames.contains f.name = false := by
        cases hc : boundNames.contains f.name with
        | false => rfl
        | true => exact False.elim (hUnb (List.contains_iff_mem.mp hc))
      simp only [hnot, Bool.not_false, beq_self_eq_true, Bool.and_self]
    · have hneG : f.name ≠ g.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨f, hrest, rfl⟩)
      have hneQG : qualified f.name ≠ qualified g.name := by
        intro h
        have h1 := congrArg (fun s => s.toList.drop 6) h
        simp [qualified, moduleName, String.toList_append] at h1
        exact hneG (String.ext h1)
      simp only [beq_eq_false_iff_ne.mpr hneQG, Bool.and_false]
      exact ih hnd.2 hrest

omit [Field F] [DecidableEq F] in
private theorem match_f13_ne_unbound_se {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {f : Fn} (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    (hUnb : f.name ∉ boundNames) :
    (match f13Spec? with
      | some spec => qualified f.name == qualified spec.fnName
      | none => false) = false := by
  cases f13Spec? with
  | none => rfl
  | some spec =>
    refine beq_eq_false_iff_ne.mpr fun h => ?_
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)

omit [DecidableEq F] in
theorem virtualOrigWorld_prepare_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames)
    {args : List (SourceValue F)} (hlen : args.length = f.params.length) :
    (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?).prepare (qualified f.name) args =
    .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
  have hneTS : qualified f.name ≠ qualified (virtualToStream64Name d) := by
    intro h
    have h1 := congrArg (fun s => s.toList.drop 6) h
    simp [qualified, moduleName, String.toList_append] at h1
    exact hNoTS f hf (String.ext h1)
  have hfind := find?_unbound_eq_some_se hNdOrig hf hUnb
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS, hfind, hlen,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  | some spec =>
    have hneF13 : qualified f.name ≠ qualified spec.fnName := by
      intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)
    simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS,
      beq_eq_false_iff_ne.mpr hneF13, hfind, hlen,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem virtualOrigWorld_hasFn_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames) :
    WorldHasFn (virtualOrigWorld wOpt lpOrig d boundNames f13Spec?)
      (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) := by
  intro args types locals expr hprep
  by_cases hlen : args.length = f.params.length
  · rw [virtualOrigWorld_prepare_unbound wOpt lpOrig d boundNames f13Spec?
      hNdOrig hNoTS hF13InBound hf hUnb hlen] at hprep
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    exact ⟨rfl, by simp [hlen], rfl, rfl⟩
  · have hneTS : qualified f.name ≠ qualified (virtualToStream64Name d) := by
      intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hNoTS f hf (String.ext h1)
    have hfind := find?_unbound_eq_some_se hNdOrig hf hUnb
    cases f13Spec? with
    | none =>
      simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS, hfind,
        beq_eq_false_iff_ne.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hprep
      cases hprep
    | some spec =>
      have hneF13 : qualified f.name ≠ qualified spec.fnName := by
        intro h
        have h1 := congrArg (fun s => s.toList.drop 6) h
        simp [qualified, moduleName, String.toList_append] at h1
        exact hUnb ((String.ext h1) ▸ hF13InBound spec rfl)
      simp only [virtualOrigWorld, beq_eq_false_iff_ne.mpr hneTS,
        beq_eq_false_iff_ne.mpr hneF13, hfind,
        beq_eq_false_iff_ne.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hprep
      cases hprep

/-! ### 7.1 Call-Closed `Prog` Subworld Checker (`checkProgSubClosed`) & Exact Transport -/

mutual

/-- Decidable check that every `.call nm targs xs` in `e` either calls a non-`"Prog::"` function
(possibly polymorphic) OR calls a monomorphic (`none` or `some []`) `"Prog::"` symbol in
`subNames`. -/
def exprCallsInSub {α : Type} (subNames : List String) : Aiur.Generic.Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsInSub subNames xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => exprCallsInSub subNames v
  | .letValue _ v b => exprCallsInSub subNames v && exprCallsInSub subNames b
  | .binary _ l r => exprCallsInSub subNames l && exprCallsInSub subNames r
  | .call nm targs xs =>
      (!InlineFuseProof.isProgQName nm ||
        ((targs == none || targs == some []) && subNames.contains nm)) &&
      exprListCallsInSub subNames xs
  | .matchValue s arms => exprCallsInSub subNames s && exprArmsCallsInSub subNames arms

def exprListCallsInSub {α : Type} (subNames : List String) : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => exprCallsInSub subNames x && exprListCallsInSub subNames xs

def exprArmsCallsInSub {α : Type} (subNames : List String) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (_, b) :: rest => exprCallsInSub subNames b && exprArmsCallsInSub subNames rest

end

end VirtualOrigWorld

section SubworldPureHelpers

variable {F : Type}

mutual

private theorem exprCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (e : Aiur.Generic.Expr α), exprCallsInSub subNames (e.map f) = exprCallsInSub subNames e
  | .literal _ | .var _ | .global _ _ => by simp [Aiur.Generic.Expr.map, exprCallsInSub]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map subNames f xs]
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f v]
  | .letValue _ v b => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f v,
      exprCallsInSub_map subNames f b]
  | .binary _ l r => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f l,
      exprCallsInSub_map subNames f r]
  | .call _ _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map subNames f xs]
  | .matchValue s arms => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map subNames f s,
      exprArmsCallsInSub_map subNames f arms]

private theorem exprListCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (xs : List (Aiur.Generic.Expr α)),
      exprListCallsInSub subNames (xs.map (Aiur.Generic.Expr.map f)) =
      exprListCallsInSub subNames xs
  | [] => rfl
  | x :: xs => by
    simp [exprListCallsInSub, exprCallsInSub_map subNames f x, exprListCallsInSub_map subNames f xs]

private theorem exprArmsCallsInSub_map {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      exprArmsCallsInSub subNames (arms.map fun (p, b) => (p.map f, b.map f)) =
      exprArmsCallsInSub subNames arms
  | [] => rfl
  | (_, b) :: rest => by
    simp [exprArmsCallsInSub, exprCallsInSub_map subNames f b,
      exprArmsCallsInSub_map subNames f rest]

end

/-- Predicate for the shared call-closed subworld agreed between `wOpt` and `virtualOrigWorld`:
every non-`"Prog::"` library symbol, plus every `"Prog::"` symbol in `subNames`. -/
def subworldPred (subNames : List String) (nm : String) : Prop :=
  InlineFuseProof.isProgQName nm = false ∨ subNames.contains nm = true

mutual

private theorem exprCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      ExprPredClosed (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsInSub_to_exprPredClosed h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprPredClosed (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprCallsInSub_to_exprPredClosed h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprCallsInSub_to_exprPredClosed h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprPredClosed h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprArmsCallsInSub_to_exprPredClosed h.2⟩

private theorem exprListCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      ExprPredClosedList (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprListCallsInSub_to_exprPredClosed h.2⟩

private theorem exprArmsCallsInSub_to_exprPredClosed {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      ExprPredClosedArms (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed h.1, exprArmsCallsInSub_to_exprPredClosed h.2⟩

end

mutual

private theorem exprCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      InlineFuseDriverBridge.exprCallsSatisfy (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsInSub_to_exprCallsSatisfy h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprCallsSatisfy (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprCallsInSub_to_exprCallsSatisfy h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprCallsInSub_to_exprCallsSatisfy h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprCallsSatisfy h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprArmsCallsInSub_to_exprCallsSatisfy h.2⟩

private theorem exprListCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      InlineFuseDriverBridge.exprListCallsSatisfy (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprListCallsInSub_to_exprCallsSatisfy h.2⟩

private theorem exprArmsCallsInSub_to_exprCallsSatisfy {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      InlineFuseDriverBridge.exprArmsCallsSatisfy (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy h.1, exprArmsCallsInSub_to_exprCallsSatisfy h.2⟩

end

mutual

private theorem exprCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e → ExprPredClosed Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h =>
    exprListCallsSatisfy_to_exprPredClosed himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_to_exprPredClosed himp (e := v) h
  | .letValue _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .binary _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .call _ _ _, h =>
    ⟨himp _ h.1, exprListCallsSatisfy_to_exprPredClosed himp h.2⟩
  | .matchValue _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprArmsCallsSatisfy_to_exprPredClosed himp h.2⟩

private theorem exprListCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs → ExprPredClosedList Q types xs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprListCallsSatisfy_to_exprPredClosed himp h.2⟩

private theorem exprArmsCallsSatisfy_to_exprPredClosed {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms → ExprPredClosedArms Q types arms
  | [], _ => trivial
  | (_, _) :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed himp h.1, exprArmsCallsSatisfy_to_exprPredClosed himp h.2⟩

end

mutual

private theorem exprCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e →
      InlineFuseDriverBridge.exprCallsSatisfy Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsSatisfy_mono himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_mono himp (e := v) h
  | .letValue _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .binary _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .call _ _ _, h => ⟨himp _ h.1, exprListCallsSatisfy_mono himp h.2⟩
  | .matchValue _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩

private theorem exprListCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs →
      InlineFuseDriverBridge.exprListCallsSatisfy Q types xs
  | [], _ => trivial
  | _ :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprListCallsSatisfy_mono himp h.2⟩

private theorem exprArmsCallsSatisfy_mono {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms →
      InlineFuseDriverBridge.exprArmsCallsSatisfy Q types arms
  | [], _ => trivial
  | (_, _) :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩

end

end SubworldPureHelpers

section VirtualOrigWorld2

variable {F : Type} [Field F] [DecidableEq F]

/-- Decidable checker that `subNames` is a call-closed set of non-excluded `"Prog::*"` functions
in `fnsRun` (covering all 21 non-`f13` bound functions plus any `_ixvm_*` helpers they invoke). -/
def checkProgSubClosed (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) (subNames : List String) : Bool :=
  subNames.all (fun nm => !isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm) &&
  fnsRun.all fun f =>
    !subNames.contains (qualified f.name) || exprCallsInSub subNames (qualifyExpr f.body)

/-- Collect all `"Prog::*"` functions in `fnsRun` reachable from `seeds` (bounded BFS). -/
def collectProgSubNames (fnsRun : List Fn) (seeds : List String) (fuel : Nat := 512) :
    List String :=
  go fuel seeds []
where
  collectExpr : Expr → List String
    | .literal _ | .var _ | .global _ _ => []
    | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
    | .record _ xs | .update _ xs | .builtin _ xs => collectList xs
    | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
    | .store v | .load v | .hint _ v _ | .neg v | .control _ v => collectExpr v
    | .letValue _ v b | .binary _ v b => collectExpr v ++ collectExpr b
    | .call nm _ xs =>
      let q := qualifyName nm
      (if InlineFuseProof.isProgQName q then [q] else []) ++ collectList xs
    | .matchValue s arms => collectExpr s ++ collectArms arms
  collectList : List Expr → List String
    | [] => []
    | x :: xs => collectExpr x ++ collectList xs
  collectArms : List (Pat × Expr) → List String
    | [] => []
    | (_, b) :: rest => collectExpr b ++ collectArms rest
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, nm :: rest, seen =>
      if seen.contains nm then go fuel rest seen
      else
        let seen' := nm :: seen
        let nexts := match fnsRun.find? (fun f => qualified f.name == nm) with
          | some f => collectExpr f.body
          | none => []
        go fuel (nexts ++ rest) seen'

omit [Field F] in
/-- Helper: `stripProgAndSkipWorld` prepared bodies satisfy `exprCallsSatisfy (isProgQName = false)`. -/
private theorem stripProgAndSkipWorld_body_noProgCalls_se {skip : List String} {s : Generic.Source F}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
      .ok (ts, locs, body)) :
    InlineFuseDriverBridge.exprCallsSatisfy (fun x => InlineFuseProof.isProgQName x = false) ts body := by
  simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
    cases hlm : Aiur.lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok c =>
      rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
  | some key =>
    rw [hof] at hprep; dsimp only at hprep
    cases hpf : InlineFuseProof.isProgQName key.name with
    | true => simp only [hpf, Bool.true_or, ↓reduceIte] at hprep; cases hprep
    | false =>
      cases hsf0 : skip.contains key.name with
      | true => simp only [hsf0, Bool.or_true, ↓reduceIte] at hprep; cases hprep
      | false =>
        simp only [hpf, hsf0, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        simp only [Source.world, sourceWorld] at hprep
        cases hsf : s.program.sourceFunction? m with
        | none =>
          rw [hsf] at hprep
          simp only [bind, Except.bind, pure, Except.pure] at hprep
          cases hlm : Aiur.lookupMap s.tables m a with
          | error _ => rw [hlm] at hprep; cases hprep
          | ok c =>
            rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
        | some sf =>
          rw [hsf] at hprep
          simp only [SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ :=
              InlineFuseDriverBridge.sourceFunction?_eq_some hsf
            rw [hof] at hof'; cases hof'; subst hsfEq
            have hmem := List.mem_of_find?_eq_some hfn
            have hname : sfn.name = key.name := by simpa using List.find?_some hfn
            have hall := List.all_eq_true.mp hlib sfn hmem
            rw [hname, hpf, hsf0] at hall
            simp only [Bool.false_or] at hall
            exact InlineFuseDriverBridge.exprCallsSatisfy_of_bool
              (fun _ cts hcb => by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
                exact InlineFuseDriverBridge.isProgQName_instanceName_false tenv cts hcb.1)
              hall
          · cases hprep

/-- Exact-depth equality transport (`virtualOrigWorld` → `wOpt`) on the shared call-closed subworld
`subworldPred subNames` (all non-`Prog` library functions AND all 21 non-`f13` bound functions +
their `_ixvm_*` helpers). -/
theorem evalFnN_virtualOrigWorld_to_wOpt {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hPred : subworldPred subNames nm)
    (ev : EvalFnN (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) depth nm args h r h') :
    EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h' := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  simp only [checkProgSubClosed, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorld_prepare_nonProg wOpt lpOrig d boundNames f13Spec? hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec? hne a
  refine InlineFuseDriverBridge.evalFnN_transfer_closed (P := subworldPred subNames)
    (sameAuxWorld_virtualOrigWorld wOpt lpOrig d boundNames f13Spec?)
    (fun m a res hm hp => by rwa [hPrepEq m a hm] at hp)
    (fun m a ts locs body hm hp => ?_) hPred ev
  rw [hPrepEq m a hm] at hp
  cases hnp : InlineFuseProof.isProgQName m with
  | false =>
    dsimp only [wOpt] at hp
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp a] at hp
    exact exprCallsSatisfy_mono (fun x hx => Or.inl hx)
      (stripProgAndSkipWorld_body_noProgCalls_se hlib hp)
  | true =>
    have hsub : subNames.contains m = true := by
      rcases hm with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hp
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hp
    cases hf : fnsRun.find? (fun f => qualified f.name == m) with
    | some f =>
      rw [hf] at hp; dsimp only at hp
      split at hp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = m := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map] using hSubF
        exact exprCallsInSub_to_exprCallsSatisfy hMap
      · cases hp
    | none =>
      rw [hf] at hp
      have hbad : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
          .error (.unboundVariable m) := by
        have hnd : m.toList.head? ≠ some '$' := by
          intro hhd
          unfold InlineFuseProof.isProgQName at hnp
          cases hl : m.toList with
          | nil => rw [hl] at hhd; cases hhd
          | cons c cs =>
            rw [hl] at hhd hnp
            simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            simp [List.take] at hnp
        have hof : (Instance.ofSymbol m).toOption = some ⟨m, []⟩ := by
          cases hl : m.toList with
          | nil => simp [Instance.ofSymbol, hl, Except.toOption]
          | cons c cs =>
            rw [hl] at hnd
            have hc : c ≠ '$' := by simpa using hnd
            simp [Instance.ofSymbol, hl, hc, Except.toOption]
        simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp]
      rw [hbad] at hp; cases hp

/-- Exact-depth transport of non-`"Prog::"` calls from `virtualOrigWorld` all the way back to
`s.world`. -/
theorem evalFnN_virtualOrigWorld_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFnN (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) depth nm args h r h') :
    EvalFnN s.world depth nm args h r h' :=
  InlineFuseDriverBridge.evalFnN_unfusedWorldExcept_to_source hlib fnsRun hnp
    (evalFnN_virtualOrigWorld_to_wOpt hlib hSubClosed (Or.inl hnp) ev)

theorem evalFn_virtualOrigWorld_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFn (virtualOrigWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec?) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  obtain ⟨k, evN⟩ := EvalFnN.ofEvalFn ev
  exact (evalFnN_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp evN).toEvalFn

/-! ### 7.2 `BigLoweredWorld`, `Blake3LibraryWorld`, `Blake3Contracts`, & `U8FromFieldSpec` on `virtualOrigWorld` -/

/-- Discharge `BigLoweredWorld` for `virtualOrigWorld` directly from computable checks on `s`
and `lpOrig`! -/
theorem bigLoweredWorld_virtualOrigWorld (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Fn}
    {d : DataByteListDesc} {f13Spec? : Option F13StageASpec} {subNames : List String}
    (htier : InlineFuseDriverBridge.checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundFids.map funName)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d (boundFids.map funName) f13Spec? subNames = true) :
    BigLoweredWorld P cert sched lpOrig plan
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?)
      boundFids := by
  have htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    apply InlineFuseDriverBridge.byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact TypedGadgets.byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply InlineFuseDriverBridge.u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact Gadgets.U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply InlineFuseDriverBridge.u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2
  · intro hne
    apply BigNatChainBridge.kernelPrimContracts_transfer htr
    exact KernelPrimSpec.KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hUnb
    have hNotIn : g.name ∉ boundFids.map funName := by
      intro hm
      obtain ⟨fid, hfid, heq⟩ := List.mem_map.mp hm
      exact (hUnb fid hfid).1 heq.symm
    exact virtualOrigWorld_hasFn_unbound _ lpOrig d (boundFids.map funName) f13Spec?
      hNdOrig hNoTS hF13InBound hg hNotIn

/-- Transfer `Blake3LibraryWorld` across any world `w2` that shares auxiliary fields with `w1`
and transfers all non-`"Prog::"` `prepare` and `EvalFn` calls back to `w1`. -/
theorem blake3LibraryWorld_transfer {w1 w2 : World F}
    (haux : InlineFuseProof.SameAuxWorld w2 w1)
    (hprep : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      w2.prepare nm args = .ok res → w1.prepare nm args = .ok res)
    (htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (hlib : Blake3Spec.Blake3LibraryWorld w1) :
    Blake3Spec.Blake3LibraryWorld w2 := by
  have hfn : ∀ {nm ps body}, InlineFuseProof.isProgQName nm = false →
      WorldHasFn w1 nm ps body → WorldHasFn w2 nm ps body :=
    fun hnp hw args ts locs e hp => hw args ts locs e (hprep _ _ _ hnp hp)
  exact
    { maps :=
        { from_field := fun v h r h' ev => hlib.maps.from_field v h r h' (htr _ _ _ _ _ (by decide) ev)
          range_pair := fun v1 v2 h r h' ev => hlib.maps.range_pair v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor := fun v1 v2 h r h' ev => hlib.maps.raw_xor v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split4 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split4 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split7 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split7 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev) }
      constDepth_pos := haux.constDepth_eq ▸ hlib.constDepth_pos
      const_bytes := fun n hn => by rw [haux.constant_eq]; exact hlib.const_bytes n hn
      const_u32_zero := by rw [haux.constant_eq]; exact hlib.const_u32_zero
      u8_to_field := hfn (by decide) hlib.u8_to_field
      u8_from_fields := hfn (by decide) hlib.u8_from_fields
      u8_xor := hfn (by decide) hlib.u8_xor
      u8_xor_split4 := hfn (by decide) hlib.u8_xor_split4
      u8_xor_split7 := hfn (by decide) hlib.u8_xor_split7
      u8_xor_check_right := hfn (by decide) hlib.u8_xor_check_right
      u8_xor_split4_check_right := hfn (by decide) hlib.u8_xor_split4_check_right
      u8_xor_split7_check_right := hfn (by decide) hlib.u8_xor_split7_check_right
      u8_join4 := hfn (by decide) hlib.u8_join4
      u8_join7 := hfn (by decide) hlib.u8_join7
      u32_from_bytes := hfn (by decide) hlib.u32_from_bytes
      u32_to_bytes := hfn (by decide) hlib.u32_to_bytes
      u32_compact_field := hfn (by decide) hlib.u32_compact_field
      u32_compact := hfn (by decide) hlib.u32_compact
      u32_from_fields := hfn (by decide) hlib.u32_from_fields
      u32_add := hfn (by decide) hlib.u32_add
      u32_add3 := hfn (by decide) hlib.u32_add3
      u32_xor := hfn (by decide) hlib.u32_xor
      u32_rotr8 := hfn (by decide) hlib.u32_rotr8
      u32_rotr16 := hfn (by decide) hlib.u32_rotr16
      u32_xor_rotr7 := hfn (by decide) hlib.u32_xor_rotr7
      u32_xor_rotr12 := hfn (by decide) hlib.u32_xor_rotr12
      u32_add3_xor_rotr16 := hfn (by decide) hlib.u32_add3_xor_rotr16
      u32_add3_xor_rotr8 := hfn (by decide) hlib.u32_add3_xor_rotr8
      u32_add_xor_rotr12 := hfn (by decide) hlib.u32_add_xor_rotr12
      u32_add_xor_rotr7 := hfn (by decide) hlib.u32_add_xor_rotr7
      u64_is_zero := hfn (by decide) hlib.u64_is_zero
      u64_wrapping_succ := hfn (by decide) hlib.u64_wrapping_succ
      fields_is_zero := hfn (by decide) hlib.fields_is_zero
      blake3_iv := hfn (by decide) hlib.blake3_iv
      blake3_g_function := hfn (by decide) hlib.blake3_g_function
      blake3_compress_inner_j := hfn (by decide) hlib.blake3_compress_inner_j
      blake3_permute_state := hfn (by decide) hlib.blake3_permute_state
      blake3_compress_init := hfn (by decide) hlib.blake3_compress_init
      blake3_compress := hfn (by decide) hlib.blake3_compress
      blake3_take_block := hfn (by decide) hlib.blake3_take_block
      blake3_bytes_to_block := hfn (by decide) hlib.blake3_bytes_to_block
      blake3_pad_block := hfn (by decide) hlib.blake3_pad_block
      blake3_finish := hfn (by decide) hlib.blake3_finish
      blake3_compress_chunks := hfn (by decide) hlib.blake3_compress_chunks
      blake3_hash_blocks := hfn (by decide) hlib.blake3_hash_blocks
      blake3_next_layer := hfn (by decide) hlib.blake3_next_layer
      blake3_compress_layer := hfn (by decide) hlib.blake3_compress_layer
      blake3_hash := hfn (by decide) hlib.blake3_hash
      blake3_digest_bytes := hfn (by decide) hlib.blake3_digest_bytes
      blake3_address_to_fields := hfn (by decide) hlib.blake3_address_to_fields
      blake3_address_from_fields := hfn (by decide) hlib.blake3_address_from_fields
      blake3_verify_bytes_against := hfn (by decide) hlib.blake3_verify_bytes_against
      blake3_bytes_to_addr := hfn (by decide) hlib.blake3_bytes_to_addr
      blake3_pack_word := hfn (by decide) hlib.blake3_pack_word
      blake3_pack_digest := hfn (by decide) hlib.blake3_pack_digest }

theorem blake3LibraryWorld_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    Blake3Spec.Blake3LibraryWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) :=
  blake3LibraryWorld_transfer
    (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)
    (fun _ _ _ hnp hp => unfusedWorldExcept_prepare_nonProg_sub hnp hp)
    (fun _ _ _ _ _ hnp ev => InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev)
    hb3

theorem blake3LibraryWorld_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    Blake3Spec.Blake3LibraryWorld
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) :=
  blake3LibraryWorld_transfer
    ((sameAuxWorld_virtualOrigWorld _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun))
    (fun _ _ _ hnp hp => by
      rw [virtualOrigWorld_prepare_nonProg _ lpOrig d boundNames f13Spec? hnp] at hp
      exact unfusedWorldExcept_prepare_nonProg_sub hnp hp)
    (fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorld_nonProg_to_source hlib hSubClosed hnp ev)
    hb3

theorem u8FromFieldSpec_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hSkipU8 : skip.contains "UInt8::from_field" = false)
    (hU8Map : checkU8FromFieldMap s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    U8FromFieldSpec
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) := by
  refine U8FromFieldSpec.of_prepare_and_lib (u8FromFieldSpec_of_check hU8Map hb3) (fun b => ?_)
    (blake3LibraryWorld_virtualOrigWorld hlib hSubClosed hb3)
  rw [virtualOrigWorld_prepare_nonProg _ lpOrig d boundNames f13Spec? (by decide),
      ← InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fnsRun (by decide),
      InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
        skip s.world (by decide) hSkipU8]

/-! ### 7.3 `WorldRelAgreeOn wOpt virtualOrigWorld` & `StreamWorldBridgeN` Assembly -/

omit [Field F] [DecidableEq F] in
private theorem wellFormed_eq_of_heapValRel_se {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} :
    ∀ {v1 v2 : SourceValue F}, HeapValRel h1 h2 v1 v2 →
      Generic.wellFormed enums v1 = Generic.wellFormed enums v2
  | _, _, .field _ => rfl
  | _, _, .ptr _ _ _ _ _ => by simp [Generic.wellFormed]
  | _, _, .tuple items => by
    simp only [Generic.wellFormed]
    have go : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b → Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    exact go items (fun _ _ _ h => wellFormed_eq_of_heapValRel_se h)
  | _, _, .construct items => by
    simp only [Generic.wellFormed]
    have hty : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys → xs.map Value.type = ys.map Value.type := by
      intro xs ys hfl
      induction hfl with
      | nil => rfl
      | cons hd _ ihr => simp [hd.type_eq, ihr]
    have hwf : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b → Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    cases enums _ >>= fun d => d.constructors.find? _ with
    | none => rfl
    | some ctor =>
      rw [hty items, hwf items (fun _ _ _ h => wellFormed_eq_of_heapValRel_se h)]
termination_by v1 _ _ => sizeOf v1
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem pointerFree_of_toConstant?_some_se :
    ∀ {v : SourceValue F} {c : Constant F}, v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)} {ds : List (Constant F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ys.mapM Value.toConstant? = some ds →
          (ys.map Value.pointerFree).all id = true := by
        intro ys ds ih hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_se hd) hmapM
  | .construct _ _ xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)} {ds : List (Constant F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ys.mapM Value.toConstant? = some ds →
          (ys.map Value.pointerFree).all id = true := by
        intro ys ds ih hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_se hd) hmapM
termination_by v _ _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem envRel_zip_se {h1 h2 : Heap F} :
    ∀ {ps : List String} {xs ys : List (SourceValue F)},
      List.Forall₂ (HeapValRel h1 h2) xs ys →
      EnvRel h1 h2 (ps.zip xs) (ps.zip ys)
  | [], _, _, _ => .nil
  | _ :: _, [], [], .nil => .nil
  | _ :: _ps, _ :: _, _ :: _, .cons hd tl => .cons ⟨rfl, hd⟩ (envRel_zip_se tl)

omit [Field F] [DecidableEq F] in
private theorem map_type_eq_of_heapValRel_list_se {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    xs.map Value.type = ys.map Value.type := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [hd.type_eq, ih]

omit [Field F] [DecidableEq F] in
private theorem map_wellFormed_eq_of_heapValRel_list_se {h1 h2 : Heap F}
    (enum? : String → Option Aiur.EnumDecl)
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    (xs.map (Generic.wellFormed enum?)).all id =
    (ys.map (Generic.wellFormed enum?)).all id := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    rw [wellFormed_eq_of_heapValRel_se hd, ih]

omit [Field F] [DecidableEq F] in
private theorem eq_of_heapValRel_list_pointerFree_se {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys)
    (hpf : (xs.map Value.pointerFree).all id = true) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hpf
    rw [hd.eq_of_pointerFree hpf.1, ih hpf.2]

/-- Construct `WorldRelAgreeOn wOpt virtualOrigWorld (subworldPred subNames)` from
`checkLibNoProgCallsExcept` and `checkProgSubClosed`. -/
theorem worldRelAgreeOn_wOpt_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames = true) :
    WorldRelAgreeOn
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?)
      (subworldPred subNames) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  simp only [checkProgSubClosed, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorld_prepare_nonProg wOpt lpOrig d boundNames f13Spec? hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorld_prepare_other wOpt lpOrig d boundNames f13Spec? hne a
  refine ⟨fun _ _ h => h, fun _ _ _ h => h, Nat.le_refl _, ?_⟩
  intro nm h1 h2 args1 args2 types locals1 body hPred hArgs hprep1
  rw [hPrepEq nm args2 hPred]
  cases hnp : InlineFuseProof.isProgQName nm with
  | false =>
    dsimp only [wOpt] at hprep1 ⊢
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args1] at hprep1
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args2]
    have hClosed : ExprPredClosed (subworldPred subNames) types body :=
      exprCallsSatisfy_to_exprPredClosed (fun x hx => Or.inl hx)
        (stripProgAndSkipWorld_body_noProgCalls_se hlib hprep1)
    refine ⟨hClosed, ?_⟩
    simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep1 ⊢
    have hSrcRel : ∀ {hprepS : s.world.prepare nm args1 = .ok (types, locals1, body)},
        ∃ locals2, EnvRel h1 h2 locals1 locals2 ∧
          s.world.prepare nm args2 = .ok (types, locals2, body) := by
      intro hprepS
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS ⊢
        split at hprepS
        · next hcond =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          have hTypesEq : args1.map Value.type = args2.map Value.type :=
            map_type_eq_of_heapValRel_list_se hArgs
          have hWfEq : (args1.map (Generic.wellFormed s.program.enum?)).all id =
              (args2.map (Generic.wellFormed s.program.enum?)).all id :=
            map_wellFormed_eq_of_heapValRel_list_se s.program.enum? hArgs
          have hcond2 : sfn.params.map Prod.snd = args2.map Value.type ∧
              (args2.map (Generic.wellFormed s.program.enum?)).all id = true :=
            ⟨hcond.1.trans hTypesEq, hWfEq ▸ hcond.2⟩
          simp only [hcond2]
          exact ⟨(sfn.params.map Prod.fst).zip args2, envRel_zip_se hArgs, rfl⟩
        · cases hprepS
      | none =>
        simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS ⊢
        cases hlm : Aiur.lookupMap s.tables nm args1 with
        | error _ => rw [hlm] at hprepS; cases hprepS
        | ok c =>
          rw [hlm] at hprepS
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          obtain ⟨_, key, _, _, _, hConst, _, _⟩ := Aiur.lookupMap_spec hlm
          have hPfAll : (Value.tuple args1).pointerFree = true :=
            pointerFree_of_toConstant?_some_se hConst
          simp only [Value.pointerFree] at hPfAll
          have hEqArgs : args1 = args2 :=
            eq_of_heapValRel_list_pointerFree_se hArgs hPfAll
          rw [← hEqArgs, hlm]
          exact ⟨[], .nil, rfl⟩
    cases hof : (Instance.ofSymbol nm).toOption with
    | none =>
      rw [hof] at hprep1; exact hSrcRel (hprepS := hprep1)
    | some key =>
      rw [hof] at hprep1; dsimp only at hprep1 ⊢
      cases hbad : InlineFuseProof.isProgQName key.name || skip.contains key.name with
      | true => rw [hbad] at hprep1; simp at hprep1
      | false =>
        rw [hbad] at hprep1; simp only [Bool.false_eq_true, ↓reduceIte] at hprep1 ⊢
        exact hSrcRel (hprepS := hprep1)
  | true =>
    have hsub : subNames.contains nm = true := by
      rcases hPred with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hprep1 ⊢
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hprep1 ⊢
    cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
    | some f =>
      rw [hf] at hprep1; dsimp only at hprep1 ⊢
      split at hprep1
      · next hlen =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hprep1
        obtain ⟨rfl, rfl, rfl⟩ := hprep1
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map] using hSubF
        have hlen2 : (args2.length == f.params.length) = true := by
          rw [← hArgs.length_eq]; exact hlen
        refine ⟨exprCallsInSub_to_exprPredClosed hMap, (f.params.map Prod.fst).zip args2,
          envRel_zip_se hArgs, by simp [hlen2]⟩
      · cases hprep1
    | none =>
      rw [hf] at hprep1
      have hnd : nm.toList.head? ≠ some '$' := by
        intro hhd
        unfold InlineFuseProof.isProgQName at hnp
        cases hl : nm.toList with
        | nil => rw [hl] at hhd; cases hhd
        | cons c cs =>
          rw [hl] at hhd hnp
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          simp [List.take] at hnp
      have hof : (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
        cases hl : nm.toList with
        | nil => simp [Instance.ofSymbol, hl, Except.toOption]
        | cons c cs =>
          rw [hl] at hnd
          have hc : c ≠ '$' := by simpa using hnd
          simp [Instance.ofSymbol, hl, hc, Except.toOption]
      simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp] at hprep1

/-- Decidable predicate that `cert.lookup nm` certifies `ValNoStreamOrD` unconditionally. -/
def retCertUncondSafe (cert : List (String × RetSafety)) (nm : String) : Bool :=
  match cert.lookup nm with
  | some (.uncond sh) | some (.both sh) => sh.isSafe
  | _ => false

/-- Decidable check that `f13Spec` matches the `f13` (`blake3.hash_words`) function in `lpOrig`
and its zero-copy Stage-A rewritten body in `fnsRun`. -/
def checkF13StageA (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (closed boundNames : List String)
    (cert : List (String × RetSafety)) (spec : F13StageASpec) : Bool :=
  boundNames.contains spec.fnName &&
  (spec.fnName != virtualToStream64Name d) &&
  (spec.dOut.enumName != d.enumName) &&
  !hasDoubleColon spec.dOut.enumName.toList &&
  !spec.dOut.enumName.toList.contains '$' &&
  retCertUncondSafe cert "Blake3::pack_digest" &&
  (match lpOrig.program.functions.find? (·.name == spec.fnName) with
   | none => false
   | some fOrig =>
     (fOrig.params == [(spec.argNm, .named d.enumName [])]) &&
     absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums fOrig.result)) &&
  (match fnsRun.find? (·.name == spec.fnName) with
   | none => false
   | some fRun =>
     (fRun.params.map Prod.fst == [spec.argNm]) &&
     (fRun.body == letE "_b3_ws"
       (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
       (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")))

/-- Decidable check that every non-`f13` bound function in `lpOrig` is `D`-free on all params
and result, lies in `subNames`, and is certified `ValNoStreamOrD`-returning in `cert`. -/
def checkBoundNonF13StageA (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (closed boundNames subNames : List String) (cert : List (String × RetSafety))
    (f13Spec? : Option F13StageASpec) : Bool :=
  lpOrig.program.functions.all fun f =>
    if !boundNames.contains f.name then true
    else if (match f13Spec? with | some spec => f.name == spec.fnName | none => false) then true
    else
      absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) &&
      absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) &&
      subNames.contains (qualified f.name) &&
      retCertGuaranteesNoD cert (qualified f.name)

/-- Collect all external (non-`Prog`, `::`-qualified) call targets appearing in unbound functions
of `lpOrig.program.functions`. -/
def collectStageAExtCalls (lpOrig : LoweredProgram) (boundNames : List String) : List String :=
  goFns lpOrig.program.functions []
where
  addUniq (nm : String) (acc : List String) : List String :=
    if acc.contains nm then acc else nm :: acc
  goExpr : Expr → List String → List String
    | .literal _, acc | .var _, acc | .global _ _, acc => acc
    | .tuple xs, acc | .array xs, acc | .construct _ _ _ xs, acc | .constructAs _ _ _ xs, acc
    | .record _ xs, acc | .update _ xs, acc | .builtin _ xs, acc => goList xs acc
    | .repeat v _, acc | .index v _, acc | .slice v _ _, acc | .member v _, acc | .project v _, acc
    | .store v, acc | .load v, acc | .hint _ v _, acc | .neg v, acc | .control _ v, acc => goExpr v acc
    | .letValue _ v b, acc | .binary _ v b, acc => goExpr b (goExpr v acc)
    | .call nm _ xs, acc =>
      let acc' :=
        if hasDoubleColon nm.toList && !isProgQualified nm then addUniq nm acc else acc
      goList xs acc'
    | .matchValue s arms, acc => goArms arms (goExpr s acc)
  goList : List Expr → List String → List String
    | [], acc => acc
    | x :: xs, acc => goList xs (goExpr x acc)
  goArms : List (Pat × Expr) → List String → List String
    | [], acc => acc
    | (_, b) :: rest, acc => goArms rest (goExpr b acc)
  goFns : List Fn → List String → List String
    | [], acc => acc
    | f :: rest, acc =>
      if boundNames.contains f.name then goFns rest acc
      else goFns rest (goExpr f.body acc)

/-- Auto-discover the Stage-A `f13` (`blake3.hash_words`) spec in `(lpOrig, fnsRun)` (if any
bound function has the Stage-A zero-copy `Blake3::pack_digest (Blake3::hash arg)` body on
`d.enumName`). -/
def discoverF13StageASpec? (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) : Option F13StageASpec :=
  lpOrig.program.functions.findSome? fun fOrig =>
    if !boundNames.contains fOrig.name then none
    else
      match fOrig.params with
      | [(argNm, .named en [])] =>
        if en != d.enumName then none
        else
          match fnsRun.find? (·.name == fOrig.name) with
          | none => none
          | some fRun =>
            match fRun.body with
            | .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var a]])
                (.construct dOutNm (some []) mkCtor _) =>
              if a == argNm then
                some { fnName := fOrig.name, argNm := argNm,
                       dOut := { enumName := dOutNm, mkCtor := mkCtor } }
              else none
            | _ => none
      | _ => none

/-- Full decidable Stage-A bridge checker verifying every hypothesis needed to construct
`StreamWorldBridgeN`, `BigLoweredWorld`, `Blake3LibraryWorld`, `U8FromFieldSpec`, and
`BigBoundHookBelow` on `virtualOrigWorld` (zero open side-conditions). -/
def checkStreamElimStageABridge (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames closed extSet subNames : List String)
    (cert : List (String × RetSafety)) (f13Spec? : Option F13StageASpec) : Bool :=
  canElimByteList d lpOrig.program &&
  enumClosureNoD d lpOrig.program.enums closed &&
  decide (lpOrig.program.functions.map (·.name)).Nodup &&
  decide (fnsRun.map (·.name)).Nodup &&
  lpOrig.program.functions.all (fun f => f.name != virtualToStream64Name d) &&
  lpOrig.program.functions.all (fun f =>
    boundNames.contains f.name || exprHintsFieldOnly extSet f.body) &&
  extSet.all (fun nm => retCertGuaranteesNoD cert nm) &&
  checkCombinedRetSafetyMap s fnsRun d cert &&
  checkProgSubClosed lpOrig fnsRun d boundNames f13Spec? subNames &&
  checkBoundNonF13StageA lpOrig d closed boundNames subNames cert f13Spec? &&
  (match f13Spec? with
   | none => true
   | some spec => checkF13StageA lpOrig fnsRun d closed boundNames cert spec) &&
  checkU8FromFieldMap s &&
  !skip.contains "UInt8::from_field"

/-- Compute all Stage-A certificate witnesses `(closed, extSet, subNames, cert, f13Spec?)`
deterministically from `(s, lpOrig, fnsRun, d, boundNames)` (verified independently by the
decidable checker `checkStreamElimStageABridge`). -/
def computeStageAWitnesses (s : Generic.Source F) (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) :
    List String × List String × List String × List (String × RetSafety) × Option F13StageASpec :=
  let closed := computeNoDEnums d lpOrig.program.enums
  let extSet := collectStageAExtCalls lpOrig boundNames
  let f13Spec? := discoverF13StageASpec? lpOrig fnsRun d boundNames
  let nonF13BoundQ : List String :=
    (boundNames.filter fun nm =>
      match f13Spec? with | some spec => nm != spec.fnName | none => true).map qualified
  let subNames := collectProgSubNames fnsRun nonF13BoundQ
  let certSeeds := "Blake3::pack_digest" :: (extSet ++ nonF13BoundQ)
  let cert := computeCombinedRetSafetyMap s fnsRun d certSeeds
  (closed, extSet, subNames, cert, f13Spec?)

private theorem isProgQName_false_of_not_isProgQualified {nm : String}
    (h : !isProgQualified nm = true) : InlineFuseProof.isProgQName nm = false := by
  cases hq : InlineFuseProof.isProgQName nm with
  | false => rfl
  | true =>
    have hEq : isProgQualified nm = true := by
      unfold isProgQualified
      unfold InlineFuseProof.isProgQName at hq
      simpa [moduleName, String.toList_append] using hq
    rw [hEq] at h; cases h

/-- **Main Stage-A `StreamWorldBridgeN` Constructor (`streamWorldBridgeN_of_virtualOrigWorld`):**
constructs `StreamWorldBridgeN lpOrig.program d closed boundNames extSet wOpt wOrig` directly
from `checkStreamElimStageABridge = true`, `checkLibNoProgCallsExcept`, `IxVMIOWorld wOpt`,
`Blake3LibraryWorld s.world`, and the rewritten unbound-function inclusion `hRunSubStream`! -/
theorem streamWorldBridgeN_of_virtualOrigWorld {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    (hStageA : checkStreamElimStageABridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hixOpt : IxVMIOWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world)
    (hRunSubStream : ∀ f ∈ lpOrig.program.functions, f.name ∉ boundNames →
      rewriteByteListFn d f ∈ fnsRun) :
    StreamWorldBridgeN lpOrig.program d closed boundNames extSet
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec?) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorld wOpt lpOrig d boundNames f13Spec?
  unfold checkStreamElimStageABridge at hStageA
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hElig, hClosed⟩, hNdOrig⟩, hNdRun⟩, hNoTSB⟩, hHintsB⟩, hExtSafeB⟩,
    hCertChk⟩, hSubClosed⟩, hNonF13⟩, hF13Chk⟩, hU8Map⟩, hSkipU8⟩ := hStageA
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := fun f hf =>
    bne_iff_ne.mp (List.all_eq_true.mp hNoTSB f hf)
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames := by
    intro spec hsp
    rw [hsp] at hF13Chk
    unfold checkF13StageA at hF13Chk
    simp only [Bool.and_eq_true] at hF13Chk
    exact List.contains_iff_mem.mp hF13Chk.1.1.1.1.1.1.1
  have hAgree : WorldRelAgreeOn wOpt wOrig (subworldPred subNames) :=
    worldRelAgreeOn_wOpt_virtualOrigWorld hlib hSubClosed
  have hHasRun := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hNdRun
  have hNeCtor : d.nilCtor ≠ d.consCtor := by
    have hE := hElig
    simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne] at hE
    exact hE.1.1.1.1.1.1.1.1.2
  have hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true := by
    have hE := hElig
    simp only [canElimByteList, Bool.and_eq_true] at hE
    have hDesc := hE.1.1.1.1.1.1.1.1.1.1
    unfold findDataByteListDesc at hDesc
    dsimp only at hDesc
    cases hEn : lpOrig.program.enums.find? (·.name == d.enumName) with
    | none => rw [hEn] at hDesc; simp at hDesc
    | some ed =>
      exact List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hEn,
        by simpa using List.find?_some hEn⟩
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
        exact virtualOrigWorld_prepare_unbound wOpt lpOrig d boundNames f13Spec?
          hNdOrig hNoTS hF13InBound hf hUnb hlen
      bound_call := ?_
      hint_typed := ?_
      ext_call := ?_ }
  · intro f hf hBound d' argsOpt argsOrig hOpt hOpt' hOrig rOpt hRelArgs hTyArgs hsh evOpt
    by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ f.name = spec.fnName
    · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
      rw [hsp] at hF13Chk
      unfold checkF13StageA at hF13Chk
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hF13Chk
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hneTS⟩, hOutNeD⟩, hNoColOut⟩, hOutNoDol⟩, hPackSafe⟩, hOrigMatch⟩, hRunMatch⟩ := hF13Chk
      have hFindOrig : lpOrig.program.functions.find? (·.name == spec.fnName) = some f := by
        rw [← hfnEq]
        exact find?_eq_some_of_mem_nodup_se (key := (·.name)) hNdOrig hf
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
          absTyOfLower_named_of_any_se hEnAnyD] at hTyArgs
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
          have h := qualifyName_ne_of_safe_se hOutNeD hneQ hOutNoDol
          simpa [qualifyName_eq_qualified_of_noColon_se hNoColOut] using h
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
              exact virtualOrigWorld_prepare_f13 wOpt lpOrig d boundNames spec hneTS v)
            (fun v => virtualOrigWorld_prepare_toStream64 wOpt lpOrig d boundNames f13Spec? v)
            (blake3LibraryWorld_unfusedWorldExcept hlib hb3S)
            (u8FromFieldSpec_virtualOrigWorld hSkipU8 hU8Map hlib hSubClosed hb3S)
            hAgree (Or.inl (by decide)) (Or.inl (by decide)) hPackNoD hRel0 hTy0 hsh evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hRelR, hTyR, hsh'⟩
    · have hCond := List.all_eq_true.mp hNonF13 f hf
      have hBCont : boundNames.contains f.name = true := List.contains_iff_mem.mpr hBound
      have hCondParts :
          absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) = true ∧
          absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) = true ∧
          subNames.contains (qualified f.name) = true ∧
          retCertGuaranteesNoD cert (qualified f.name) = true := by
        cases hsp : f13Spec? with
        | none =>
          rw [hsp] at hCond
          simp only [hBCont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        | some spec =>
          rw [hsp] at hCond
          have hne : f.name ≠ spec.fnName := fun heq => hIsF13 ⟨spec, hsp, heq⟩
          simp only [hBCont, beq_eq_false_iff_ne.mpr hne, Bool.not_true, Bool.false_eq_true,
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
      isProgQName_false_of_not_isProgQualified hNotProg
    obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
      evalFnN_rel_shadow hAgree d' (Or.inl hnp) hHVRArgs hsh evOpt
    have hCertExt : retCertGuaranteesNoD cert fnName = true :=
      List.all_eq_true.mp hExtSafeB fnName hNmExt
    have hNoDRes : ValNoStreamOrD d hOpt' rOpt :=
      evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hNoDArgs hCertExt evOpt
    exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hNoDRes, hvrR, hsh'⟩

/-- **Stage-A `BigBoundHookBelow` on `virtualOrigWorld` (`bigBoundHookBelow_virtualOrigWorld`):**
discharges `BigBoundHookBelow` across ALL bound functions on `virtualOrigWorld` with ZERO new
`hBody` proofs:
- every non-`f13` bound function transfers directly to `hBoundOpt` (on `wOpt`) via
  `evalFnN_virtualOrigWorld_to_wOpt`,
- optional `f13` (`blake3.hash_words`) discharges directly via `StreamInBridge.ofToStream64` +
  `blake3_hash_words_certified_bigBoundSoundRelativeBelow_world`! -/
theorem bigBoundHookBelow_virtualOrigWorld {skip : List String} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundFids : List FunId} {f13Spec? : Option F13StageASpec}
    {subNames : List String} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosed lpOrig fnsRun d (boundFids.map funName) f13Spec? subNames = true)
    (hBoundOpt : ∀ g ∈ boundFids,
      (∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName) →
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
          EvalFnN (virtualOrigWorld
            (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            lpOrig d (boundFids.map funName) f13Spec?)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r) :
    CodecBytesBoundSound.BigBoundHookBelow P cert plan
      (virtualOrigWorld
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec?)
      boundFids (some (slope, slack)) maxDepth := by
  intro g hg fd hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ funName g = spec.fnName
  · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
    exact hBoundF13 spec hsp g hg hfnEq hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  · have hNot : ∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName :=
      fun spec hsp heq => hIsF13 ⟨spec, hsp, heq⟩
    obtain ⟨hSubG, hOptG⟩ := hBoundOpt g hg hNot
    have evOpt := evalFnN_virtualOrigWorld_to_wOpt hlib hSubClosed (Or.inr hSubG) evOrig
    exact hOptG hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOpt

/-- Decidable check that the root function `rootName` in `lpOrig.program.functions` is unbound
and has parameter types `paramsLowerTy desc :: List.replicate 16 .field`. -/
def checkRootStreamSig (lpOrig : LoweredProgram) (desc : ParamsDesc)
    (boundNames : List String) (rootName : String) : Bool :=
  match lpOrig.program.functions.find? (·.name == rootName) with
  | some fRoot =>
    !boundNames.contains fRoot.name &&
    (fRoot.params.map Prod.snd == paramsLowerTy desc :: List.replicate 16 .field)
  | none => false

omit [Field F] [DecidableEq F] in
theorem checkRootStreamSig_sound {lpOrig : LoweredProgram} {desc : ParamsDesc}
    {boundNames : List String} {rootName : String}
    (h : checkRootStreamSig lpOrig desc boundNames rootName = true) :
    ∃ fRoot ∈ lpOrig.program.functions,
      fRoot.name = rootName ∧
      fRoot.name ∉ boundNames ∧
      fRoot.params.map Prod.snd = paramsLowerTy desc :: List.replicate 16 .field := by
  unfold checkRootStreamSig at h
  cases hf : lpOrig.program.functions.find? (·.name == rootName) with
  | none => rw [hf] at h; cases h
  | some fRoot =>
    rw [hf] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    have hMem : fRoot ∈ lpOrig.program.functions := List.mem_of_find?_eq_some hf
    have hNm : fRoot.name = rootName := beq_iff_eq.mp (by simpa using List.find?_some hf)
    refine ⟨fRoot, hMem, hNm, ?_, h.2⟩
    intro hIn
    have hc := List.contains_iff_mem.mpr hIn
    rw [hc] at h; cases h.1

/-- **Root-Call Stage-A Backward Bridge (`evalFnN_root_paramsStream_backward_N`):**
lifts an accepted depth-`dRoot` root evaluation on `ParamsStreamRel` in `wOpt` to an accepted
exact-depth-`dRoot` root evaluation on `ParamsRel` in `wOrig`, preserving `ShadowHeap` (**+0**
depth slack, **+0** ROM slack). -/
theorem evalFnN_root_paramsStream_backward_N {lpOrig : LoweredProgram} {desc : ParamsDesc}
    {closed boundNames extSet : List String} {wOpt wOrig : World F}
    {root : FunId} {dRoot : Nat} {p : VerifyParams} {dig : IxCCAiur.IxVM.Wire.Addr64}
    {vpOpt : SourceValue F} {hOpt1 hOpt' : Heap F}
    (hBridge : StreamWorldBridgeN lpOrig.program desc.byteListDesc closed boundNames extSet wOpt wOrig)
    (hDescEnums : checkParamsDescEnums lpOrig.program.enums desc = true)
    (hRootSig : checkRootStreamSig lpOrig desc boundNames (funName root) = true)
    (hStream : ParamsStreamRel desc hOpt1 p vpOpt)
    (evOpt : EvalFnN wOpt dRoot (qualified (funName root))
      (vpOpt :: (addr64ToFields (F := F) dig).map .field) hOpt1 (.field 1) hOpt') :
    ∃ hOrig1 hOrig' vpOrig,
      ParamsRel desc hOrig1 p vpOrig ∧
      ShadowHeap desc.byteListDesc hOpt' hOrig' ∧
      EvalFnN wOrig dRoot (qualified (funName root))
        (vpOrig :: (addr64ToFields (F := F) dig).map .field) hOrig1 (.field 1) hOrig' := by
  obtain ⟨fRoot, hfRoot, hRootNm, _, hParamsEq⟩ := checkRootStreamSig_sound hRootSig
  obtain ⟨hOrig1, vpOrig, hPRel, hSRel, hTyVp, hsh1⟩ :=
    exists_paramsRel_streamValRel_of_paramsStreamRel (closed := closed) hDescEnums hStream
  have hDigRel : List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1)
      ((addr64ToFields (F := F) dig).map .field) ((addr64ToFields (F := F) dig).map .field) := by
    let rec aux : ∀ xs : List F,
        List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1) (xs.map .field) (xs.map .field)
      | [] => .nil
      | x :: rest => .cons (.field x) (aux rest)
    exact aux (addr64ToFields (F := F) dig)
  have hDigTy : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc lpOrig.program.enums closed hOpt1)
      (absTyOfLowerList lpOrig.program.enums (List.replicate 16 .field))
      ((addr64ToFields (F := F) dig).map .field) := by
    rcases dig with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
    simp only [addr64ToFields, addr64ToNats, List.replicate, absTyOfLowerList, absTyOfLower]
    exact .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) <|
      .cons (.noD rfl (.field _)) <| .cons (.noD rfl (.field _)) .nil
  have hRelArgs : List.Forall₂ (StreamValRel desc.byteListDesc hOpt1 hOrig1)
      (vpOpt :: (addr64ToFields (F := F) dig).map .field)
      (vpOrig :: (addr64ToFields (F := F) dig).map .field) :=
    .cons hSRel hDigRel
  have hTyArgs : List.Forall₂ (ValHasAbsTy2 desc.byteListDesc lpOrig.program.enums closed hOpt1)
      (absTyOfLowerList lpOrig.program.enums (fRoot.params.map Prod.snd))
      (vpOpt :: (addr64ToFields (F := F) dig).map .field) := by
    rw [hParamsEq]
    exact .cons hTyVp hDigTy
  have evOpt' : EvalFnN wOpt dRoot (qualified fRoot.name)
      (vpOpt :: (addr64ToFields (F := F) dig).map .field) hOpt1 (.field 1) hOpt' := by
    rwa [hRootNm]
  obtain ⟨rOrig, hOrig', evOrig, _, _, hRelR, _, hsh'⟩ :=
    rewriteByteListProgram_backward_N hBridge hfRoot hRelArgs hTyArgs hsh1 evOpt'
  cases hRelR with
  | field =>
    rw [hRootNm] at evOrig
    exact ⟨hOrig1, hOrig', vpOrig, hPRel, hsh', evOrig⟩
  | byteList hbs _ => cases hbs

end VirtualOrigWorld2

/-! ## Section 8: Mechanical Axiom Fences -/

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_root_paramsStream_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_root_paramsStream_backward_N

/-- info: 'IxCC.AiurBackend.StreamElimBridge.btvr_firValCtorDepth_le_romValDepthBound_of_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms btvr_firValCtorDepth_le_romValDepthBound_of_shadow

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_rel_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_rel_shadow

/-- info: 'IxCC.AiurBackend.StreamElimBridge.evalFnN_ret_shape_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnN_ret_shape_unfusedWorldExcept

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bound_call_blake3_hash_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_call_blake3_hash_words

/-- info: 'IxCC.AiurBackend.StreamElimBridge.blake3_hash_words_certified_bigBoundSoundRelativeBelow_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_certified_bigBoundSoundRelativeBelow_world

/-- info: 'IxCC.AiurBackend.StreamElimBridge.rewriteByteListProgram_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward_N

/-- info: 'IxCC.AiurBackend.StreamElimBridge.exists_paramsRel_streamValRel_of_paramsStreamRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_paramsRel_streamValRel_of_paramsStreamRel

/-- info: 'IxCC.AiurBackend.StreamElimBridge.streamWorldBridgeN_of_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamWorldBridgeN_of_virtualOrigWorld

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bigLoweredWorld_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_virtualOrigWorld

/-- info: 'IxCC.AiurBackend.StreamElimBridge.bigBoundHookBelow_virtualOrigWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookBelow_virtualOrigWorld

end IxCC.AiurBackend.StreamElimBridge

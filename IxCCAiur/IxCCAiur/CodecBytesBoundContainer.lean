import IxCCAiur.CodecBytesBoundCore
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecBytesBoundSound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower
  (natLimit qualified qualifyName qualifyPat qualifyExpr qualifyExprF
   hasDoubleColon hasDoubleColon_false_of_no_colon natDigits
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF ctorNameOf)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.Backward
  (EvalFnN evalFnN_plain_inv evalExprN_var_inv evalExprN_load_inv evalExprN_store_inv)
open IxCC.AiurBackend.KernelPrimSpec (evalExprN_call1_inv evalExprN_match_inv)
open IxCC.AiurBackend.Blake3Spec
  (bv byteStreamEnum evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   evalExpr_match_lit_wild_inv evalExpr_call5_inv selectArm_cons_inv)
open IxCC.AiurBackend.TypedRep
  (Rep repOf scanFeatures dataName dataQName enumQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs TVRDataFields TVRDataNode
   TVR_nat_inv TVR_w8_inv TVR_data_noPtr_inv TVR_data_ptr_inv)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundSound.ofChipAndBody
   DigestWordsLayout firDigestWords TVR_firDigestWords_unboxed TVR_firDigestWords_boxed)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.BytesPrimSpec (BytesPrimContracts checkBytesPrimWorld digestWordsVal)
open IxCC.AiurBackend.CodecPrimSpec
  (CodecPrimBaseContracts CodecPrimContracts checkCodecPrimWorld
   checkCodecPrimBaseTables checkCodecPrimBaseFns codecPrimBaseContracts_of_check
   split56 u64Limit decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4)
open IxCC.AiurBackend.CodecPrimLink
  (MonoByteListDesc codecDataByteListToStreamName codecStreamToDataByteListName
   codecDataByteListToStreamBody codecStreamToDataByteListBody
   eval_codecStreamToDataByteList_sound)
open IxCC.AiurBackend.ContainerPrimSpec
  (ContainerPrimContracts checkContainerPrimWorld
   AddrRefRel addressOfWords8 RadixMap RepRadixMap
   radixNodeEnum addrBucketEnum genericFnSym)

open private evalExpr_var_eq evalExpr_call8_inv evalExpr_generic_call0_inv evalExpr_generic_call2_inv evalExpr_generic_call3_inv evalExpr_construct_some_nil_inv isPlainList_vars from IxCCAiur.CodecBytesBoundCore

/-! ## Section 4: `ContainerPrim` `ChipSpec` & `BoundSound` (All Live `addrMap` Bindings) -/

section ContainerPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 `OptionOutLayout` (`Options::Option<V>` → Boxed or Unboxed `Prog::D<dOpt>`) -/

/-- Shape layout for a 2-constructor `Option` enum (`None () | Some (val)`), boxed or unboxed,
with inline payload field matching `ContainerPrimLink.wrapOptionResult`. -/
structure OptionOutLayout (P : Program) (cert : ShapeCert)
    (dOpt : Nat) (cNone cSome : CtorInfo) (idxNone idxSome : Nat)
    (eNone eSome : IxCC.Lam.CtorInfo) (rVal : Rep) where
  D : DataDecl CtorKey
  shVal : Shape
  hdata : cert.data? dOpt = some D
  hNoneCtor : (cNone.key, []) ∈ D.ctors
  hSomeCtor : (cSome.key, [shVal]) ∈ D.ctors
  atNone : P.ctors[idxNone]? = some eNone
  atSome : P.ctors[idxSome]? = some eSome
  keyNone : eNone.key = cNone.key
  keySome : eSome.key = cSome.key
  arityNone : eNone.arity = 0
  aritySome : eSome.arity = 1
  hValRep : repOf P cert (scanFeatures P) shVal = rVal
  hValNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOpt rVal = false

/-- Fir value corresponding to `opt : Option IxCC.Fir.Val` under `OptionOutLayout`. -/
def OptionOutLayout.firOption {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (_ : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal) :
    Option IxCC.Fir.Val → IxCC.Fir.Val
  | none => .ctor cNone []
  | some v => .ctor cSome [v]

/-- Plain Formal Aiur expression matching `ContainerPrimLink.wrapOptionResult`. -/
def OptionOutLayout.wrapExpr {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (_ : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) (raw : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  let noneE : Aiur.Generic.Expr F :=
    .construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) []
  let someE : Aiur.Generic.Expr F :=
    .construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"]
  let wrap (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
    if dataIsPtr P cert (scanFeatures P) dOpt then .store e else e
  .matchValue raw
    [ (.construct (.named "Options::Option" [valTy]) "None" [], wrap noneE)
    , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"], wrap someE) ]

omit [Field F] [DecidableEq F] in
theorem OptionOutLayout.isPlain_wrapExpr {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} (hraw : isPlainExpr raw = true) :
    isPlainExpr (L.wrapExpr valTy raw) = true := by
  unfold OptionOutLayout.wrapExpr
  cases dataIsPtr P cert (scanFeatures P) dOpt <;>
    simp [isPlainExpr, isPlainArms, isPlainList, hraw]

/-- Inversion of the match arm of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
private theorem OptionOutLayout.eval_wrapExpr_arm_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {vRaw : SourceValue F} {h1 h' : Heap F} {r : SourceValue F}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h1 vRaw
      [ (.construct (.named "Options::Option" [valTy]) "None" [],
          if dataIsPtr P cert (scanFeatures P) dOpt then
            .store (.construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) [])
          else
            .construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) [])
      , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"],
          if dataIsPtr P cert (scanFeatures P) dOpt then
            .store (.construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"])
          else
            .construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"]) ] =
      .ok (some (bs, body)))
    (evArm : EvalExpr world [] (bs ++ locals) body h1 r h')
    {opt : Option IxCC.Fir.Val}
    (hRep : RepOption (optionEnumName valTy)
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw) :
    Heap.Extends h1 h' ∧
    TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  have hCtorNm : constructorName [] (.named "Options::Option" [valTy]) = optionEnumName valTy := by
    simp [constructorName, Generic.Ty.toCore, optionEnumName]
  cases hRep with
  | none =>
    rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hnoM, _⟩
    · simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hm
      subst hm
      cases hptr : dataIsPtr P cert (scanFeatures P) dOpt with
      | false =>
        simp only [hptr, Bool.false_eq_true, ↓reduceIte, List.nil_append] at evArm
        obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
        cases hargs
        exact ⟨Heap.Extends.refl _,
          .dataVal hptr L.hdata L.hNoneCtor L.atNone L.keyNone
            (by simp [L.arityNone]) (by simp [L.arityNone]) .nil⟩
      | true =>
        simp only [hptr, ↓reduceIte, List.nil_append] at evArm
        obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evArm
        obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
        cases hargs
        have hat : (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []])[h1.length]? =
            some (.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []) := by simp
        have htvr : TVR P cert (scanFeatures P)
            (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []])
            (.data dOpt) (L.firOption none) (.ptr (.enum (dataQName dOpt)) h1.length) :=
          .dataPtrVal hptr hat L.hdata L.hNoneCtor L.atNone L.keyNone
            (by simp [L.arityNone]) (by simp [L.arityNone]) .nil
        exact ⟨Heap.Extends.snoc h1 _, by simpa using htvr⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hnoM
  | @some x vx hvx =>
    rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hCtorNm] at hm1
    · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hm2
        subst hm2
        cases hptr : dataIsPtr P cert (scanFeatures P) dOpt with
        | false =>
          simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evArm
          obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
          cases hargs with | cons a0 t0 =>
          cases t0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
          have hFields : TVRDataFields P cert (scanFeatures P) h1 dOpt [L.shVal] [x] [vx] :=
            .consInline (by rw [L.hValRep]; exact L.hValNoPtr) (by rw [L.hValRep]; exact hvx) .nil
          exact ⟨Heap.Extends.refl _,
            .dataVal hptr L.hdata L.hSomeCtor L.atSome L.keySome
              (by simp [L.aritySome]) (by simp [L.aritySome]) hFields⟩
        | true =>
          simp only [hptr, ↓reduceIte] at evArm
          obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evArm
          obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
          cases hargs with | cons a0 t0 =>
          cases t0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
          have ext := Heap.Extends.snoc h1
            (.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx])
          have hFields : TVRDataFields P cert (scanFeatures P)
              (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])
              dOpt [L.shVal] [x] [vx] :=
            .consInline (by rw [L.hValRep]; exact L.hValNoPtr)
              (by rw [L.hValRep]; exact hvx.extend ext) .nil
          have hat : (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])[h1.length]? =
              some (.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]) := by simp
          have htvr : TVR P cert (scanFeatures P)
              (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])
              (.data dOpt) (L.firOption (some x)) (.ptr (.enum (dataQName dOpt)) h1.length) :=
            .dataPtrVal hptr hat L.hdata L.hSomeCtor L.atSome L.keySome
              (by simp [L.aritySome]) (by simp [L.aritySome]) hFields
          exact ⟨ext, by simpa using htvr⟩
      · exfalso
        exact Blake3Spec.selectArm_nil_inv hsel3

/-- Inversion of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
theorem OptionOutLayout.eval_wrapExpr_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (L.wrapExpr valTy raw) h r h') :
    ∃ vRaw h1,
      EvalExpr world [] locals raw h vRaw h1 ∧
      ∀ opt : Option IxCC.Fir.Val,
        RepOption (optionEnumName valTy)
          (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  unfold OptionOutLayout.wrapExpr at ev
  obtain ⟨vRaw, h1, _, _, evRaw, hsel, evArm⟩ := evalExpr_match_inv ev
  exact ⟨vRaw, h1, evRaw, fun _ hRep => L.eval_wrapExpr_arm_inv valTy hsel evArm hRep⟩

/-- Depth-indexed inversion of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
theorem OptionOutLayout.eval_wrapExprN_inv {P : Program} {cert : ShapeCert} {world : World F}
    {d : Nat} {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [] locals (L.wrapExpr valTy raw) h r h') :
    ∃ vRaw h1,
      Backward.EvalExprN world d [] locals raw h vRaw h1 ∧
      ∀ opt : Option IxCC.Fir.Val,
        RepOption (optionEnumName valTy)
          (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  unfold OptionOutLayout.wrapExpr at ev
  obtain ⟨vRaw, h1, _, _, evRaw, hsel, evArm⟩ := evalExprN_match_inv ev
  exact ⟨vRaw, h1, evRaw, fun _ hRep => L.eval_wrapExpr_arm_inv valTy hsel evArm.toEvalExpr hRep⟩

/-! ### 4.2 `AddrKeyInBridge` & `RadixMapBridge` -/

/-- Unified 32-byte address key input bridge (supports both unboxed 8-word `DigestWords` unpacked
via `ContainerPrim::addr_of_words8` and direct `Bytes::AddressRef`), with depth-preserving
`eval_wrapN`. -/
structure AddrKeyInBridge (P : Program) (cert : ShapeCert) (world : World F) (rKey : Rep) where
  firAddr : IxCC.Fir.Val → Aiur.Library.Bytes.Address → Prop
  boundNames : String → List String
  wrapKey : String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  keyExpr : String → Aiur.Generic.Expr F
  isPlain_wrap : ∀ pNm body, isPlainExpr body = true → isPlainExpr (wrapKey pNm body) = true
  isPlain_key : ∀ pNm, isPlainExpr (keyExpr pNm) = true
  eval_wrapN : ∀ (d : Nat) (pNm : String) (body : Aiur.Generic.Expr F) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == pNm) = some (pNm, w) →
    TVR P cert (scanFeatures P) h rKey v w →
    Backward.EvalExprN world d [] locals (wrapKey pNm body) h r h' →
    ∃ extEnv : Environment F Nat,
      (∀ x ∈ extEnv, x.1 ∈ boundNames pNm) ∧
      Backward.EvalExprN world d [] (extEnv ++ locals) body h r h' ∧
      ∀ pk h1, EvalExpr world [] (extEnv ++ locals) (keyExpr pNm) h pk h1 →
        Heap.Extends h h1 ∧ ∃ k, firAddr v k ∧ AddrRefRel h1 k pk

theorem AddrKeyInBridge.eval_wrap {P : Program} {cert : ShapeCert} {world : World F} {rKey : Rep}
    (kB : AddrKeyInBridge P cert world rKey) (pNm : String) (body : Aiur.Generic.Expr F)
    (locals : Environment F Nat) {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == pNm) = some (pNm, w))
    (htvr : TVR P cert (scanFeatures P) h rKey v w)
    (ev : EvalExpr world [] locals (kB.wrapKey pNm body) h r h') :
    ∃ extEnv : Environment F Nat,
      (∀ x ∈ extEnv, x.1 ∈ kB.boundNames pNm) ∧
      EvalExpr world [] (extEnv ++ locals) body h r h' ∧
      ∀ pk h1, EvalExpr world [] (extEnv ++ locals) (kB.keyExpr pNm) h pk h1 →
        Heap.Extends h h1 ∧ ∃ k, kB.firAddr v k ∧ AddrRefRel h1 k pk := by
  obtain ⟨d, evN⟩ := Backward.EvalExprN.ofEvalExpr ev
  obtain ⟨extEnv, hB, evBodyN, hKey⟩ := kB.eval_wrapN d pNm body locals hlook htvr evN
  exact ⟨extEnv, hB, evBodyN.toEvalExpr, hKey⟩

omit [Field F] [DecidableEq F] in
private theorem find?_behind_extEnv {extEnv locals : Environment F Nat}
    {bound : List String} {nm : String}
    (hBound : ∀ x ∈ extEnv, x.1 ∈ bound) (hFresh : nm ∉ bound) :
    (extEnv ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
  rw [List.find?_append]
  have hNone : extEnv.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq; subst heq; exact hFresh (hBound p hp)
  rw [hNone, Option.none_or]

/-- Direct `Bytes::AddressRef` key input bridge. -/
def AddrKeyInBridge.ofAddressRef {P : Program} {cert : ShapeCert} {world : World F} {rKey : Rep}
    (firAddr : IxCC.Fir.Val → Aiur.Library.Bytes.Address → Prop)
    (hBridge : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
      TVR P cert (scanFeatures P) h rKey v w →
      ∃ k, firAddr v k ∧ AddrRefRel h k w) :
    AddrKeyInBridge P cert world rKey where
  firAddr := firAddr
  boundNames := fun _ => []
  wrapKey := fun _ body => body
  keyExpr := Aiur.Generic.Expr.var
  isPlain_wrap := fun _ _ hb => hb
  isPlain_key := fun _ => rfl
  eval_wrapN := fun _ _ _ _ _ _ _ _ _ hlook htvr ev =>
    ⟨[], (fun _ h => by cases h), ev, (fun pk h1 evK => by
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evK
      exact ⟨Heap.Extends.refl _, hBridge _ _ _ htvr⟩)⟩

/-- Unboxed 8-word `DigestWords` key input bridge matching `ContainerPrimLink.unwrapAddrKeyParam`
(unpacks 8 fields via `.letValue` and converts via `ContainerPrim::addr_of_words8`). -/
def AddrKeyInBridge.ofDigestWords {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hc : ContainerPrimContracts world)
    {dKey idx b : Nat} {cKey : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dKey cKey idx entry b)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dKey = false) :
    AddrKeyInBridge P cert world (.data dKey) where
  firAddr := fun v k => ∃ (c' : CtorInfo) (n0 n1 n2 n3 n4 n5 n6 n7 : Nat),
    c'.key = cKey.key ∧
    n0 < U32.base ∧ n1 < U32.base ∧ n2 < U32.base ∧ n3 < U32.base ∧
    n4 < U32.base ∧ n5 < U32.base ∧ n6 < U32.base ∧ n7 < U32.base ∧
    v = firDigestWordsNat c' [n0, n1, n2, n3, n4, n5, n6, n7] ∧
    k = addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7
  boundNames := fun pNm =>
    (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
  wrapKey := fun pNm body =>
    let varNames := (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
    .letValue (.construct (.named (dataQName dKey) []) (ctorNameOf idx cKey.key) (varNames.map .bind))
      (.var pNm) body
  keyExpr := fun pNm =>
    let varNames := (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
    .call "ContainerPrim::addr_of_words8" (some []) (varNames.map .var)
  isPlain_wrap := fun _ _ hb => by simp [isPlainExpr, hb]
  isPlain_key := fun _ => by simp only [isPlainExpr]; exact isPlainList_vars _
  eval_wrapN := fun _ pNm body locals v w r h h' hlook htvr ev => by
    cases ev with
    | letValue evScr hm evBody =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evScr.toEvalExpr
      obtain ⟨c', idx', ns, hk, hlen, hlt, hv, rfl⟩ :=
        TVR_digestWords_node_inv hlay (TVR_data_noPtr_inv hnoPtr htvr)
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen; done)
      have hCtorNm : constructorName [] (.named (dataQName dKey) []) = dataQName dKey := by
        simp [constructorName, Generic.Ty.toCore, Instance.symbol]
      have hlen8 : ([n0, n1, n2, n3, n4, n5, n6, n7].map fun (n : Nat) => (Value.field (n : F) : SourceValue F)).length = 8 := rfl
      simp only [World.matchPattern, matchPatternWith, hCtorNm, bne_self_eq_false, Bool.false_or,
        List.length_map, List.length_range, hlen8, Bool.or_false] at hm
      split at hm
      · simp at hm
      · have hrange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
        rw [hrange8] at hm
        dsimp only [List.map, List.attach, List.attachWith, List.pmap, matchListWith] at hm
        simp only [matchPatternWith, bind, Except.bind, pure, Except.pure,
          List.cons_append, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        let extEnv : Environment F Nat :=
          [("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 0), .field (n0 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 1), .field (n1 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 2), .field (n2 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 3), .field (n3 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 4), .field (n4 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 5), .field (n5 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 6), .field (n6 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 7), .field (n7 : F))]
        refine ⟨extEnv, ?_, evBody, ?_⟩
        · intro x hx
          simp only [extEnv, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hrange8]
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro pk h1 evKey
          simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
            List.map_cons, List.map_nil] at evKey
          obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, _, _, _, _, _, _, _, _,
            e0, e1, e2, e3, e4, e5, e6, e7, calAddr⟩ := evalExpr_call8_inv evKey
          have hNe : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
              (("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)) ==
               ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits j))) = false := by
            intro i j hi hj hij
            rw [beq_eq_false_iff_ne]
            intro heq
            have hDig : natDigits i = natDigits j := by
              have hL := congrArg String.toList heq
              simp only [String.toList_append, String.toList_ofList] at hL
              exact List.append_cancel_left hL
            have hnd : ∀ k < 10, natDigits k = [Nat.digitChar k] := fun k hk => by
              unfold natDigits
              exact dite_eq_left hk
            rw [hnd i (by omega), hnd j (by omega)] at hDig
            simp only [List.cons.injEq, and_true] at hDig
            have hInj : ∀ x : Fin 10, ∀ y : Fin 10,
                Nat.digitChar x.1 = Nat.digitChar y.1 → x = y := by decide
            exact hij (congrArg Fin.val (hInj ⟨i, by omega⟩ ⟨j, by omega⟩ hDig))
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [extEnv]; rfl) e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
            (by simp [extEnv, hNe 0 1 (by omega) (by omega) (by omega)]; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 2 (by omega) (by omega) (by omega),
              hNe 1 2 (by omega) (by omega) (by omega)]; rfl) e2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 3 (by omega) (by omega) (by omega),
              hNe 1 3 (by omega) (by omega) (by omega),
              hNe 2 3 (by omega) (by omega) (by omega)]; rfl) e3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 4 (by omega) (by omega) (by omega),
              hNe 1 4 (by omega) (by omega) (by omega), hNe 2 4 (by omega) (by omega) (by omega),
              hNe 3 4 (by omega) (by omega) (by omega)]; rfl) e4
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 5 (by omega) (by omega) (by omega),
              hNe 1 5 (by omega) (by omega) (by omega), hNe 2 5 (by omega) (by omega) (by omega),
              hNe 3 5 (by omega) (by omega) (by omega),
              hNe 4 5 (by omega) (by omega) (by omega)]; rfl) e5
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 6 (by omega) (by omega) (by omega),
              hNe 1 6 (by omega) (by omega) (by omega), hNe 2 6 (by omega) (by omega) (by omega),
              hNe 3 6 (by omega) (by omega) (by omega), hNe 4 6 (by omega) (by omega) (by omega),
              hNe 5 6 (by omega) (by omega) (by omega)]; rfl) e6
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 7 (by omega) (by omega) (by omega),
              hNe 1 7 (by omega) (by omega) (by omega), hNe 2 7 (by omega) (by omega) (by omega),
              hNe 3 7 (by omega) (by omega) (by omega), hNe 4 7 (by omega) (by omega) (by omega),
              hNe 5 7 (by omega) (by omega) (by omega),
              hNe 6 7 (by omega) (by omega) (by omega)]; rfl) e7
          obtain ⟨ext1, m0, m1, m2, m3, m4, m5, m6, m7,
            hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
            hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hAddr⟩ :=
            hc.addr_of_words8 _ _ _ _ _ _ _ _ _ _ _ calAddr
          have h32 : U32.base < natLimit := by decide
          have hEq0 : n0 = m0 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n0 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm0 h32) (Value.field.inj hq0)
          have hEq1 : n1 = m1 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n1 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm1 h32) (Value.field.inj hq1)
          have hEq2 : n2 = m2 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n2 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm2 h32) (Value.field.inj hq2)
          have hEq3 : n3 = m3 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n3 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm3 h32) (Value.field.inj hq3)
          have hEq4 : n4 = m4 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n4 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm4 h32) (Value.field.inj hq4)
          have hEq5 : n5 = m5 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n5 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm5 h32) (Value.field.inj hq5)
          have hEq6 : n6 = m6 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n6 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm6 h32) (Value.field.inj hq6)
          have hEq7 : n7 = m7 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n7 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm7 h32) (Value.field.inj hq7)
          subst hEq0; subst hEq1; subst hEq2; subst hEq3
          subst hEq4; subst hEq5; subst hEq6; subst hEq7
          exact ⟨ext1, addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7,
            ⟨c', n0, n1, n2, n3, n4, n5, n6, n7, hk, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hv, rfl⟩,
            hAddr⟩

/-- Representation bridge connecting a `Fir` address map at `rMap` to `ContainerPrimSpec.RepRadixMap`
with value relation `TVR P cert (scanFeatures P) · rVal`. -/
structure RadixMapBridge (P : Program) (cert : ShapeCert) (rMap : Rep)
    (valTy : Generic.Ty) (rVal : Rep) where
  firMap : IxCC.Fir.Val → RadixMap IxCC.Fir.Val → Prop
  firMapOut : RadixMap IxCC.Fir.Val → IxCC.Fir.Val
  toRadix : ∀ (h : Heap F) v w, TVR P cert (scanFeatures P) h rMap v w →
    ∃ pref t, firMap v t ∧ RadixMap.Wf pref 0 t ∧
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy)
        (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h t w
  ofRadix : ∀ (h : Heap F) pref t w, RadixMap.Wf pref 0 t →
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy)
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h t w →
    TVR P cert (scanFeatures P) h rMap (firMapOut t) w

/-! ### 4.3 `ixvm.map.addr_empty` (`ContainerPrim::addr_empty<V>`) -/

/-- `ChipSpec` for `ixvm.map.addr_empty<valTy>`. -/
theorem containerPrim_addr_empty_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {rMap rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap) :
    ChipSpec P cert world g chip
      (fun vs v => vs = [] ∧ v = mB.firMapOut .empty) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs
    have hplain : isPlainExpr (.call "ContainerPrim::addr_empty" (some [valTy]) [] : Aiur.Generic.Expr F) = true := by
      simp [isPlainExpr, isPlainList]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    have cal := evalExpr_generic_call0_inv evBody
    obtain ⟨_, hRep⟩ := hc.addr_empty valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h r h' cal
    rw [hRet]
    exact ⟨mB.firMapOut .empty, ⟨rfl, rfl⟩,
      mB.ofRadix h' (fun _ => 0) .empty r (RadixMap.wf_empty _ 0) hRep⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_empty<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_empty_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip : String} {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∃ k, IxCC.Fir.run P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_empty_chipSpec (ContainerPrimContracts.ofCheck fc hchk) mB hwf hParam hRet)
    (fun _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact hBody)
    hRed

/-! ### 4.4 `ixvm.map.addr_insert` (`ContainerPrim::addr_insert<V>`) -/

/-- `ChipSpec` for `ixvm.map.addr_insert<valTy>` (covers both `IxonWire.addrNatInsert` and
`ClaimVerify.constTrieInsert`). -/
theorem containerPrim_addr_insert_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm vNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey vVal t t' k,
        vs = [vMap, vKey, vVal] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = mB.firMapOut t' ∧
        ∀ q, t'.find q = if q = k then some vVal else t.find q) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2 with | @cons _ _ vV _ wV _ htvrV t3 =>
    cases t3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hmk, hmv⟩, hkv, _⟩ := hNodup
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pv, h1, h2, h3, evM, evK, evV, calIns⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    have hLookV : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == vNm) = some (vNm, wV) := by
      rw [find?_behind_extEnv hBound hvFresh]
      simp [beq_false_of_ne hmv, beq_false_of_ne hkv]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookV evV
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨t', _, hRepT', hwfT', hFindEq⟩ := hc.addr_insert valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) hMono pref t k vV wM pk wV h2 r h'
      hwfT (hRepT.mono hMono ext1) hAddr (htvrV.extend ext1) calIns
    rw [hRet]
    exact ⟨mB.firMapOut t', ⟨vM, vK, vV, t, t', k, rfl, hfm, hfa, rfl, hFindEq⟩,
      mB.ofRadix h' pref t' r hwfT' hRepT'⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_insert<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_insert_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_insert_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hvFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody vM vK vV t t' k hfm hfa hFindEq)
    hRed

/-! ### 4.5 `ixvm.map.addr_find` (`ContainerPrim::addr_find<V>` + `OptionOutLayout`) -/

/-- `ChipSpec` for `ixvm.map.addr_find<valTy>` (covers `ClaimVerify.constTrieLookup`). -/
theorem containerPrim_addr_find_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey t k,
        vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = oL.firOption (t.find k)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2
    have hplain : isPlainExpr (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))) = true :=
      kB.isPlain_wrap _ _ (oL.isPlain_wrapExpr valTy (by simp [isPlainExpr, isPlainList, kB.isPlain_key]))
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evOpt, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨vRaw, hRaw, evCall, hWrapOpt⟩ := oL.eval_wrapExpr_inv valTy evOpt
    obtain ⟨pm, pk, h1, h2, evM, evK, calFind⟩ := evalExpr_generic_call2_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨rfl, hOptRep⟩ := hc.addr_find valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k wM pk h2 vRaw hRaw
      hwfT (hRepT.mono hMono ext1) hAddr calFind
    obtain ⟨_, htvrOut⟩ := hWrapOpt (t.find k) hOptRep
    rw [hRet]
    exact ⟨oL.firOption (t.find k), ⟨vM, vK, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_find<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB oL hmk hmFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by subst hvs; subst hv; exact hBody vM vK t k hfm hfa)
    hRed

/-! ### 4.6 `ixvm.map.addr_find_or_default` (3-Arg & 2-Arg Zero-Default Forms) -/

/-- `ChipSpec` for 3-arg `ixvm.map.addr_find_or_default<valTy>` (`(map, key, default)`). -/
theorem containerPrim_addr_find_or_default_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm dNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey vDef t k,
        vs = [vMap, vKey, vDef] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = (t.find k).getD vDef) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2 with | @cons _ _ vD _ wD _ htvrD t3 =>
    cases t3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hmk, hmd⟩, hkd, _⟩ := hNodup
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
        (some [valTy]) [.var mNm, kB.keyExpr kNm, .var dNm])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pd, h1, h2, h3, evM, evK, evD, calFind⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    have hLookD : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == dNm) = some (dNm, wD) := by
      rw [find?_behind_extEnv hBound hdFresh]
      simp [beq_false_of_ne hmd, beq_false_of_ne hkd]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookD evD
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k vD wM pk wD h2 r h'
      hwfT (hRepT.mono hMono ext1) hAddr (htvrD.extend ext1) calFind
    rw [hRet]
    exact ⟨(t.find k).getD vD, ⟨vM, vK, vD, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for 3-arg `ixvm.map.addr_find_or_default<valTy>` directly from
`checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_or_default_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_or_default_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hdFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody vM vK vD t k hfm hfa)
    hRed

/-- `ChipSpec` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` (`IxonWire.addrNatLookup`,
passing literal `0` as default value). -/
theorem containerPrim_addr_find_or_zero_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm : String} {rMap rKey : Rep} {bVal : Nat}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey t k,
        vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = (t.find k).getD (.lit (.nat 0))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
        (some [.field]) [.var mNm, kB.keyExpr kNm, .literal (0 : F)])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pd, h1, h2, h3, evM, evK, ev0, calFind⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, h3Eq⟩ := evalExpr_literal_inv ev0
    rw [h3Eq] at calFind
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert (.nat bVal)
    have hZeroTVR : TVR P cert (scanFeatures P) h2 (.nat bVal) (.lit (.nat 0)) (.field (0 : F)) := by
      have hlt : 0 < min bVal natLimit := by unfold natLimit; omega
      simpa using TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h2) hlt
    obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default .field
      (fun h v w => TVR P cert (scanFeatures P) h (.nat bVal) v w) pref t k (.lit (.nat 0))
      wM pk (.field (0 : F)) h2 r h' hwfT (hRepT.mono hMono ext1) hAddr hZeroTVR calFind
    rw [hRet]
    exact ⟨(t.find k).getD (.lit (.nat 0)), ⟨vM, vK, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` directly
from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_or_zero_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_or_zero_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hbVal hmk hmFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by subst hvs; subst hv; exact hBody vM vK t k hfm hfa)
    hRed

end ContainerPrimInstantiation


end IxCC.AiurBackend.CodecBytesBoundSound

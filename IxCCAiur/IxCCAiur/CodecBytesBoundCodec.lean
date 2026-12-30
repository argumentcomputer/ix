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

open private evalExpr_var_eq evalExpr_call3_inv evalExpr_let_tuple3_inv evalExpr_let_tuple4_inv evalExpr_let_tuple5_inv evalExpr_construct_some_nil_inv from IxCCAiur.CodecBytesBoundCore

/-! ## Section 3: `CodecPrim` `ChipSpec` & `BoundSound` (All 10 `CodecPrimOp`s) -/

section CodecPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 `ParseTagNLayout` and Shared `read_tag0` / `read_tag2` / `read_tag4` / `read_u64_le` Engine -/

/-- Shape layout for a 1-constructor `ParseTagN` / `ParseU64` result struct
(`(ok, lo, hi, rest)` when `hasFlag = false`, or `(ok, flag, lo, hi, rest)` when `hasFlag = true`),
supporting both `splitTagToU32 = true` (`(lo32, hi32)`) and `splitTagToU32 = false` (`(lo56, hi8)`). -/
structure ParseTagNLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (hasFlag splitTagToU32 : Bool) (rOk : Rep) (bNum : Nat) (rRest : Rep) where
  D : DataDecl CtorKey
  fl : List Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hctor : (cOut.key, fl) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = if hasFlag then 5 else 4
  hRestNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hbNum : (if splitTagToU32 then U32.base else natLimit) ≤ bNum
  hFieldReps :
    if hasFlag then
      ∃ sOk sFl sLo sHi sRest, fl = [sOk, sFl, sLo, sHi, sRest] ∧
        repOf P cert (scanFeatures P) sOk = rOk ∧
        repOf P cert (scanFeatures P) sFl = .nat bNum ∧
        repOf P cert (scanFeatures P) sLo = .nat bNum ∧
        repOf P cert (scanFeatures P) sHi = .nat bNum ∧
        repOf P cert (scanFeatures P) sRest = rRest
    else
      ∃ sOk sLo sHi sRest, fl = [sOk, sLo, sHi, sRest] ∧
        repOf P cert (scanFeatures P) sOk = rOk ∧
        repOf P cert (scanFeatures P) sLo = .nat bNum ∧
        repOf P cert (scanFeatures P) sHi = .nat bNum ∧
        repOf P cert (scanFeatures P) sRest = rRest

/-- Numeric `(lo, hi)` limbs emitted by `ParseTagNLayout` for a 64-bit value `v`. -/
def tagLimbs (splitTagToU32 : Bool) (v : Nat) : Nat × Nat :=
  if splitTagToU32 then (v % 4294967296, v / 4294967296) else split56 v

/-- Canonical `Fir.Val` for a `ParseTagNLayout` result. -/
def ParseTagNLayout.firVal {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    (ok : Bool) (flag v : Nat) (restBs : List UInt8) : IxCC.Fir.Val :=
  let (lo, hi) := if ok then tagLimbs splitTagToU32 v else (0, 0)
  if hasFlag then
    .ctor cOut [L.okL.firBool ok, .lit (.nat (if ok then flag else 0)),
      .lit (.nat lo), .lit (.nat hi), sOut.firOut restBs]
  else
    .ctor cOut [L.okL.firBool ok, .lit (.nat lo), .lit (.nat hi), sOut.firOut restBs]

/-- Post-call wrapper matching `CodecPrimLink.codecPrimAdaptedBody` for 4-tuple & 5-tuple tag readers. -/
def mkTagResultBody {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    (hasFlagInput : Bool) : Aiur.Generic.Expr F :=
  let mkOut (loVar hiVar : String) : Aiur.Generic.Expr F :=
    .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
    if hasFlag then
      if hasFlagInput then
        .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
      else
        .letValue (.bind "_c_fl0") (.literal (0 : F)) <|
        .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
    else
      .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
        [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]
  if splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

theorem isPlainExpr_mkTagResultBody {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest) (hasFlagInput : Bool) :
    isPlainExpr (mkTagResultBody L sOut hasFlagInput) = true := by
  unfold mkTagResultBody
  have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
  have hRest := sOut.isPlain_wrap (.var "_c_rest") rfl
  cases splitTagToU32 <;> cases hasFlag <;> cases hasFlagInput <;>
    simp [isPlainExpr, isPlainList, hOk, hRest]

/-- Shared soundness proof for `mkTagResultBody` covering all 4 tag/u64 readers,
both `splitTagToU32` settings, and both `hasFlag` arities. -/
private theorem eval_mkTagResultBody_sound {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    {hasFlagInput : Bool} {locals : Environment F Nat}
    {ok : Bool} {flag v : Nat} {restBs : List UInt8} {restPtr r : SourceValue F} {h h' : Heap F}
    (hFlagZero : hasFlagInput = false → flag = 0)
    (hFlagLt : flag < 16) (hvLt : v < u64Limit)
    (hLookOk : locals.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)))
    (hLookFl : hasFlagInput = true →
      locals.find? (·.1 == "_c_flag") = some ("_c_flag", .field ((if ok then flag else 0 : Nat) : F)))
    (hLookLo : locals.find? (·.1 == "_c_lo") =
      some ("_c_lo", .field ((if ok then (split56 v).1 else 0 : Nat) : F)))
    (hLookHi : locals.find? (·.1 == "_c_hi") =
      some ("_c_hi", .field ((if ok then (split56 v).2 else 0 : Nat) : F)))
    (hLookRest : locals.find? (·.1 == "_c_rest") = some ("_c_rest", restPtr))
    (hRestStr : ByteStreamRel h restBs restPtr)
    (ev : EvalExpr world [] locals (mkTagResultBody L sOut hasFlagInput) h r h') :
    Heap.Extends h h' ∧
    TVR P cert (scanFeatures P) h' (.data dOut) (L.firVal sOut ok flag v restBs) r := by
  let loN := if ok then (tagLimbs splitTagToU32 v).1 else 0
  let hiN := if ok then (tagLimbs splitTagToU32 v).2 else 0
  let flN := if ok then flag else 0
  have hFlLt : flN < min bNum natLimit := by
    have hbn := L.hbNum
    have h32 : 16 < U32.base := by decide
    have h56 : 16 < natLimit := by decide
    cases splitTagToU32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbn <;>
      cases ok <;> simp only [flN, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hLoLt : loN < min bNum natLimit := by
    have hbn := L.hbNum
    have hsp := split56_to_u32_pair hvLt
    have h32 : U32.base < natLimit := by decide
    cases splitTagToU32 with
    | true =>
      simp only [↓reduceIte] at hbn
      cases ok with
      | false => simp only [loN, Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [loN, tagLimbs, ↓reduceIte]
        have hm : v % 4294967296 < U32.base := by unfold U32.base; exact Nat.mod_lt _ (by decide)
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbn
      cases ok with
      | false => simp only [loN, Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      | true =>
        simp only [loN, tagLimbs, Bool.false_eq_true, ↓reduceIte]
        have := hsp.1; omega
  have hHiLt : hiN < min bNum natLimit := by
    have hbn := L.hbNum
    have hsp := split56_to_u32_pair hvLt
    have h32 : U32.base < natLimit := by decide
    cases splitTagToU32 with
    | true =>
      simp only [↓reduceIte] at hbn
      cases ok with
      | false => simp only [hiN, Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [hiN, tagLimbs, ↓reduceIte]
        have hd : v / 4294967296 < U32.base := by unfold u64Limit U32.base at *; omega
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbn
      cases ok with
      | false => simp only [hiN, Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      | true =>
        simp only [hiN, tagLimbs, Bool.false_eq_true, ↓reduceIte]
        have := hsp.2.1; unfold natLimit at *; omega
  -- Helper proving the inner `mkOut` block once `(loVar, loN)` and `(hiVar, hiN)` are in `env`.
  have hMkOut : ∀ (env : Environment F Nat) (loVar hiVar : String),
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      env.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)) →
      (hasFlagInput = true → env.find? (·.1 == "_c_flag") = some ("_c_flag", .field (flN : F))) →
      env.find? (·.1 == loVar) = some (loVar, .field (loN : F)) →
      env.find? (·.1 == hiVar) = some (hiVar, .field (hiN : F)) →
      env.find? (·.1 == "_c_rest") = some ("_c_rest", restPtr) →
      EvalExpr world [] env
        (.letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
         .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
         if hasFlag then
           if hasFlagInput then
             .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
               [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
           else
             .letValue (.bind "_c_fl0") (.literal (0 : F)) <|
             .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
               [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
         else
           .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) h r h' →
      Heap.Extends h h' ∧
      TVR P cert (scanFeatures P) h' (.data dOut) (L.firVal sOut ok flag v restBs) r := by
    intro env loVar hiVar hLo1 hLo2 hLo3 hHi1 hHi2 hHi3 hEOk hEFl hELo hEHi hERest evOut
    obtain ⟨wOk, h1, evOk, evLetRest⟩ := evalExpr_let_bind_inv evOut
    obtain ⟨vOk1, hOk1, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hEOk evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wRest, h2, evRest, evBodyC⟩ := evalExpr_let_bind_inv evLetRest
    obtain ⟨sPtr, hR1, evVarRest, hWrapRest⟩ := sOut.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change env.find? _ = _; exact hERest) evVarRest
    obtain ⟨extRest, htvrRest⟩ := hWrapRest restBs hRestStr
    have htvrOk' := htvrOk.extend extRest
    have hFr := L.hFieldReps
    have hAr := L.arityEq
    cases hasFlag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evBodyC hFr hAr
      obtain ⟨sOk, sLo, sHi, sRest, hflEq, rOkEq, rLoEq, rHiEq, rRestEq⟩ := hFr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evBodyC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2 with | cons a3 t3 =>
      cases t3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
        (by simp [beq_false_of_ne hLo2.symm, beq_false_of_ne hLo1.symm, hELo]; rfl) a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
        (by simp [beq_false_of_ne hHi2.symm, beq_false_of_ne hHi1.symm, hEHi]; rfl) a2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
      have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut L.fl
          [L.okL.firBool ok, .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs]
          [wOk, .field (loN : F), .field (hiN : F), wRest] := by
        rw [hflEq]
        exact .consInline (by rw [rOkEq]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [rOkEq]; exact htvrOk') <|
          .consInline (by rw [rLoEq]; rfl) (by rw [rLoEq]; exact .nat hLoLt) <|
          .consInline (by rw [rHiEq]; rfl) (by rw [rHiEq]; exact .nat hHiLt) <|
          .consInline (by rw [rRestEq]; exact L.hRestNoPtr) (by rw [rRestEq]; exact htvrRest) .nil
      have htvr : TVR P cert (scanFeatures P) h2 (.data dOut)
          (.ctor cOut [L.okL.firBool ok, .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs])
          (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
            [wOk, .field (loN : F), .field (hiN : F), wRest]) :=
        .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
          (by simp [hAr]) (by simp [hflEq, hAr]) hFields
      exact ⟨extRest, by cases ok <;> simpa [ParseTagNLayout.firVal, loN, hiN] using htvr⟩
    | true =>
      simp only [↓reduceIte] at evBodyC hFr hAr
      obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, rOkEq, rFlEq, rLoEq, rHiEq, rRestEq⟩ := hFr
      have hMake5 : ∀ (wFl : SourceValue F), wFl = .field (flN : F) →
          TVR P cert (scanFeatures P) h2 (.data dOut)
            (L.firVal sOut ok flag v restBs)
            (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
              [wOk, wFl, .field (loN : F), .field (hiN : F), wRest]) := by
        intro wFl hwFl
        subst hwFl
        have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut L.fl
            [L.okL.firBool ok, .lit (.nat flN), .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs]
            [wOk, .field (flN : F), .field (loN : F), .field (hiN : F), wRest] := by
          rw [hflEq]
          exact .consInline (by rw [rOkEq]; exact L.okL.dataFieldNeedsPtr_false dOut)
            (by rw [rOkEq]; exact htvrOk') <|
            .consInline (by rw [rFlEq]; rfl) (by rw [rFlEq]; exact .nat hFlLt) <|
            .consInline (by rw [rLoEq]; rfl) (by rw [rLoEq]; exact .nat hLoLt) <|
            .consInline (by rw [rHiEq]; rfl) (by rw [rHiEq]; exact .nat hHiLt) <|
            .consInline (by rw [rRestEq]; exact L.hRestNoPtr) (by rw [rRestEq]; exact htvrRest) .nil
        have htvr : TVR P cert (scanFeatures P) h2 (.data dOut)
            (.ctor cOut [L.okL.firBool ok, .lit (.nat flN), .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs])
            (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
              [wOk, .field (flN : F), .field (loN : F), .field (hiN : F), wRest]) :=
          .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
            (by simp [hAr]) (by simp [hflEq, hAr]) hFields
        cases ok <;> simpa [ParseTagNLayout.firVal, flN, loN, hiN] using htvr
      cases hasFlagInput with
      | true =>
        simp only [↓reduceIte] at evBodyC
        obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evBodyC
        cases hargs with | cons a0 t0 =>
        cases t0 with | cons a1 t1 =>
        cases t1 with | cons a2 t2 =>
        cases t2 with | cons a3 t3 =>
        cases t3 with | cons a4 t4 =>
        cases t4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change env.find? _ = _; exact hEFl rfl) a1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hLo2.symm, beq_false_of_ne hLo1.symm, hELo]; rfl) a2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hHi2.symm, beq_false_of_ne hHi1.symm, hEHi]; rfl) a3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
        exact ⟨extRest, hMake5 _ rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at evBodyC
        have hfl0 : flN = 0 := by simp [flN, hFlagZero rfl]
        obtain ⟨wFl0, h3, evLit, evC⟩ := evalExpr_let_bind_inv evBodyC
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit
        obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
        cases hargs with | cons a0 t0 =>
        cases t0 with | cons a1 t1 =>
        cases t1 with | cons a2 t2 =>
        cases t2 with | cons a3 t3 =>
        cases t3 with | cons a4 t4 =>
        cases t4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hLo3.symm, beq_false_of_ne hLo2.symm,
            beq_false_of_ne hLo1.symm, hELo]; rfl) a2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hHi3.symm, beq_false_of_ne hHi2.symm,
            beq_false_of_ne hHi1.symm, hEHi]; rfl) a3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
        exact ⟨extRest, hMake5 _ (by simp [hfl0])⟩
  -- Dispatch on `splitTagToU32`
  unfold mkTagResultBody at ev
  cases splitTagToU32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ev
    exact hMkOut locals "_c_lo" "_c_hi" (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hLookOk hLookFl hLookLo hLookHi hLookRest ev
  | true =>
    simp only [↓reduceIte] at ev
    obtain ⟨vLo32, vHi32, hSplit, evSplit, evOut⟩ := evalExpr_let_tuple2_inv ev
    obtain ⟨a0, a1, _, _, evA0, evA1, calSplit⟩ := evalExpr_call2_inv evSplit
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookLo evA0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookHi evA1
    obtain ⟨rfl, lo56, hi8, hlo56, hhi8, heqLo, heqHi, hTup⟩ := hc.split_56_8_to_32_32 _ _ _ _ _ calSplit
    have hsp := split56_to_u32_pair hvLt
    have hLoInLt : (if ok then (split56 v).1 else 0) < natLimit := by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      · simpa using hsp.1
    have hHiInLt : (if ok then (split56 v).2 else 0) < natLimit := by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      · have := hsp.2.1; simp only [↓reduceIte]; unfold natLimit; omega
    have hLoId : lo56 = if ok then (split56 v).1 else 0 :=
      (fc.natCast_inj56 hLoInLt hlo56 (Value.field.inj heqLo)).symm
    have hHiId : hi8 = if ok then (split56 v).2 else 0 :=
      (fc.natCast_inj56 hHiInLt (by unfold natLimit; omega) (Value.field.inj heqHi)).symm
    have hSum : lo56 + natLimit * hi8 = if ok then v else 0 := by
      rw [hLoId, hHiId]
      cases ok
      · simp
      · simpa using hsp.2.2.1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨rfl, rfl⟩ := hTup
    have hLo32Eq : ((lo56 + natLimit * hi8) % 4294967296) = loN := by
      rw [hSum]; cases ok <;> simp [loN, tagLimbs]
    have hHi32Eq : ((lo56 + natLimit * hi8) / 4294967296) = hiN := by
      rw [hSum]; cases ok <;> simp [hiN, tagLimbs]
    rw [hLo32Eq, hHi32Eq] at evOut
    exact hMkOut
      (("_c_lo32", .field (loN : F)) :: ("_c_hi32", .field (hiN : F)) :: locals)
      "_c_lo32" "_c_hi32" (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by change locals.find? _ = _; exact hLookOk)
      (fun h => by change locals.find? _ = _; exact hLookFl h)
      rfl rfl
      (by change locals.find? _ = _; exact hLookRest) evOut

/-! ### 3.2 `ixvm.codec.read_tag0` (`IxCodec::read_tag0`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag0` (works for both `Bytes::Stream` and `DataByteList`,
and both `splitTagToU32 = true` and `false`). -/
theorem codecPrim_read_tag0_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN0 bs with
            | some (val, restBs) => L.firVal sOut true 0 val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple4_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag0 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN0 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun _ => rfl) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := 0)
        (v := val) (fun _ => rfl) (by decide) hvLt
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true 0 val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag0` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag0_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.3 `ixvm.codec.read_tag2` (`IxCodec::read_tag2`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag2`. -/
theorem codecPrim_read_tag2_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN2 bs with
            | some (fl, val, restBs) => L.firVal sOut true fl val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vFl, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple5_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag2 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN2 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun h => by cases h) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨fl, val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hFlLt, hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := fl)
        (v := val) (fun h => by cases h) (by omega) hvLt
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true fl val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag2` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag2_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag2_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.4 `ixvm.codec.read_tag4` (`IxCodec::read_tag4`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag4`. -/
theorem codecPrim_read_tag4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN4 bs with
            | some (fl, val, restBs) => L.firVal sOut true fl val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vFl, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple5_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag4 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN4 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun h => by cases h) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨fl, val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hFlLt, hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := fl)
        (v := val) (fun h => by cases h) hFlLt hvLt
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true fl val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag4` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.5 `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`) -/

/-- `ChipSpec` for `ixvm.codec.read_u64_le`. -/
theorem codecPrim_read_u64_le_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match decodeU64LE n bs with
            | some (val, restBs) => L.firVal sOut true 0 val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple4_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calU64⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_u64_le n bs sPtr hS1 _ h1 hnLt hStr calU64
    rw [hRet]
    cases hD : decodeU64LE n bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun _ => rfl) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := 0)
        (v := val) (fun _ => rfl) (by decide) hvLt
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true 0 val restBs, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_u64_le` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_u64_le_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_u64_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.6 `ixvm.codec.read_addr32` (`IxCodec::read_addr32`) -/

/-- Shape layout for `ParseAddrWords` (`(ok, addr, rest)` with unboxed 8-word `DigestWords`). -/
structure ParseAddrWordsLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk : Rep) (dWords : Nat) (cWords : CtorInfo) (idxW : Nat) (eW : IxCC.Lam.CtorInfo)
    (bW : Nat) (rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sWords : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  wordsL : DigestWordsLayout P cert dWords cWords idxW eW bW
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hWordsNoPtr : dataIsPtr P cert (scanFeatures P) dWords = false
  hWordsFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut (.data dWords) = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sWords, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 3
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hWordsRep : repOf P cert (scanFeatures P) sWords = .data dWords
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- Expression wrapping `_c_ws` (`[Field; 8]`) into an unboxed `DigestWords` struct,
matching `CodecPrimLink.wrapWords8E`. -/
def wrapWords8Body (dWords : Nat) (ctorW : String) (wsVar : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "_c_w0") (.index (.var wsVar) 0) <|
  .letValue (.bind "_c_w1") (.index (.var wsVar) 1) <|
  .letValue (.bind "_c_w2") (.index (.var wsVar) 2) <|
  .letValue (.bind "_c_w3") (.index (.var wsVar) 3) <|
  .letValue (.bind "_c_w4") (.index (.var wsVar) 4) <|
  .letValue (.bind "_c_w5") (.index (.var wsVar) 5) <|
  .letValue (.bind "_c_w6") (.index (.var wsVar) 6) <|
  .letValue (.bind "_c_w7") (.index (.var wsVar) 7) <|
  .construct (dataQName dWords) (some []) ctorW
    [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
     .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"]

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_wrapWords8Body (dWords : Nat) (ctorW wsVar : String) :
    isPlainExpr (wrapWords8Body (F := F) dWords ctorW wsVar) = true := by
  simp [wrapWords8Body, isPlainExpr, isPlainList]

private theorem eval_wrapWords8Body_sound {world : World F} {locals : Environment F Nat}
    {dWords : Nat} {ctorW : String} {ns : List Nat} {h h' : Heap F} {r : SourceValue F}
    (hlen : ns.length = 8)
    (hLook : locals.find? (·.1 == "_c_ws") =
      some ("_c_ws", .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))))
    (ev : EvalExpr world [] locals (wrapWords8Body dWords ctorW "_c_ws") h r h') :
    h' = h ∧ r = .construct (dataQName dWords) ctorW
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  unfold wrapWords8Body at ev
  obtain ⟨v0, _, e0, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV0, hp0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLook evV0
  simp only [projectValue, List.map_cons, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hp0
  subst hp0
  obtain ⟨v1, _, e1, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV1, hp1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV1
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp1
  subst hp1
  obtain ⟨v2, _, e2, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV2, hp2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV2
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp2
  subst hp2
  obtain ⟨v3, _, e3, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV3, hp3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV3
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp3
  subst hp3
  obtain ⟨v4, _, e4, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV4, hp4⟩ := evalExpr_index_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV4
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp4
  subst hp4
  obtain ⟨v5, _, e5, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV5, hp5⟩ := evalExpr_index_inv e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV5
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp5
  subst hp5
  obtain ⟨v6, _, e6, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV6, hp6⟩ := evalExpr_index_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV6
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp6
  subst hp6
  obtain ⟨v7, _, e7, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV7, hp7⟩ := evalExpr_index_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV7
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp7
  subst hp7
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1 with | cons a2 t2 =>
  cases t2 with | cons a3 t3 =>
  cases t3 with | cons a4 t4 =>
  cases t4 with | cons a5 t5 =>
  cases t5 with | cons a6 t6 =>
  cases t6 with | cons a7 t7 =>
  cases t7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a7
  exact ⟨rfl, rfl⟩

/-- `ChipSpec` for `ixvm.codec.read_addr32`. -/
theorem codecPrim_read_addr32_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx dWords idxW bW : Nat} {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeAddr32 bs with
            | some (ws, restBs) =>
              .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hRest := sOut.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, isPlainExpr_wrapWords8Body, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vWs, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple3_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calAddr⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_addr32 bs sPtr h0 _ h1 hStr calAddr
    -- Shared post-call assembly for both `some` and `none`
    have hBuild : ∀ (ok : Bool) (ns : List Nat) (restBs : List UInt8) (restPtr : SourceValue F),
        ns.length = 8 → (∀ x ∈ ns, x < U32.base) →
        vOk = .field (if ok then (1 : F) else 0) →
        vWs = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) →
        vRest = restPtr → ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, firDigestWordsNat cWords ns, sOut.firOut restBs]) r := by
      intro ok ns restBs restPtr hlen hlt hvOk hvWs hvRest hRStr
      subst hvOk; subst hvWs; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wWs, _, evWs, evPost3⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨rfl, rfl⟩ := eval_wrapWords8Body_sound hlen rfl evWs
      obtain ⟨wRest, hRestH, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sOut.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨extRest, htvrRest⟩ := hWrapRest restBs hRStr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
      have htvrWs := TVR_firDigestWordsNat_unboxed L.wordsL L.hWordsNoPtr hRestH hlen hlt
      have hFields : TVRDataFields P cert (scanFeatures P) hRestH dOut [L.sOk, L.sWords, L.sRest]
          [L.okL.firBool ok, firDigestWordsNat cWords ns, sOut.firOut restBs]
          [wOk, .construct (dataQName dWords) (ctorNameOf idxW cWords.key)
            (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)), wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend extRest) <|
        .consInline (by rw [L.hWordsRep]; exact L.hWordsFieldNoPtr)
          (by rw [L.hWordsRep]; exact htvrWs) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : decodeAddr32 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨hvOk, hvWs, hvRest⟩ := hDec
      have hRep0 : List.replicate 8 (Value.field (0 : F) : SourceValue F) =
          (List.replicate 8 0).map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by simp
      rw [hRep0] at hvWs
      exact ⟨_, ⟨v0, bs, rfl, hfb, by simp [hD]⟩,
        hBuild false (List.replicate 8 0) bs sPtr (by simp)
          (fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; unfold U32.base; omega)
          hvOk hvWs hvRest hStr⟩
    | some p =>
      rcases p with ⟨wsN, restBs⟩
      rw [hD] at hDec
      obtain ⟨hlen, hlt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvWs, hvRest⟩ := hTup
      have hvWs' : vWs = .tuple (wsN.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
        rw [hvWs]; congr 1
        clear hvOk hvWs hvRest hRestStr hD hlen hlt
        induction wsN with
        | nil => rfl
        | cons _ _ ih => simp at ih ⊢; exact ih
      exact ⟨_, ⟨v0, bs, rfl, hfb, by simp [hD]⟩,
        hBuild true wsN restBs restPtr hlen (fun x hx => by unfold U32.base; exact hlt x hx)
          hvOk hvWs' hvRest hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_addr32` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_addr32_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx dWords idxW bW : Nat} {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_addr32_chipSpec (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.7 `ixvm.codec.read_bytes_slice` (`IxCodec::read_bytes_slice`) -/

/-- Shape layout for `ParseBytes` (`(ok, slice, rest)`). -/
structure ParseBytesLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk rSlice rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sSlice : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hSliceFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rSlice = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sSlice, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 3
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hSliceRep : repOf P cert (scanFeatures P) sSlice = rSlice
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- `ChipSpec` for `ixvm.codec.read_bytes_slice`. -/
theorem codecPrim_read_bytes_slice_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rSlice rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sSlice : StreamOutBridge P cert world rSlice)
    (sRest : StreamOutBridge P cert world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match takeBytesSlice n bs with
            | some (slBs, restBs) =>
              .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hSl := sSlice.isPlain_wrap (.var "_c_sl") rfl
      have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hSl, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vSl, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple3_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calSlice⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨ext1, hDec⟩ := hc.read_bytes_slice n bs sPtr hS1 _ h1 hnLt hStr calSlice
    have hBuild : ∀ (ok : Bool) (slBs restBs : List UInt8) (slPtr restPtr : SourceValue F),
        vOk = .field (if ok then (1 : F) else 0) → vSl = slPtr → vRest = restPtr →
        ByteStreamRel h1 slBs slPtr → ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs]) r := by
      intro ok slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr
      subst hvOk; subst hvSl; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wSl, h2, evSl, evPost3⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨_, _, evVarSl, hWrapSl⟩ := sSlice.eval_wrap _ _ evSl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarSl
      obtain ⟨ext2, htvrSl⟩ := hWrapSl slBs hSlStr
      obtain ⟨wRest, h3, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨ext3, htvrRest⟩ := hWrapRest restBs (ByteStreamRel.mono ext2 hRestStr)
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
      have hFields : TVRDataFields P cert (scanFeatures P) h3 dOut [L.sOk, L.sSlice, L.sRest]
          [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs] [wOk, wSl, wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend (ext2.trans ext3)) <|
        .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr)
          (by rw [L.hSliceRep]; exact htvrSl.extend ext3) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : takeBytesSlice n bs with
    | none =>
      rw [hD] at hDec
      obtain ⟨emptyPtr, hEmptyStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild false [] bs emptyPtr sPtr hvOk hvSl hvRest hEmptyStr (ByteStreamRel.mono ext1 hStr)⟩
    | some p =>
      rcases p with ⟨slBs, restBs⟩
      rw [hD] at hDec
      obtain ⟨slPtr, restPtr, hSlStr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild true slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_bytes_slice` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_bytes_slice_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat}
    {rIn rOk rSlice rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_bytes_slice_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sSlice sRest L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.8 `ixvm.codec.skip_bytes_n` (`IxCodec::skip_bytes_n`) -/

/-- Shape layout for `SkipRes` (`(ok, rest)`). -/
structure SkipResLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 2
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- `ChipSpec` for `ixvm.codec.skip_bytes_n`. -/
theorem codecPrim_skip_bytes_n_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sRest : StreamOutBridge P cert world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match skipBytesN n bs with
            | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
            | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple2_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calSkip⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.skip_bytes_n n bs sPtr hS1 _ h1 hnLt hStr calSkip
    have hBuild : ∀ (ok : Bool) (restBs : List UInt8) (restPtr : SourceValue F),
        vOk = .field (if ok then (1 : F) else 0) → vRest = restPtr →
        ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, sRest.firOut restBs]) r := by
      intro ok restBs restPtr hvOk hvRest hRStr
      subst hvOk; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wRest, h2, evRest, evC⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨ext2, htvrRest⟩ := hWrapRest restBs hRStr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut [L.sOk, L.sRest]
          [L.okL.firBool ok, sRest.firOut restBs] [wOk, wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend ext2) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : skipBytesN n bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨hvOk, hvRest⟩ := hDec
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild false bs sPtr hvOk hvRest hStr⟩
    | some restBs =>
      rw [hD] at hDec
      obtain ⟨restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild true restBs restPtr hvOk hvRest hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.skip_bytes_n` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_skip_bytes_n_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_skip_bytes_n_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sRest L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.9 `ixvm.codec.write_u32_le`, `write_tag0`, and `write_tag4` -/

/-- `ChipSpec` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`). -/
theorem codecPrim_write_u32_le_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip wNm tNm : String} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        n < 4294967296 ∧ vs = [.lit (.nat n), vTail] ∧ sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeU32LE n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrW t1 =>
    cases t1 with | @cons _ _ vT _ _ _ htvrT t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrW
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vw, tPtr, hW1, hT1, evW, evUnwrap, cal⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evW
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hwt]) htvrT evUnwrap
    obtain ⟨n', hn'Lt, heqF, _, hOutStr⟩ := hc.write_u32_le tailBs _ tPtr hT1 sPtr h1 hTailStr cal
    have hnEq : n = n' :=
      fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj heqF)
    subst hnEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeU32LE n ++ tailBs), ⟨n, vT, tailBs, hn'Lt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_u32_le` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_u32_le_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip wNm tNm : String} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_u32_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hwt hwf hParam hRet)
    (fun _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vT tailBs hnLt hfb)
    hRed

/-- `ChipSpec` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`). -/
theorem codecPrim_write_tag0_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip vNm tNm : String} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vTail] ∧ sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeTagN0 n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrV t1 =>
    cases t1 with | @cons _ _ vT _ _ _ htvrT t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrV
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vv, tPtr, hV1, hT1, evV, evUnwrap, cal⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evV
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hvt]) htvrT evUnwrap
    obtain ⟨n', hn'Lt, heqF, _, hOutStr⟩ := hc.write_tag0 tailBs _ tPtr hT1 sPtr h1 hTailStr cal
    have hnEq : n = n' := fc.natCast_inj56 hnLt hn'Lt (Value.field.inj heqF)
    subst hnEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeTagN0 n ++ tailBs), ⟨n, vT, tailBs, hnLt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_tag0` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_tag0_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip vNm tNm : String} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hvt hwf hParam hRet)
    (fun _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vT tailBs hnLt hfb)
    hRed

/-- `ChipSpec` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`). -/
theorem codecPrim_write_tag4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip fNm vNm tNm : String} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        fl < 16 ∧ n < natLimit ∧ vs = [.lit (.nat fl), .lit (.nat n), vTail] ∧
        sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeTagN4 fl n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrF t1 =>
    cases t1 with | @cons _ _ _ _ _ _ htvrV t2 =>
    cases t2 with | @cons _ _ vT _ _ _ htvrT t3 =>
    cases t3
    obtain ⟨fl, _, hflLt, rfl, rfl⟩ := TVR_nat_inv htvrF
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrV
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hfv, hft⟩, hvt, _⟩ := hNodup
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vf, vv, tPtr, _, _, hT1, evF, evV, evUnwrap, cal⟩ := evalExpr_call3_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evF
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [beq_false_of_ne hfv]; rfl) evV
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hft, beq_false_of_ne hvt]) htvrT evUnwrap
    obtain ⟨fl', n', hfl'Lt, hn'Lt, heqFl, heqV, _, hOutStr⟩ :=
      hc.write_tag4 tailBs _ _ tPtr hT1 sPtr h1 hTailStr cal
    have hFlEq : fl = fl' :=
      fc.natCast_inj56 hflLt (by unfold natLimit; omega) (Value.field.inj heqFl)
    have hNEq : n = n' := fc.natCast_inj56 hnLt hn'Lt (Value.field.inj heqV)
    subst hFlEq; subst hNEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeTagN4 fl n ++ tailBs),
      ⟨fl, n, vT, tailBs, hfl'Lt, hnLt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_tag4` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_tag4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat fl), .lit (.nat n), vTail] =
        .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk)
      sIn sOut hNodup hwf hParam hRet)
    (fun _ _ ⟨fl, n, vT, tailBs, hflLt, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody fl n vT tailBs hflLt hnLt hfb)
    hRed

end CodecPrimInstantiation


end IxCC.AiurBackend.CodecBytesBoundSound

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
open IxCC.AiurBackend.BytesPrimSpec
  (BytesPrimContracts checkBytesPrimWorld digestWordsVal
   words8ToDigest64 words32ToBlock128 digest64LoWords digest64HiWords)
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

open private bpNames_nodup find?_zip_append_getElem evalExpr_var_eq evalArgs_vars_eq isPlainList_vars from IxCCAiur.CodecBytesBoundCore

/-! ## Section 2: `BytesPrim` `ChipSpec` & `BoundSound` (All 7 Live `IxVM` Bindings) -/

section BytesPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Helper: lookup a variable `nm` behind a single `_bp_<pfx>_0..7` prefix block. -/
private theorem find?_behind_bp {pfx nm : String} {ns : List Nat} {locals : Environment F Nat}
    (hFresh : nm ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}") :
    ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find? (·.1 == nm) =
    locals.find? (·.1 == nm) := by
  rw [List.find?_append]
  have hNone : (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))).find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hfst : p.1 ∈ (List.range 8).map fun i => s!"_bp_{pfx}_{i}" := (List.of_mem_zip hp).1
    simp only [beq_iff_eq]
    intro heq; subst heq; exact hFresh hfst
  rw [hNone, Option.none_or]

/-- Helper: evaluate `.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)` in an
environment whose front binds those 8 names to `ns.map (.field ·)`. -/
private theorem evalExpr_bpArray_front {world : World F} {locals : Environment F Nat}
    {pfx : String} {ns : List Nat} (hlen : ns.length = 8) {v : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world []
      ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)
      (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) h v h') :
    v = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  cases ev with
  | array hargs =>
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq
      (expected := ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))
      (by simp [hlen]) (fun i hi =>
        find?_zip_append_getElem (bpNames_nodup pfx) (by simp [hlen]) i hi) hargs
    exact ⟨rfl, rfl⟩

/-- Helper: evaluate `.array` for `pfx1` behind an outer binding of `pfx2` with disjoint names. -/
private theorem evalExpr_bpArray_behind {world : World F} {locals : Environment F Nat}
    {pfx1 pfx2 : String}
    (hdisj : ∀ j < 8, ∀ k < 8, s!"_bp_{pfx2}_{j}" ≠ s!"_bp_{pfx1}_{k}")
    {ns1 ns2 : List Nat} (hlen1 : ns1.length = 8) (_hlen2 : ns2.length = 8)
    {v : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world []
      ((((List.range 8).map fun i => s!"_bp_{pfx2}_{i}").zip
        (ns2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
       ((((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").zip
        (ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals))
      (.array (((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").map .var)) h v h') :
    v = .tuple (ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  cases ev with
  | array hargs =>
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq
      (expected := ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))
      (by simp [hlen1]) (fun i hi => by
        have hi8 : i < 8 := by simpa using hi
        have hFresh : (((List.range 8).map fun k => s!"_bp_{pfx1}_{k}")[i]'hi) ∉
            (List.range 8).map fun j => s!"_bp_{pfx2}_{j}" := by
          intro hmem
          obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
          have hj8 : j < 8 := List.mem_range.mp hj
          simp only [List.getElem_map, List.getElem_range] at heq
          exact hdisj j hj8 i hi8 heq
        rw [find?_behind_bp hFresh]
        exact find?_zip_append_getElem (bpNames_nodup pfx1) (by simp [hlen1]) i hi) hargs
    exact ⟨rfl, rfl⟩

/-! ### 2.1 `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`) -/

/-- Adapter body for `BytesPrim::digest_words_eq` matching `BytesPrimLink.bytesPrimOpBody`. -/
def bytesDigestWordsEqBody {P : Program} {cert : ShapeCert} {rBool : Rep}
    (LBool : BoolOutLayout P cert rBool) (dIn : Nat) (ctorNm : String) (boxed : Bool)
    (aNm bNm : String) : Aiur.Generic.Expr F :=
  LBool.wrapExpr <|
    unpackDigestWordsBody dIn ctorNm boxed "a" (.var aNm) fun ea =>
    unpackDigestWordsBody dIn ctorNm boxed "b" (.var bNm) fun eb =>
    .call "BytesPrim::digest_words_eq" (some []) [ea, eb]

/-- `ChipSpec` for `ixvm.bytes.digest_words_eq` over `BytesPrimContracts`. -/
theorem bytesPrim_digest_words_eq_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip aNm bNm : String} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cA cB : CtorInfo) (nsA nsB : List Nat),
        cA.key = cIn.key ∧ cB.key = cIn.key ∧ nsA.length = 8 ∧ nsB.length = 8 ∧
        (∀ x ∈ nsA, x < min b natLimit) ∧ (∀ x ∈ nsB, x < min b natLimit) ∧
        vs = [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] ∧
        v = LBool.firBool (decide (nsA = nsB))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vA _ wA _ htvrA t1 =>
    cases t1 with | @cons _ _ vB _ wB _ htvrB t2 =>
    cases t2
    have hplain : isPlainExpr (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm) = true :=
      LBool.isPlain_wrapExpr <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ea hea =>
        isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun eb heb => by
          simp [isPlainExpr, isPlainList, hea, heb]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    unfold bytesDigestWordsEqBody at evBody
    obtain ⟨v1, h1, evU, hWrap⟩ := LBool.eval_wrapExpr_inv evBody
    obtain ⟨cA, nsA, hkA, hlenA, hltA, rfl, evU2⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvrA evU
    have hLookB : ((((List.range 8).map fun i => s!"_bp_{"a"}_{i}").zip
        (nsA.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(aNm, wA), (bNm, wB)]).find?
        (·.1 == bNm) = some (bNm, wB) := by
      rw [find?_behind_bp hbFresh]; simp [beq_false_of_ne hab]
    obtain ⟨cB, nsB, hkB, hlenB, hltB, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay hLookB htvrB evU2
    obtain ⟨va, vb, hA1, hB1, evEa, evEb, calEq⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_behind (pfx1 := "a") (pfx2 := "b")
      (fun j hj k hk => by interval_cases j <;> interval_cases k <;> decide) hlenA hlenB evEa
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenB evEb
    let vecA : Vector F 8 := ⟨(nsA.map fun (n : Nat) => (n : F)).toArray, by simp [hlenA]⟩
    let vecB : Vector F 8 := ⟨(nsB.map fun (n : Nat) => (n : F)).toArray, by simp [hlenB]⟩
    have hMapA : vecA.toList.map (Value.field : F → SourceValue F) =
        nsA.map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by
      simp [vecA]
    have hMapB : vecB.toList.map (Value.field : F → SourceValue F) =
        nsB.map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by
      simp [vecB]
    rw [← hMapA, ← hMapB] at calEq
    obtain ⟨rfl, rfl⟩ := hc.digest_words_eq calEq
    have hIff : (vecA = vecB) ↔ (nsA = nsB) := by
      constructor
      · intro heq
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have hgi : vecA.toList[i]? = vecB.toList[i]? := by rw [heq]
        simp [vecA, vecB, hi1, hi2] at hgi
        exact fc.natCast_inj56
          (lt_of_lt_of_le (hltA nsA[i] (List.getElem_mem hi1)) (Nat.min_le_right _ _))
          (lt_of_lt_of_le (hltB nsB[i] (List.getElem_mem hi2)) (Nat.min_le_right _ _)) hgi
      · intro heq; subst heq; rfl
    have hv1 : (Value.field (if vecA = vecB then (1 : F) else 0) : SourceValue F) =
        .field (if decide (nsA = nsB) then (1 : F) else 0) := by
      by_cases hEq : nsA = nsB
      · simp [hEq, hIff.mpr hEq]
      · have hVec : vecA ≠ vecB := fun h => hEq (hIff.mp h)
        simp [hEq, hVec]
    obtain ⟨_, htvrOut⟩ := hWrap (decide (nsA = nsB)) hv1
    rw [hRet]
    exact ⟨LBool.firBool (decide (nsA = nsB)),
      ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.digest_words_eq` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_digest_words_eq_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip aNm bNm : String} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm) (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn s.world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
        .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_digest_words_eq_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay LBool hab hbFresh hwf hParam hRet)
    (fun _ _ ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody cA cB nsA nsB hkA hkB hlenA hlenB hltA hltB)
    hRed

/-! ### 2.2 `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`) -/

/-- `ChipSpec` for `ixvm.bytes.byte_crumbs4` (supports both `.w8` and `.nat bIn` inputs). -/
theorem bytesPrim_byte_crumbs4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ n : Nat, n < 256 ∧ vs = [.lit (.nat n)] ∧
        v = firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 rest =>
    cases rest
    have hInNat : ∃ n0 : Nat, n0 < natLimit ∧ v0 = .lit (.nat n0) ∧ w0 = .field (n0 : F) := by
      rcases hIn with rfl | ⟨_, rfl⟩
      · obtain ⟨n0, hlt, rfl, rfl⟩ := TVR_w8_inv htvr0
        exact ⟨n0, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n0, _, hlt, rfl, rfl⟩ := TVR_nat_inv htvr0
        exact ⟨n0, hlt, rfl, rfl⟩
    obtain ⟨n0, hn0Lt, rfl, rfl⟩ := hInNat
    have hplain : isPlainExpr (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])) = true :=
      isPlainExpr_wrapQuadBody _ _ _ (by simp [isPlainExpr, isPlainList])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨q0, q1, q2, q3, h1, evCal, hWrap⟩ := eval_wrapQuadBody_inv hlay evBody
    obtain ⟨va, _, evV, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evV
    obtain ⟨rfl, n1, hn1Lt, heqF, hTup⟩ := hc.byte_crumbs4 cal
    have hnEq : n0 = n1 :=
      fc.natCast_inj56 hn0Lt (by unfold natLimit; omega) (Value.field.inj heqF)
    subst hnEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hTup
    obtain ⟨_, htvrOut⟩ := hWrap (n0 % 4) ((n0 / 4) % 4) ((n0 / 16) % 4) ((n0 / 64) % 4)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hq0 hq1 hq2 hq3
    rw [hRet]
    exact ⟨firQuad4 cOut (n0 % 4) ((n0 / 4) % 4) ((n0 / 16) % 4) ((n0 / 64) % 4),
      ⟨n0, hn1Lt, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.byte_crumbs4` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_byte_crumbs4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn s.world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ n, n < 256 →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n)] =
        .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_byte_crumbs4_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay hIn hwf hParam hRet)
    (fun _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody n hn)
    hRed

/-! ### 2.3 `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`) -/

/-- `ChipSpec` for `ixvm.bytes.digest_to_stream` (parametric over `StreamOutBridge`). -/
theorem bytesPrim_digest_to_stream_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip argNm : String} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert world rOut)
    (hwf : WorldHasFn world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        v = sOut.firOut (Blake3.Pure.cvBytes ws).toList) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | cons htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]) = true :=
      sOut.isPlain_wrap _ <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed => by
        simp [isPlainExpr, isPlainList, hed]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evU, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvr0 evU
    obtain ⟨vd, h1', evEd, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨_, ws, hdw, hbs⟩ := hc.digest_to_stream cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ hbs
    rw [hRet]
    exact ⟨sOut.firOut (Blake3.Pure.cvBytes ws).toList, ⟨c', ws, hk, by rw [hnsEq], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.digest_to_stream` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_digest_to_stream_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_digest_to_stream_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sOut hwf hParam hRet)
    (fun _ _ ⟨c', ws, hk, hvs, hv⟩ => by subst hvs; subst hv; exact hBody c' ws hk)
    hRed

/-! ### 2.4 `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`) -/

/-- `ChipSpec` for `ixvm.bytes.prepend_digest` (parametric over `StreamInBridge` & `StreamOutBridge`). -/
theorem bytesPrim_prepend_digest_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip dNm tNm : String} {rTail rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert world rTail)
    (sOut : StreamOutBridge P cert world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val)
          (tailBs : List UInt8),
        c'.key = cIn.key ∧ sIn.firBytes vTail tailBs ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] ∧
        v = sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wD _ htvrD t1 =>
    cases t1 with | @cons _ _ vT _ wT _ htvrT t2 =>
    cases t2
    have hplain : isPlainExpr (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]) = true :=
      sOut.isPlain_wrap _ <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed => by
        simp [isPlainExpr, isPlainList, hed, sIn.isPlain_unwrap]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evU, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvrD evU
    obtain ⟨vd, vt, hD1, hT1, evEd, evEt, cal⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    have hLookT : ((((List.range 8).map fun i => s!"_bp_{"d"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(dNm, wD), (tNm, wT)]).find?
        (·.1 == tNm) = some (tNm, wT) := by
      rw [find?_behind_bp htFresh]; simp [beq_false_of_ne hdt]
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _ hLookT htvrT evEt
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨_, ws, hdw, hbs⟩ := hc.prepend_digest hTailStr cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ hbs
    rw [hRet]
    exact ⟨sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs),
      ⟨c', ws, vT, tailBs, hk, hfb, by rw [hnsEq], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.prepend_digest` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_prepend_digest_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip dNm tNm : String} {rTail rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm) (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
        .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_prepend_digest_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sIn sOut hdt htFresh hwf hParam hRet)
    (fun _ _ ⟨c', ws, vT, tailBs, hk, hfb, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody c' ws vT tailBs hk hfb)
    hRed

/-! ### 2.5 `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`) -/

/-- `ChipSpec` for `blake3.hash_leaf33` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_leaf33_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip dNm : String}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | cons htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed =>
        isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, hed])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hIn (by simp) htvr0 evBody
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨vd, h1', evEd, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨rfl, ws, hdw, rfl, hdig⟩ := hc.blake3_hash_leaf33 cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)),
      ⟨c', ws, hk, by rw [hnsEq], rfl, hdig⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_leaf33` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_leaf33_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip dNm : String}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_leaf33_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hwf hParam hRet)
    (fun _ _ ⟨c', ws, hk, hvs, hv, _⟩ => by subst hvs; subst hv; exact hBody c' ws hk)
    hRed

/-! ### 2.6 `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`) -/

/-- `ChipSpec` for `blake3.hash_node65` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_node65_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip lNm rNm : String}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
        cL'.key = cL.key ∧ cR'.key = cR.key ∧
        vs = [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
              firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] ∧
        let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wL _ htvrL t1 =>
    cases t1 with | @cons _ _ _ _ wR _ htvrR t2 =>
    cases t2
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun el hel =>
        isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun er her =>
          isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, hel, her])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨cL', nsL, hkL, hlenL, hltL, rfl, evU2⟩ :=
      eval_unpackDigestWordsBody_inv hL (by simp) htvrL evBody
    have hLookR : ((((List.range 8).map fun i => s!"_bp_{"l"}_{i}").zip
        (nsL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(lNm, wL), (rNm, wR)]).find?
        (·.1 == rNm) = some (rNm, wR) := by
      rw [find?_behind_bp hrFresh]; simp [beq_false_of_ne hlr]
    obtain ⟨cR', nsR, hkR, hlenR, hltR, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hR hLookR htvrR evU2
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨vl, vr, hL1, hR1, evEl, evEr, cal⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_behind (pfx1 := "l") (pfx2 := "r")
      (fun j hj k hk => by interval_cases j <;> interval_cases k <;> decide) hlenL hlenR evEl
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenR evEr
    rcases nsL with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenL; done)
    rcases nsR with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenR; done)
    obtain ⟨rfl, wsL, wsR, hdwL, hdwR, rfl, hdig⟩ := hc.blake3_hash_node65 cal
    have hnsLEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hltL x hx) (Nat.min_le_right _ _)) hdwL
    have hnsREq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hltR x hx) (Nat.min_le_right _ _)) hdwR
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))),
      ⟨cL', cR', wsL, wsR, hkL, hkR, by rw [hnsLEq, hnsREq], rfl, hdig⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_node65` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_node65_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip lNm rNm : String}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm) (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, IxCC.Fir.run P k g
        [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
         firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
          ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_node65_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hL hR hOut hlr hrFresh hwf hParam hRet)
    (fun _ _ ⟨cL', cR', wsL, wsR, hkL, hkR, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody cL' cR' wsL wsR hkL hkR)
    hRed

/-! ### 2.7 `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`) -/

/-- `ChipSpec` for `blake3.hash_proj` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_proj_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip tbNm iNm hcNm cNm bNm : String} {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
              .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
              firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        let bs := if hasCidx
          then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
          else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrTb t1 =>
    cases t1 with | @cons _ _ _ _ _ _ htvrI t2 =>
    cases t2 with | @cons _ _ _ _ _ _ htvrHc t3 =>
    cases t3 with | @cons _ _ _ _ _ _ htvrC t4 =>
    cases t4 with | @cons _ _ _ _ wB _ htvrB t5 =>
    cases t5
    have invByte : ∀ {rX : Rep} {vX : IxCC.Fir.Val} {wX : SourceValue F},
        (rX = .w8 ∨ ∃ b0, rX = .nat b0) → TVR P cert (scanFeatures P) h rX vX wX →
        ∃ n : Nat, n < natLimit ∧ vX = .lit (.nat n) ∧ wX = .field (n : F) := by
      intro rX vX wX hR hT
      rcases hR with rfl | ⟨_, rfl⟩
      · obtain ⟨n, hlt, rfl, rfl⟩ := TVR_w8_inv hT; exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n, _, hlt, rfl, rfl⟩ := TVR_nat_inv hT; exact ⟨n, hlt, rfl, rfl⟩
    obtain ⟨nTb, hnTb, rfl, rfl⟩ := invByte hRepTb htvrTb
    obtain ⟨nI, hnI, rfl, rfl⟩ := invByte hRepI htvrI
    obtain ⟨_, rfl⟩ := hRepHc
    obtain ⟨nHc, _, hnHc, rfl, rfl⟩ := TVR_nat_inv htvrHc
    obtain ⟨nC, hnC, rfl, rfl⟩ := invByte hRepC htvrC
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hTbI, hTbHc, hTbC, hTbB⟩, ⟨hIHc, hIC, hIB⟩, ⟨hHcC, hHcB⟩, hCB, _⟩ := hNodup
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun eb heb =>
        isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, heb])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    have hLookB : ([(tbNm, (Value.field (nTb : F) : SourceValue F)), (iNm, .field (nI : F)),
        (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == bNm) =
        some (bNm, wB) := by
      simp [beq_false_of_ne hTbB, beq_false_of_ne hIB, beq_false_of_ne hHcB, beq_false_of_ne hCB]
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hIn hLookB htvrB evBody
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨v0, v1, v2, v3, v4, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, cal⟩ :=
      evalExpr_call5_inv evCal
    have hL0 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == tbNm) =
        some (tbNm, .field (nTb : F)) := by
      rw [find?_behind_bp (hFresh tbNm (by simp))]; simp
    have hL1 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == iNm) =
        some (iNm, .field (nI : F)) := by
      rw [find?_behind_bp (hFresh iNm (by simp))]; simp [beq_false_of_ne hTbI]
    have hL2 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == hcNm) =
        some (hcNm, .field (nHc : F)) := by
      rw [find?_behind_bp (hFresh hcNm (by simp))]; simp [beq_false_of_ne hTbHc, beq_false_of_ne hIHc]
    have hL3 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == cNm) =
        some (cNm, .field (nC : F)) := by
      rw [find?_behind_bp (hFresh cNm (by simp))]
      simp [beq_false_of_ne hTbC, beq_false_of_ne hIC, beq_false_of_ne hHcC]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL0 ev0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL2 ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL3 ev3
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen ev4
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨rfl, tb, ib, cb, hasCidx, ws, hEqTb, hEqI, hEqC, hEqHc, hdw, rfl, hdig⟩ :=
      hc.blake3_hash_proj cal
    have hTbEq : nTb = tb.toNat :=
      fc.natCast_inj56 hnTb (by have := tb.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqTb)
    have hIEq : nI = ib.toNat :=
      fc.natCast_inj56 hnI (by have := ib.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqI)
    have hCEq : nC = cb.toNat :=
      fc.natCast_inj56 hnC (by have := cb.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqC)
    have hHcEq : nHc = (if hasCidx then 1 else 0) := by
      have hCast : ((if hasCidx then 1 else 0 : Nat) : F) = (if hasCidx then (1 : F) else 0) := by
        cases hasCidx <;> simp
      exact fc.natCast_inj56 hnHc (by cases hasCidx <;> decide)
        (by rw [hCast]; exact Value.field.inj hEqHc)
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel
        (if hasCidx then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
         else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0]))),
      ⟨tb, ib, cb, hasCidx, c', ws, hk, by rw [hTbEq, hIEq, hHcEq, hCEq, hnsEq], rfl, hdig⟩,
      htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_proj` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_proj_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip tbNm iNm hcNm cNm bNm : String}
    {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, IxCC.Fir.run P k g
        [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
         .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
         firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_proj_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hRepTb hRepI hRepHc hRepC hNodup hFresh hwf hParam hRet)
    (fun _ _ ⟨tb, ib, cb, hasCidx, c', ws, hk, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody tb ib cb hasCidx c' ws hk)
    hRed

/-! ### 2.8 `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`) -/

/-- `ChipSpec` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (_hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16)
    (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
        vs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
          (fun b => IxCC.Fir.Val.lit (.nat b.toNat)) ∧
        v = firQuad4 cOut
          (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
          (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
          (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
          (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    have hplain : isPlainExpr (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))) = true := by
      refine isPlainExpr_wrapQuadBody _ _ _ ?_
      simp only [isPlainExpr]
      exact isPlainList_vars pNames
    obtain ⟨hlenWs, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨q0, q1, q2, q3, h1, evCal, hWrap⟩ := eval_wrapQuadBody_u32_inv hlay evBody
    obtain ⟨wsArgs, hm, evArgs, cal⟩ := evalExpr_call_inv evCal
    have hLookGen : ∀ {ps : List String} {as : List (SourceValue F)},
        ps.Nodup → as.length = ps.length →
        ∀ {k v}, (k, v) ∈ ps.zip as → (ps.zip as).find? (·.1 == k) = some (k, v) := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _ _ hm; cases hm
      | cons a tl ih =>
        intro as hnd hlen k v hm
        cases as with
        | nil => simp at hlen
        | cons x xs =>
          simp only [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hrest
          · simp
          · have hne : a ≠ k := fun he => by subst he; exact hnd.1 (List.of_mem_zip hrest).1
            simp only [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
            exact ih hnd.2 hlen hrest
    have hLook : ∀ {k v}, (k, v) ∈ pNames.zip ws →
        (pNames.zip ws).find? (·.1 == k) = some (k, v) :=
      fun hm => hLookGen hPND hlenWs hm
    have hEvalVars : ∀ {ps : List String} {as : List (SourceValue F)} {us : List (SourceValue F)}
        {ha hb : Heap F},
        (∀ k v, (k, v) ∈ ps.zip as → (pNames.zip ws).find? (·.1 == k) = some (k, v)) →
        ps.length = as.length →
        EvalArgs world [] (pNames.zip ws) (ps.map .var) ha us hb →
        us = as ∧ hb = ha := by
      intro ps
      induction ps with
      | nil => intro as us ha hb _ hl ea; cases as <;> cases ea <;> simp at hl ⊢
      | cons a tl ih =>
        intro as us ha hb hl hlen ea
        cases as with
        | nil => simp at hlen
        | cons x xs =>
          cases ea with | cons ev0 evr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hl a x (by simp)) ev0
          obtain ⟨rfl, rfl⟩ := ih (fun k v hm => hl k v (List.mem_cons_of_mem _ hm)) (by simpa using hlen) evr
          exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hEvalVars (fun _ _ hm => hLook hm) hlenWs.symm evArgs
    have hNatOfTVR : ∀ {rIn : Rep} {v0 : IxCC.Fir.Val} {w0 : SourceValue F},
        (rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn) →
        TVR P cert (scanFeatures P) hm rIn v0 w0 →
        ∃ n0 : Nat, n0 < natLimit ∧ v0 = .lit (.nat n0) ∧ w0 = .field (n0 : F) := by
      intro rIn v0 w0 hr ht
      rcases hr with rfl | ⟨_, rfl⟩
      · obtain ⟨n0, hlt, rfl, rfl⟩ := TVR_w8_inv ht; exact ⟨n0, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n0, _, hlt, rfl, rfl⟩ := TVR_nat_inv ht; exact ⟨n0, hlt, rfl, rfl⟩
    have hNatList : ∀ {rs : List Rep} {vs' : List IxCC.Fir.Val} {ws' : List (SourceValue F)},
        (∀ r ∈ rs, r = .w8 ∨ ∃ bIn, r = .nat bIn) →
        TVRs P cert (scanFeatures P) hm rs vs' ws' →
        ∃ ns : List Nat, ns.length = rs.length ∧ (∀ n ∈ ns, n < natLimit) ∧
          vs' = ns.map (fun n => IxCC.Fir.Val.lit (.nat n)) ∧
          ws' = ns.map (fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
      intro rs vs' ws' hrs hts
      induction hts with
      | nil => exact ⟨[], rfl, (fun _ h => by cases h), rfl, rfl⟩
      | @cons r0 rs0 v0 vs0 w0 ws0 ht htr ih =>
        obtain ⟨n0, hn0, rfl, rfl⟩ := hNatOfTVR (hrs r0 (by simp)) ht
        obtain ⟨ns, hlen, hlt, rfl, rfl⟩ := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
        exact ⟨n0 :: ns, by simp [hlen], fun n hn => by
          rcases List.mem_cons.mp hn with rfl | hm; exact hn0; exact hlt n hm, rfl, rfl⟩
    obtain ⟨ns, hnsLen, hnsLt, rfl, rfl⟩ := hNatList hRIns htvrs
    rw [hRLen] at hnsLen
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7,
      _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | ⟨n12, _ | ⟨n13, _ | ⟨n14, _ | ⟨n15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hnsLen; done)
    simp only [List.map] at cal
    obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, hTup⟩ :=
      hc.pack_16bytes_mod cal
    have hEqB : ∀ {n : Nat} {bb : UInt8}, n < natLimit →
        (Value.field (n : F) : SourceValue F) = bv bb → n = bb.toNat := fun {n bb} hn heq =>
      fc.natCast_inj56 hn (by have := bb.toNat_lt; unfold natLimit; omega) (Value.field.inj heq)
    have qn0 := hEqB (hnsLt n0 (by simp)) e0; subst qn0
    have qn1 := hEqB (hnsLt n1 (by simp)) e1; subst qn1
    have qn2 := hEqB (hnsLt n2 (by simp)) e2; subst qn2
    have qn3 := hEqB (hnsLt n3 (by simp)) e3; subst qn3
    have qn4 := hEqB (hnsLt n4 (by simp)) e4; subst qn4
    have qn5 := hEqB (hnsLt n5 (by simp)) e5; subst qn5
    have qn6 := hEqB (hnsLt n6 (by simp)) e6; subst qn6
    have qn7 := hEqB (hnsLt n7 (by simp)) e7; subst qn7
    have qn8 := hEqB (hnsLt n8 (by simp)) e8; subst qn8
    have qn9 := hEqB (hnsLt n9 (by simp)) e9; subst qn9
    have qn10 := hEqB (hnsLt n10 (by simp)) e10; subst qn10
    have qn11 := hEqB (hnsLt n11 (by simp)) e11; subst qn11
    have qn12 := hEqB (hnsLt n12 (by simp)) e12; subst qn12
    have qn13 := hEqB (hnsLt n13 (by simp)) e13; subst qn13
    have qn14 := hEqB (hnsLt n14 (by simp)) e14; subst qn14
    have qn15 := hEqB (hnsLt n15 (by simp)) e15; subst qn15
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hTup
    have hlt4 : ∀ a b c d : UInt8, a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) < 4294967296 := by
      intro a b c d; have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt; omega
    obtain ⟨_, htvrOut⟩ := hWrap _ _ _ _
      (hlt4 b0 b1 b2 b3) (hlt4 b4 b5 b6 b7) (hlt4 b8 b9 b10 b11) (hlt4 b12 b13 b14 b15)
      hq0 hq1 hq2 hq3
    rw [hRet]
    exact ⟨_, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.pack16_mod` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_pack_16bytes_mod_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip : String} {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn s.world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8,
      ∃ k, IxCC.Fir.run P k g
        ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
          (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
        .ok (firQuad4 cOut
          (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
          (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
          (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
          (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_pack_16bytes_mod_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay hPLen hPND hRLen hRIns hwf hParam hRet)
    (fun _ _ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
    hRed

/-! ### 2.9 `b2m16.compress64` (`BytesPrim::b2m16_compress64`) -/

private theorem evalExpr_bpArray_skip {world : World F} {locals : Environment F Nat}
    {pfx : String} {ns : List Nat} {pre : Environment F Nat} {h : Heap F} {r : SourceValue F} {h' : Heap F}
    (hPre : ∀ p ∈ pre, ∀ j < 8, p.1 ≠ s!"_bp_{pfx}_{j}")
    (hlen : ns.length = 8)
    (ev : EvalExpr world []
      (pre ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)
      (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) h r h') :
    r = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  have hSkip : ∀ (l : Environment F Nat) (j : Nat) (hj : j < 8) (v : SourceValue F),
      (∀ p ∈ l, p.1 ≠ s!"_bp_{pfx}_{j}") →
      ((l ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)).find?
        (·.1 == s!"_bp_{pfx}_{j}") =
      ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find?
        (·.1 == s!"_bp_{pfx}_{j}") := by
    intro l j hj _ hne
    induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.cons_append, List.find?_cons,
        beq_eq_false_iff_ne.mpr (hne p (by simp))]
      exact ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  have hrange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange8] at ev
  dsimp only [List.map] at ev
  cases ev with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  have hAt : ∀ (j : Nat) (hj : j < 8),
      (pre ++ (([0, 1, 2, 3, 4, 5, 6, 7].map fun i => s!"_bp_{pfx}_{i}").zip
        ([n0, n1, n2, n3, n4, n5, n6, n7].map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find?
        (·.1 == s!"_bp_{pfx}_{j}") =
      some (s!"_bp_{pfx}_{j}", .field (([n0, n1, n2, n3, n4, n5, n6, n7][j]'hj : Nat) : F)) := by
    intro j hj
    have h0 := hSkip pre j hj (.field 0) (fun p hp => hPre p hp j hj)
    rw [hrange8] at h0
    rw [h0]
    interval_cases j <;> simp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 0 (by decide)) d0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 1 (by decide)) d1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 2 (by decide)) d2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 3 (by decide)) d3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 4 (by decide)) d4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 5 (by decide)) d5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 6 (by decide)) d6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 7 (by decide)) d7
  exact ⟨rfl, rfl⟩

/-- `ChipSpec` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
          (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
        cHL'.key = cHL.key ∧ cHH'.key = cHH.key ∧
        cM0'.key = cM0.key ∧ cM1'.key = cM1.key ∧ cM2'.key = cM2.key ∧ cM3'.key = cM3.key ∧
        tLoN < natLimit ∧ tHiN < natLimit ∧ isLastN < natLimit ∧
        vs = [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
             , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
             , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
             , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
             , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
             , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
             , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] ∧
        v = firAddr64 cOut cLo cHi
          (Cryptix.CertiBlake2b.compress
            (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
            (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wHL _ htvrHL t1 =>
    cases t1 with | @cons _ _ _ _ wHH _ htvrHH t2 =>
    cases t2 with | @cons _ _ _ _ wM0 _ htvrM0 t3 =>
    cases t3 with | @cons _ _ _ _ wM1 _ htvrM1 t4 =>
    cases t4 with | @cons _ _ _ _ wM2 _ htvrM2 t5 =>
    cases t5 with | @cons _ _ _ _ wM3 _ htvrM3 t6 =>
    cases t6 with | @cons _ _ _ _ wTL _ htvrTL t7 =>
    cases t7 with | @cons _ _ _ _ wTH _ htvrTH t8 =>
    cases t8 with | @cons _ _ _ _ wIL _ htvrIL t9 =>
    cases t9
    obtain ⟨_, rfl⟩ := hRepTL; obtain ⟨tLo0, _, htLo0Lt, rfl, rfl⟩ := TVR_nat_inv htvrTL
    obtain ⟨_, rfl⟩ := hRepTH; obtain ⟨tHi0, _, htHi0Lt, rfl, rfl⟩ := TVR_nat_inv htvrTH
    obtain ⟨_, rfl⟩ := hRepIL; obtain ⟨isLast0, _, hisLast0Lt, rfl, rfl⟩ := TVR_nat_inv htvrIL
    have hplain : isPlainExpr
        (unpackDigestWordsBody (F := F) dHL (ctorNameOf idxHL cHL.key)
          (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
         unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
          (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
         unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
          (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
         unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
          (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
         unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
          (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
         unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
          (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
         packAddr64Body dOut (ctorNameOf idxOut cOut.key)
          (dataIsPtr P cert (scanFeatures P) dOut)
          dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
          dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
          (.call "BytesPrim::b2m16_compress64" (some [])
            [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h0 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h1 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h2 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h3 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h4 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h5 =>
      isPlainExpr_packAddr64Body _ _ _ _ _ _ _ _ _
        (by simp [isPlainExpr, isPlainList, h0, h1, h2, h3, h4, h5])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    let baseLoc : Environment F Nat :=
      [(hlNm, wHL), (hhNm, wHH), (m0Nm, wM0), (m1Nm, wM1), (m2Nm, wM2), (m3Nm, wM3),
       (tlNm, .field (tLo0 : F)), (thNm, .field (tHi0 : F)), (ilNm, .field (isLast0 : F))]
    have hBaseFind : ∀ k v, (k, v) ∈ baseLoc → baseLoc.find? (·.1 == k) = some (k, v) := by
      have hnd := hNodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      intro k v hm
      simp only [baseLoc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [baseLoc, beq_eq_false_iff_ne.mpr, hnd]
    obtain ⟨cHL', nsHL, hkHL, hlenHL, hltHL, rfl, ev1⟩ :=
      eval_unpackDigestWordsBody_inv hHL (hBaseFind hlNm wHL (by simp [baseLoc])) htvrHL evBody
    obtain ⟨cHH', nsHH, hkHH, hlenHH, hltHH, rfl, ev2⟩ :=
      eval_unpackDigestWordsBody_inv hHH
        (by rw [find?_behind_bp (hFresh hhNm (by simp) "hl" (by simp))]; exact hBaseFind hhNm wHH (by simp [baseLoc]))
        htvrHH ev1
    obtain ⟨cM0', nsM0, hkM0, hlenM0, hltM0, rfl, ev3⟩ :=
      eval_unpackDigestWordsBody_inv hM0
        (by rw [find?_behind_bp (hFresh m0Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m0Nm (by simp) "hl" (by simp))]; exact hBaseFind m0Nm wM0 (by simp [baseLoc]))
        htvrM0 ev2
    obtain ⟨cM1', nsM1, hkM1, hlenM1, hltM1, rfl, ev4⟩ :=
      eval_unpackDigestWordsBody_inv hM1
        (by rw [find?_behind_bp (hFresh m1Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m1Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m1Nm (by simp) "hl" (by simp))]; exact hBaseFind m1Nm wM1 (by simp [baseLoc]))
        htvrM1 ev3
    obtain ⟨cM2', nsM2, hkM2, hlenM2, hltM2, rfl, ev5⟩ :=
      eval_unpackDigestWordsBody_inv hM2
        (by rw [find?_behind_bp (hFresh m2Nm (by simp) "m1" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "hl" (by simp))]; exact hBaseFind m2Nm wM2 (by simp [baseLoc]))
        htvrM2 ev4
    obtain ⟨cM3', nsM3, hkM3, hlenM3, hltM3, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hM3
        (by rw [find?_behind_bp (hFresh m3Nm (by simp) "m2" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "m1" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "hl" (by simp))]; exact hBaseFind m3Nm wM3 (by simp [baseLoc]))
        htvrM3 ev5
    obtain ⟨vLo, vHi, h1, evCal, hWrap⟩ := eval_packAddr64Body_inv hOut evPack
    obtain ⟨vsCall, hm, evArgs, cal⟩ := evalExpr_call_inv evCal
    cases evArgs with | cons a0 r1 =>
    cases r1 with | cons a1 r2 =>
    cases r2 with | cons a2 r3 =>
    cases r3 with | cons a3 r4 =>
    cases r4 with | cons a4 r5 =>
    cases r5 with | cons a5 r6 =>
    cases r6 with | cons a6 r7 =>
    cases r7 with | cons a7 r8 =>
    cases r8 with | cons a8 r9 =>
    cases r9
    have hPreMem : ∀ {pfx1 pfx2 : String} {xs : List (SourceValue F)},
        (∀ i < 8, ∀ j < 8, s!"_bp_{pfx1}_{i}" ≠ s!"_bp_{pfx2}_{j}") →
        ∀ p ∈ (((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").zip xs),
        ∀ j < 8, p.1 ≠ s!"_bp_{pfx2}_{j}" := by
      intro pfx1 pfx2 xs hne p hp j hj
      have h1 := (List.of_mem_zip hp).1
      simp only [List.mem_map, List.mem_range] at h1
      obtain ⟨i, hi, heq⟩ := h1
      rw [← heq]; exact hne i hi j hj
    have hPfxNe : ∀ p1 p2 : String,
        p1 ∈ ["hl", "hh", "m0", "m1", "m2", "m3"] →
        p2 ∈ ["hl", "hh", "m0", "m1", "m2", "m3"] → p1 ≠ p2 →
        ∀ i < 8, ∀ j < 8, s!"_bp_{p1}_{i}" ≠ s!"_bp_{p2}_{j}" := by
      intro p1 p2 hp1 hp2 hne i hi j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hne) <;>
        interval_cases i <;> interval_cases j <;> decide
    have hEvalBP : ∀ {pre : Environment F Nat} {pfx : String} {ns : List Nat} {tail : Environment F Nat}
        {hA hB : Heap F} {res : SourceValue F},
        (∀ p ∈ pre, ∀ j < 8, p.1 ≠ s!"_bp_{pfx}_{j}") →
        ns.length = 8 →
        EvalExpr world []
          (pre ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
            (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ tail)
          (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) hA res hB →
        res = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ hB = hA :=
      fun hp hl de => evalExpr_bpArray_skip hp hl de
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "hl") (ns := nsHL) (tail := baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with ((((h | h) | h) | h) | h)
              · exact hPreMem (hPfxNe "m3" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m0" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "hh" "hl" (by simp) (by simp) (by decide)) p h j hj)
          hlenHL (by simpa only [List.append_assoc] using a0))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "hh") (ns := nsHH) (tail := (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with (((h | h) | h) | h)
              · exact hPreMem (hPfxNe "m3" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m0" "hh" (by simp) (by simp) (by decide)) p h j hj)
          hlenHH (by simpa only [List.append_assoc] using a1))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "m0") (ns := nsM0)
          (tail := (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with ((h | h) | h)
              · exact hPreMem (hPfxNe "m3" "m0" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "m0" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "m0" (by simp) (by simp) (by decide)) p h j hj)
          hlenM0 (by simpa only [List.append_assoc] using a2))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "m1") (ns := nsM1)
          (tail := (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with h | h
              · exact hPreMem (hPfxNe "m3" "m1" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "m1" (by simp) (by simp) (by decide)) p h j hj)
          hlenM1 (by simpa only [List.append_assoc] using a3))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre := (((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))))
          (pfx := "m2") (ns := nsM2)
          (tail := (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj; exact hPreMem (hPfxNe "m3" "m2" (by simp) (by simp) (by decide)) p hp j hj)
          hlenM2 (by simpa only [List.append_assoc] using a4))
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenM3 a5
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh tlNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "hl" (by simp))]
          exact hBaseFind tlNm (.field (tLo0 : F)) (by simp [baseLoc])) a6
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh thNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "hl" (by simp))]
          exact hBaseFind thNm (.field (tHi0 : F)) (by simp [baseLoc])) a7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh ilNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "hl" (by simp))]
          exact hBaseFind ilNm (.field (isLast0 : F)) (by simp [baseLoc])) a8
    rcases nsHL with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenHL; done)
    rcases nsHH with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenHH; done)
    rcases nsM0 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM0; done)
    rcases nsM1 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM1; done)
    rcases nsM2 with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM2; done)
    rcases nsM3 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM3; done)
    obtain ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hdwHL, hdwHH, hdwM0, hdwM1, hdwM2, hdwM3, htLoEq, htHiEq, hTupOut⟩ := hc.b2m16_compress64 cal
    have hnsHL := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltHL x hx) (Nat.min_le_right _ _)) hdwHL
    have hnsHH := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltHH x hx) (Nat.min_le_right _ _)) hdwHH
    have hnsM0 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM0 x hx) (Nat.min_le_right _ _)) hdwM0
    have hnsM1 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM1 x hx) (Nat.min_le_right _ _)) hdwM1
    have hnsM2 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM2 x hx) (Nat.min_le_right _ _)) hdwM2
    have hnsM3 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM3 x hx) (Nat.min_le_right _ _)) hdwM3
    have htLoSame : tLo0 = tLoN := fc.natCast_inj56 htLo0Lt htLoLt (Value.field.inj htLoEq)
    have htHiSame : tHi0 = tHiN := fc.natCast_inj56 htHi0Lt htHiLt (Value.field.inj htHiEq)
    subst htLoSame; subst htHiSame
    have hIsLastDec : decide ((isLast0 : F) ≠ 0) = decide (isLast0 ≠ 0) := by
      by_cases h0 : isLast0 = 0
      · subst h0; simp
      · have hf0 : (isLast0 : F) ≠ 0 := fun hEq =>
          h0 (fc.natCast_inj56 hisLast0Lt (by unfold natLimit; omega) (by simpa using hEq))
        simp [h0, hf0]
    rw [hIsLastDec] at hTupOut
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupOut
    obtain ⟨hvLoEq, hvHiEq⟩ := hTupOut
    obtain ⟨_, htvrOut⟩ := hWrap _ hvLoEq hvHiEq
    rw [hRet]
    exact ⟨_, ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLo0, tHi0, isLast0,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo0Lt, htHi0Lt, hisLast0Lt,
      by rw [hnsHL, hnsHH, hnsM0, hnsM1, hnsM2, hnsM3], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `b2m16.compress64` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_b2m16_compress64_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn s.world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, IxCC.Fir.run P k g
        [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
        , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
        , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
        , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
        , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
        , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
        , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
        .ok (firAddr64 cOut cLo cHi
          (Cryptix.CertiBlake2b.compress
            (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
            (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_b2m16_compress64_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet)
    (fun _ _ ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, isLastN,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo, htHi, hisLast, hvs, hv⟩ => by
      subst hvs; subst hv
      exact hBody cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast)
    hRed

end BytesPrimInstantiation



end IxCC.AiurBackend.CodecBytesBoundSound

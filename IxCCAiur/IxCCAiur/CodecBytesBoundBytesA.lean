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


end BytesPrimInstantiation

end IxCC.AiurBackend.CodecBytesBoundSound

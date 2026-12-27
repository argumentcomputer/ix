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
      intro p1 p2 hp1 hp2 hne i _ j _ heq
      have hlen2 : ∀ p ∈ ["hl", "hh", "m0", "m1", "m2", "m3"], p.toList.length = 2 := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h1 : ("_bp_" ++ p1 ++ "_" ++ toString i).toList =
          ("_bp_" ++ p2 ++ "_" ++ toString j).toList := congrArg String.toList heq
      simp only [String.toList_append, List.append_assoc] at h1
      have h2 : p1.toList ++ ("_".toList ++ (toString i).toList) =
          p2.toList ++ ("_".toList ++ (toString j).toList) := by
        simpa using h1
      have h3 := congrArg (List.take 2) h2
      rw [List.take_append_of_le_length (by rw [hlen2 p1 hp1]),
          List.take_append_of_le_length (by rw [hlen2 p2 hp2]),
          List.take_of_length_le (by rw [hlen2 p1 hp1]),
          List.take_of_length_le (by rw [hlen2 p2 hp2])] at h3
      exact hne (String.ext h3)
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
